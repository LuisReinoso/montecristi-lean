# ============================================================
# Descargar ediciones del Registro Oficial
# Author: Daniel Sanchez
# Purpose: Bajar del sitio del Registro Oficial (Corte Constitucional) las
#          ediciones listadas en data/ediciones.csv: el texto base de cada
#          norma piloto y las leyes que derogaron normas que el Código del
#          Trabajo todavía cita (para el chequeo 1). Las reformas se buscan
#          aparte, desde el Índice mensual. El sitio lista
#          las ediciones por mes con un endpoint AJAX de WordPress; el PDF se
#          sirve desde la API de almacenamiento de la Corte Constitucional,
#          sin login. Un mismo número puede tener varios suplementos el mismo
#          día: se bajan todos y se guarda el que contiene el texto buscado.
# Inputs:  data/ediciones.csv (norma, rol, tipo, número, fecha, suplemento,
#          expresión a buscar), registroficial.gob.ec, esacc.corteconstitucional.gob.ec
# Outputs: data/raw/registro-oficial/<id>.pdf
#          data/registro-oficial.csv (una fila por PDF guardado)
#          Las páginas se cuentan en el PDF: el número que muestra el sitio
#          no es fiable.
# ============================================================

# %% 0. Setup
import csv
import io
import logging
import re
import urllib.error
import urllib.request
from pathlib import Path

from pypdf import PdfReader
from registro_oficial import list_month

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("descargar_registro_oficial")

project_root = Path(__file__).resolve().parent.parent
editions_path = project_root / "data" / "ediciones.csv"
pdf_dir = project_root / "data" / "raw" / "registro-oficial"
manifest_path = project_root / "data" / "registro-oficial.csv"

user_agent = "Mozilla/5.0 (montecristi-lean)"
folder_codes = {"registro_oficial": "ro", "suplemento": "s", "constitucional": "ec"}


# %% 1. Read inputs
with editions_path.open(encoding="utf-8") as handle:
    targets = list(csv.DictReader(handle))

# Lo ya bajado en una corrida anterior no se vuelve a bajar.
previous = []
if manifest_path.exists():
    with manifest_path.open(encoding="utf-8") as handle:
        previous = [
            row
            for row in csv.DictReader(handle)
            if row["archivo"] and (pdf_dir / row["archivo"]).exists()
        ]

pdf_dir.mkdir(parents=True, exist_ok=True)
listings = {}
rows = []

# %% 2. Find and download each edition
for target in targets:
    key = (target["norma"], target["rol"], target["numero"], target["fecha"])
    done = [
        r for r in previous if (r["norma"], r["rol"], r["numero"], r["fecha"]) == key
    ]
    if done:
        rows += [{**r, "contiene": r.get("contiene") or "sí"} for r in done]
        continue

    year, month = int(target["fecha"][:4]), int(target["fecha"][5:7])
    listing_key = (target["tipo"], year, month)
    if listing_key not in listings:
        listings[listing_key] = list_month(*listing_key)

    # Candidatas: mismo número y fecha; si la cita da el ordinal del
    # suplemento ("tercer"), también tiene que coincidir.
    candidates = [
        e
        for e in listings[listing_key]
        if e["numero"] == int(target["numero"]) and e["fecha"] == target["fecha"]
    ]
    ordinal = target["suplemento"].lower()[:4]
    if ordinal:
        candidates = [e for e in candidates if e["titulo"].lower().startswith(ordinal)]

    # Se baja cada candidata y se busca el texto (una expresión regular, sin
    # distinguir mayúsculas). Se guardan las que lo contienen; si ninguna lo
    # contiene, se guardan todas marcadas "no": muchas ediciones recientes
    # son imágenes sin capa de texto y hay que revisarlas con OCR.
    downloaded = []
    for edition in candidates:
        request = urllib.request.Request(
            edition["url"], headers={"User-Agent": user_agent}
        )
        # Algunas ediciones están listadas sin archivo: el enlace apunta a un
        # uuid nulo y el servidor responde 500.
        try:
            pdf_bytes = urllib.request.urlopen(request, timeout=300).read()
        except urllib.error.HTTPError as error:
            logger.info(
                "%s %s: sin PDF en el sitio (%s)",
                edition["titulo"],
                edition["fecha"],
                error,
            )
            continue
        reader = PdfReader(io.BytesIO(pdf_bytes))
        text = " ".join(page.extract_text() or "" for page in reader.pages)
        found = re.search(target["buscar"], re.sub(r"\s+", " ", text), re.IGNORECASE)
        downloaded.append((edition, pdf_bytes, len(reader.pages), bool(found)))

    kept = [d for d in downloaded if d[3]] or downloaded

    base_id = target["norma"]
    if target["rol"] != "base":
        code = folder_codes[target["tipo"]]
        base_id = f"{target['norma']}-{target['rol']}-{target['fecha']}-{code}{target['numero']}"
    logger.info(
        "%s: %d candidata(s), %d con el texto",
        base_id,
        len(candidates),
        sum(d[3] for d in downloaded),
    )

    for index, (edition, pdf_bytes, pages, found) in enumerate(kept):
        suffix = "" if len(kept) == 1 else f"-{index + 1}"
        pdf_path = pdf_dir / f"{base_id}{suffix}.pdf"
        pdf_path.write_bytes(pdf_bytes)
        rows.append(
            {
                "norma": target["norma"],
                "rol": target["rol"],
                "archivo": pdf_path.name,
                "tipo": edition["titulo"],
                "numero": edition["numero"],
                "fecha": edition["fecha"],
                "paginas": pages,
                "bytes": len(pdf_bytes),
                "url": edition["url"],
                "contiene": "sí" if found else "no",
            }
        )

    # Una edición sin candidatas queda registrada vacía, para revisarla a mano.
    if not kept:
        rows.append(
            {
                "norma": target["norma"],
                "rol": target["rol"],
                "archivo": "",
                "tipo": target["tipo"],
                "numero": target["numero"],
                "fecha": target["fecha"],
                "paginas": "",
                "bytes": "",
                "url": "",
                "contiene": "",
            }
        )

# %% 4. Write outputs
with manifest_path.open("w", newline="", encoding="utf-8") as handle:
    writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
    writer.writeheader()
    writer.writerows(rows)

logger.info("%d PDF en %s", sum(1 for r in rows if r["archivo"]), pdf_dir)
