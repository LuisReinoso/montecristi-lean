# ============================================================
# Prueba de mutación del verificador de citas
# Author: Daniel Sanchez
# Purpose: Comprobar que comparar_citas.py detecta una cita alterada. Toma
#          cada cita de los módulos de la Constitución, le aplica un cambio
#          pequeño (quitar una palabra, invertir dos, negar, cambiar un
#          número, cortar una palabra, atribuirla al artículo siguiente) y la vuelve a buscar con
#          las mismas reglas. Una mutación que el verificador no detecta
#          "sobrevive": o el cambio produce otro texto que también está en la
#          Constitución, o el verificador tiene un punto ciego.
# Inputs:  scripts/comparar_citas.py (secciones 0 a 2: textos y citas)
# Outputs: data/mutacion-citas.csv, una fila por mutación
# ============================================================

# %% 0. Setup
import csv
import logging
import re
from collections import Counter
from io import StringIO
from pathlib import Path

from articulos_citas import cited_articles, contains

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("mutar_citas")

project_root = Path(__file__).resolve().parent.parent
checker_path = project_root / "scripts" / "comparar_citas.py"
output_path = project_root / "data" / "mutacion-citas.csv"

norm = "constitucion-2008"

# Pares de números escritos en letras: cambiar uno por otro altera la regla.
number_swaps = {
    "uno": "dos",
    "dos": "tres",
    "tres": "cuatro",
    "cuatro": "cinco",
    "cinco": "seis",
    "seis": "siete",
    "siete": "ocho",
    "ocho": "nueve",
    "nueve": "diez",
    "diez": "once",
    "quince": "veinte",
    "veinte": "treinta",
    "treinta": "cuarenta",
    "cuarenta": "cincuenta",
    "noventa": "cien",
    "mitad": "tercera",
    "tercera": "cuarta",
    "terceras": "cuartas",
    "mayoría": "minoría",
    "mil": "cien",
}


def mutants(words: str) -> list[tuple[str, str]]:
    """Mutaciones de una cita en palabras, con el nombre del operador."""
    tokens = words.split()
    middle = len(tokens) // 2
    out = [
        ("quitar_palabra", " ".join(tokens[:middle] + tokens[middle + 1 :])),
        (
            "invertir_palabras",
            " ".join(
                tokens[: middle - 1]
                + [tokens[middle], tokens[middle - 1]]
                + tokens[middle + 1 :]
            ),
        ),
        ("negar", " ".join(tokens[:middle] + ["no"] + tokens[middle:])),
    ]
    # Quitar el principio de una palabra: "inembargable" pasa a "embargable".
    long_words = [i for i, t in enumerate(tokens) if len(t) > 4]
    if long_words:
        i = long_words[0]
        out.append(("cortar_palabra", " ".join([tokens[i][2:], *tokens[i + 1 :]])))
    numbers = [i for i, t in enumerate(tokens) if t in number_swaps]
    if numbers:
        i = numbers[0]
        out.append(
            (
                "cambiar_numero",
                " ".join(tokens[:i] + [number_swaps[tokens[i]]] + tokens[i + 1 :]),
            )
        )
    return out


def next_article(
    claimed: set[int], found: set[int], articles: dict[int, str]
) -> int | None:
    """Cambiar una atribución válida por el siguiente artículo no citado."""
    matches = claimed & found
    if not matches:
        return None
    start = min(matches)
    candidates = sorted(n for n in articles if n > 0 and n not in claimed)
    if not candidates:
        return None
    return next((n for n in candidates if n > start), candidates[0])


def write_report(path: Path, rows: list[dict]) -> None:
    """Conservar el informe anterior hasta tener el nuevo CSV completo."""
    if not rows:
        raise ValueError("No se generaron mutaciones. Revise las citas y las fuentes.")
    buffer = StringIO(newline="")
    writer = csv.DictWriter(buffer, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    data = buffer.getvalue().encode("utf-8")
    pending = path.with_suffix(".csv.tmp")
    try:
        if path.exists() and path.read_bytes() == data:
            return
        pending.write_bytes(data)
        pending.replace(path)
    finally:
        pending.unlink(missing_ok=True)


# %% 1. Read inputs
# Las secciones 0 a 2 del verificador leen los textos y juntan las citas. Se
# ejecutan tal cual, para que la prueba use exactamente las mismas reglas.
checker = checker_path.read_text(encoding="utf-8")
namespace: dict = {"__file__": str(checker_path)}
exec(compile(checker[: checker.index("# %% 3.")], str(checker_path), "exec"), namespace)  # noqa: S102
sources = namespace["sources"][norm]
quotes = [
    q
    for q in namespace["quotes"]
    if q[1] == norm and contains(q[3], sources["vigente"])
]

# %% 2. Mutate each quote
rows = []
for file_name, _, line, words, comment, header_text in quotes:
    claimed = cited_articles(comment) or cited_articles(header_text)
    for operator, mutant in mutants(words):
        if mutant == words:
            continue
        rows.append(
            {
                "archivo": file_name,
                "linea": line,
                "operador": operator,
                "detectada": "no" if contains(mutant, sources["vigente"]) else "sí",
                "mutacion": mutant[:120].rstrip(),
            }
        )

    # El destino se elige sin excluir coincidencias. Si también contiene la
    # frase, el verificador acepta la nueva atribución y la mutación sobrevive.
    body = re.sub(r"^art \d+ ", "", words)
    found = {n for n, text in sources["articulos"].items() if contains(body, text)}
    target = next_article(claimed, found, sources["articulos"])
    if target is not None:
        mutated_claim = namespace["cited_articles"](f"Art. {target}")
        rows.append(
            {
                "archivo": file_name,
                "linea": line,
                "operador": "otro_articulo",
                "detectada": "no" if found & mutated_claim else "sí",
                "mutacion": str(target),
            }
        )

# %% 3. Summarize
by_operator = Counter((r["operador"], r["detectada"]) for r in rows)
for operator in sorted({r["operador"] for r in rows}):
    killed = by_operator[(operator, "sí")]
    total = killed + by_operator[(operator, "no")]
    logger.info("%-18s %4d de %4d detectadas", operator, killed, total)

# %% 4. Write outputs
write_report(output_path, rows)

logger.info(
    "%d citas, %d mutaciones, %d detectadas, %d sobreviven",
    len(quotes),
    len(rows),
    sum(r["detectada"] == "sí" for r in rows),
    sum(r["detectada"] == "no" for r in rows),
)
