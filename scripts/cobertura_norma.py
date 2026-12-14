# ============================================================
# Cobertura de una norma: cuenta los artículos de su ledger por estado
# Author: Daniel Sanchez
# Purpose: Para una norma de sitio/normas.json (por su "norma_citas"),
#          contar cuántos artículos están formalizados, sin regla,
#          derogados o pendientes, y comprobar que cada artículo formalizado
#          tiene su archivo Lean en la carpeta de la norma y una cita
#          verificada de ese artículo en data/verificacion-citas.csv. Sirve
#          para las leyes nuevas; la Constitución y el Código del Trabajo
#          tienen sus propios scripts con controles adicionales.
# Inputs:  sitio/normas.json, el ledger de la norma, data/verificacion-citas.csv
#          Argumento: el identificador de la norma, por ejemplo "lrti"
# Outputs: registro en la consola (logging); código de salida 1 si hay ids
#          repetidos, estados desconocidos o formalizados sin cita verificada
# ============================================================

# %% 0. Setup
import csv
import json
import logging
import sys
from collections import Counter
from pathlib import Path

from articulos_citas import verified_articles

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("cobertura_norma")

project_root = Path(__file__).resolve().parent.parent
states = ["formalizado", "sin_regla", "derogado", "pendiente"]
norm = sys.argv[1]

# %% 1. Read inputs
registry = json.loads((project_root / "sitio" / "normas.json").read_text("utf-8"))
entry = next(e for e in registry if e["norma_citas"] == norm)
ledger_path = project_root / entry["ledger"]
modules = project_root / "LeyesEcuador" / entry["carpeta"]

with ledger_path.open(encoding="utf-8", newline="") as handle:
    ledger = list(csv.DictReader(handle))

# %% 2. Count the ledger
ids = Counter(row["articulo"] for row in ledger)
repeated = [article for article, n in ids.items() if n > 1]
counts = {state: sum(row["estado"] == state for row in ledger) for state in states}
unknown = [row["articulo"] for row in ledger if row["estado"] not in states]

# %% 3. Check formalized rows against the citations in the same module
verified = verified_articles(
    modules, project_root / "data" / "verificacion-citas.csv", norm
)
failures = []
for row in ledger:
    if row["estado"] != "formalizado":
        continue
    names = row["archivo"].split()
    if not names:
        failures.append((row["articulo"], "sin archivo"))
    for name in names:
        path = project_root / name
        if path.parent != modules or not path.is_file():
            failures.append((row["articulo"], f"archivo ausente: {name}"))
        elif (path.name, row["articulo"]) not in verified:
            failures.append((row["articulo"], f"sin cita verificada en {name}"))

# %% 4. Write outputs
logger.info("%s: %d filas en %s", entry["corto"], len(ledger), ledger_path.name)
for state in states:
    logger.info("  %s: %d", state, counts[state])
if repeated:
    logger.error("Ids repetidos: %s", repeated)
if unknown:
    logger.error("Estados desconocidos: %s", unknown)
logger.info("Formalizados con fallos: %d", len(failures))
for articulo, reason in failures:
    logger.error("  Art. %s: %s", articulo, reason)
if failures or unknown or repeated:
    sys.exit(1)
