# ============================================================
# Identificadores de artículos para el comparador de citas
# Inputs: texto del Código del Trabajo y comentarios Lean
# Outputs: texto por identificador y referencias del comentario
# ============================================================
import csv
import re
from pathlib import Path

# El consolidado usa tres grafías para los artículos sin número. Algunos
# artículos agregados llevan letra ("Art. 17B.-", "Art. 678-A.-").
heading_pattern = re.compile(
    r"\bArt\. (?:(\d+(?:\.\d+)?(?:-?[A-Z])?)\.|\(\.\.\.\)\.|\.\.\.(?:\s*\.)?)\s?-"
)
unnumbered_id = re.compile(r"\binnumerado-tras-\d+(?:\.\d+)?(?:-?[A-Z])?-\d+\b")

# Las sentencias que Lexis copia después de un artículo no son ley.
rulings_heading = "JURISPRUDENCIA:"


def split_labor_articles(text: str, max_gap: int = 5) -> dict[str, str]:
    """Conserva los identificadores del ledger y la tolerancia de cinco artículos
    (o `max_gap`, si la norma tiene un título derogado sin encabezados)."""
    articles = {}

    def add(key: str, body: str) -> None:
        body = body.partition(rulings_heading)[0]
        articles[key] = articles.get(key, "") + " " + body

    current = "0"
    base = 0
    ordinal = 0
    start = 0
    key = None
    for match in heading_pattern.finditer(text):
        heading = match[1]
        if heading:
            number = int(re.match(r"\d+", heading)[0])
            if not base <= number <= base + max_gap:
                # Una referencia de una nota no abre otro artículo.
                continue
            current = heading
            base = number
            ordinal = 0
            next_key = current
        else:
            ordinal += 1
            next_key = f"innumerado-tras-{current}-{ordinal}"
        if key is not None:
            add(key, text[start : match.start()])
        key = next_key
        start = match.end()
    if key is not None:
        add(key, text[start:])
    return articles


def cited_articles(text: str, *, labor: bool = False) -> set[str] | set[int]:
    """En la Constitución 77.1 es un numeral. En el Código 152.1 es un artículo."""
    if labor and (explicit := unnumbered_id.findall(text)):
        return set(explicit)
    article = r"\d+(?:\.\d+)?(?:-?[A-Z]\b)?" if labor else r"\d+(?:\.\d+)?"
    listings = re.findall(rf"Arts?\.\s*((?:{article}(?:,\s*|\s+y\s+)?)+)", text)
    ids = {n for listing in listings for n in re.findall(article, listing)}
    if labor:
        return ids
    return {int(n.partition(".")[0]) for n in ids}


def article_order(key: str | int) -> tuple[int, ...]:
    """Orden numérico al escribir las listas de coincidencias en el CSV."""
    parts = re.findall(r"\d+|[A-Z]$", str(key))
    return tuple(int(n) if n.isdigit() else ord(n) for n in parts)


# Citas de menos de cinco palabras ("durante el día") no identifican un
# artículo y se dejan fuera.
min_words = 5


def to_words(text: str) -> str:
    """Texto en minúsculas, sin puntuación ni cortes de palabra."""
    text = re.sub(r"-\s*\n\s*", "", text.lower())
    return " ".join(re.findall(r"[0-9a-záéíóúñü]+", text))


def contains(words: str, text: str) -> bool:
    """Palabras enteras: "embargable" no está en "inembargable" ni "18" en "180"."""
    return f" {words} " in f" {text} "


def read_reforms(path: Path) -> list[dict]:
    """Lee data/reformas/<norma>.txt: artículos de una reforma que el consolidado
    todavía no recoge. Cada bloque empieza con "== id | operación | fuente" y la
    operación es sustituye, agrega, reforma o elimina. En una reforma parcial, cada línea
    "- quita: inicio | fin" marca el tramo del consolidado que dejó de regir."""
    blocks = re.split(r"^== ", path.read_text(encoding="utf-8"), flags=re.MULTILINE)
    reforms = []
    for block in blocks[1:]:
        heading, _, body = block.partition("\n")
        article, operation, source = (part.strip() for part in heading.split(" | "))
        removed = re.findall(r"^- quita: (.+) \| (.+)$", body, flags=re.MULTILINE)
        text = re.sub(r"^- quita: .*\n", "", body, flags=re.MULTILINE)
        reforms.append(
            {
                "articulo": article,
                "operacion": operation,
                "fuente": source,
                "quita": [(to_words(start), to_words(end)) for start, end in removed],
                "texto": to_words(text),
            }
        )
    return reforms


def apply_reforms(
    current: str, articles: dict[str, str], reforms: list[dict]
) -> tuple[str, dict[str, str]]:
    """Pone las reformas sobre el consolidado, en palabras: quita lo que dejó de
    regir y agrega lo nuevo, tanto en el texto corrido como en cada artículo. El
    separador evita que una cita cruce del texto viejo al nuevo."""
    articles = dict(articles)
    for reform in reforms:
        key = reform["articulo"]
        old = articles.get(key, "").strip()
        if reform["operacion"] == "agrega":
            if old:
                raise ValueError(f"Art. {key}: el consolidado ya lo trae")
        elif not old:
            raise ValueError(f"Art. {key}: no está en el consolidado")
        cuts = [old] if reform["operacion"] in ("sustituye", "elimina") else []
        for start, end in reform["quita"]:
            begin = old.find(start)
            finish = old.find(end, begin)
            if begin < 0 or finish < 0:
                raise ValueError(f"Art. {key}: no se encontró el tramo {start!r}")
            cuts.append(old[begin : finish + len(end)])
        for cut in cuts:
            if cut not in current:
                raise ValueError(f"Art. {key}: el tramo no está en el texto corrido")
            current = current.replace(cut, "|", 1)
            old = old.replace(cut, "|", 1)
        if reform["operacion"] == "elimina":
            del articles[key]
            continue
        current = f"{current} | {reform['texto']}"
        articles[key] = f"{old} | {reform['texto']}".strip(" |")
    return current, articles


def collect_quotes(source: str):
    """Extrae las citas de un módulo sin depender de los PDF del proyecto."""
    header = re.search(r"/-!.*?-/", source, flags=re.DOTALL)
    header_text = header.group(0) if header else ""
    for comment in re.finditer(r"/-.*?-/", source, flags=re.DOTALL):
        start_line = source[: comment.start()].count("\n") + 1
        body = comment.group(0)

        # Bloques de líneas que empiezan con "> ", y frases entre comillas.
        blocks = re.finditer(r"(?:^> .*\n?)+", body, flags=re.MULTILINE)
        inline = re.finditer(r'"([^"]+)"', body)
        for match in list(blocks) + list(inline):
            text = re.sub(r"^> ", "", match.group(0), flags=re.MULTILINE).strip('"')
            line = start_line + body[: match.start()].count("\n")
            for fragment in re.split(r"\[\.\.\.\]|\[…\]", text):
                words = to_words(fragment)
                if len(words.split()) >= min_words:
                    yield line, words, body, header_text


def labor_claims(comment: str, header: str) -> set[str]:
    return cited_articles(comment, labor=True) or cited_articles(header, labor=True)


def verified_articles(modules: Path, report: Path, norm: str) -> set[tuple[str, str]]:
    """Cruza el informe con las citas que todavía están en los mismos módulos."""
    with report.open(encoding="utf-8", newline="") as handle:
        snapshot = {
            (row["archivo"], int(row["linea"]), row["cita"].rstrip(), article)
            for row in csv.DictReader(handle)
            if row["norma"] == norm
            and row["en_vigente"] == "sí"
            and row["en_articulo_citado"] == "sí"
            for article in set(row["articulo_encontrado"].split())
            & set(row["articulos_citados"].split())
        }

    verified = set()
    for module in modules.glob("*.lean"):
        for line, words, comment, header in collect_quotes(
            module.read_text(encoding="utf-8")
        ):
            claimed = (
                labor_claims(comment, header)
                if norm != "constitucion-2008"
                else cited_articles(comment) or cited_articles(header)
            )
            for article in map(str, claimed):
                if (module.name, line, words[:120].rstrip(), article) in snapshot:
                    verified.add((module.name, article))
    return verified
