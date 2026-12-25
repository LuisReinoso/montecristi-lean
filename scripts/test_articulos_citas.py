# ============================================================
# Pruebas del comparador con textos ficticios, sin descargar los PDF.
# Ejecutar con python -m unittest discover -s scripts
# ============================================================
import csv
import runpy
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from articulos_citas import (
    apply_reforms,
    cited_articles,
    contains,
    read_reforms,
    split_labor_articles,
)

REFORMA = """# Encabezado
== 1 | reforma | R.O. 1, art. 1, p. 1
- quita: en seis | meses.
en ciento veinte días.

== 2 | sustituye | R.O. 1, art. 2, p. 1
texto nuevo del artículo dos

== 2.1 | agrega | R.O. 1, art. 3, p. 2
artículo agregado
"""


class ReformTests(unittest.TestCase):
    def leer(self, text: str) -> list[dict]:
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "norma.txt"
            path.write_text(text, encoding="utf-8")
            return read_reforms(path)

    def test_lo_nuevo_reemplaza_a_lo_anterior(self):
        articles = {"1": "se devuelve en seis meses y con interés", "2": "texto viejo"}
        current = "art 1 " + articles["1"] + " art 2 " + articles["2"]
        current, articles = apply_reforms(current, articles, self.leer(REFORMA))
        self.assertNotIn("seis meses", current)
        self.assertNotIn("texto viejo", current)
        self.assertIn("y con interés", articles["1"])
        self.assertIn("ciento veinte días", articles["1"])
        self.assertEqual(articles["2"], "texto nuevo del artículo dos")
        self.assertEqual(articles["2.1"], "artículo agregado")

    def test_lo_eliminado_ya_no_se_puede_citar(self):
        reforms = self.leer("== 2 | elimina | R.O. 1, p. 1\n")
        current, articles = apply_reforms(
            "uno dos tres cuatro", {"1": "uno dos", "2": "tres cuatro"}, reforms
        )
        self.assertNotIn("tres cuatro", current)
        self.assertNotIn("2", articles)
        self.assertEqual(articles["1"], "uno dos")

    def test_avisa_si_el_consolidado_ya_cambio(self):
        with self.assertRaises(ValueError):
            apply_reforms("", {"1": "en ciento veinte días"}, self.leer(REFORMA))
        with self.assertRaises(ValueError):
            apply_reforms("", {"2.1": "ya está"}, self.leer(REFORMA)[2:])


class ArticleTests(unittest.TestCase):
    def test_una_cita_se_busca_por_palabras_enteras(self):
        self.assertTrue(
            contains("será inembargable", "la remuneración será inembargable")
        )
        self.assertFalse(contains("embargable", "la remuneración será inembargable"))
        self.assertFalse(contains("plazo de 18", "en el plazo de 180 días"))

    def test_una_sentencia_copiada_no_es_ley(self):
        text = "Art. 1.- regla JURISPRUDENCIA: opinión de una parte Art. 2.- otra"
        articles = split_labor_articles(text)
        self.assertNotIn("opinión", articles["1"])
        self.assertIn("otra", articles["2"])

    def test_un_innumerado_tras_un_articulo_con_letra(self):
        self.assertEqual(
            cited_articles("`innumerado-tras-40A-1`", labor=True),
            {"innumerado-tras-40A-1"},
        )

    def test_numeral_constitucional_y_articulo_laboral(self):
        self.assertEqual(cited_articles("Art. 77.1"), {77})
        self.assertEqual(
            cited_articles("Arts. 152.1 y 152.2", labor=True), {"152.1", "152.2"}
        )

    def test_innumerados_y_articulos_con_punto(self):
        text = (
            "Art. 1.- base Art. (...).- uno Art. 1.1.- otro "
            "Art. ...- dos Art. ... .- tres Art. 2.- fin"
        )
        articles = split_labor_articles(text)
        self.assertEqual(
            {n: body.strip() for n, body in articles.items()},
            {
                "1": "base",
                "innumerado-tras-1-1": "uno",
                "1.1": "otro",
                "innumerado-tras-1.1-1": "dos",
                "innumerado-tras-1.1-2": "tres",
                "2": "fin",
            },
        )

    def test_articulos_con_letra(self):
        articles = split_labor_articles(
            "Art. 2.- base Art. 2A.- uno Art. 2B.- dos Art. 3.- tres Art. 4-A.- cuatro"
        )
        self.assertEqual(list(articles), ["2", "2A", "2B", "3", "4-A"])
        self.assertEqual(
            cited_articles("Arts. 2A y 4-A. Art. 3", labor=True),
            {"2A", "4-A", "3"},
        )

    def test_innumerado_no_se_confunde_con_su_ancla(self):
        self.assertEqual(
            cited_articles("`innumerado-tras-156-2` Art. 156", labor=True),
            {"innumerado-tras-156-2"},
        )

    def test_articulos_con_letra_y_guion(self):
        articles = split_labor_articles(
            "Art. 1.- uno Art. 1B.- dos Art. 1-C.- tres Art. 2.- cuatro"
        )
        self.assertEqual(list(articles), ["1", "1B", "1-C", "2"])
        self.assertEqual(
            cited_articles("Arts. 1B y 1-C, Art. 2", labor=True),
            {"1B", "1-C", "2"},
        )

    def test_nota_no_desplaza_el_conteo(self):
        articles = split_labor_articles(
            "Art. 1.- texto Nota: Art. 90.- otro Art. 2.- final"
        )
        self.assertEqual(list(articles), ["1", "2"])

    def test_cambiar_solo_el_numero_invalida_la_cita(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            checker = root / "scripts" / "comparar_citas.py"
            checker.parent.mkdir()
            shutil.copyfile(Path(__file__).with_name(checker.name), checker)
            texts = root / "data" / "texto"
            texts.mkdir(parents=True)
            for norm in ("constitucion-2008", "codigo-trabajo"):
                (texts / f"{norm}.txt").write_text("", encoding="utf-8")
            source = root / "LeyesEcuador" / "CodigoTrabajo" / "Caso.lean"
            source.parent.mkdir(parents=True)
            quote = "texto ficticio de una licencia especial"
            labor = " ".join(f"Art. {n}.- base" for n in range(1, 153))
            labor += f" Art. 152.1.- otra licencia Art. 152.2.- {quote}"

            for number, expected in [("152.2", "sí"), ("152.1", "no"), ("152", "no")]:
                with self.subTest(number=number), patch("subprocess.run") as extract:
                    extract.return_value.stdout = labor.encode()
                    source.write_text(
                        f'/-- Art. {number}: "{quote}" -/', encoding="utf-8"
                    )
                    if expected == "sí":
                        runpy.run_path(str(checker))
                        report = root / "data/verificacion-citas.csv"
                        original = report.stat()
                        pending = report.with_suffix(".csv.tmp")
                        pending.write_bytes(b"ejecucion interrumpida")
                        runpy.run_path(str(checker))
                        self.assertFalse(pending.exists())
                        self.assertEqual(
                            report.stat().st_mtime_ns, original.st_mtime_ns
                        )
                    else:
                        with self.assertRaises(SystemExit) as error:
                            runpy.run_path(str(checker))
                        self.assertEqual(error.exception.code, 1)
                    with (root / "data" / "verificacion-citas.csv").open(
                        encoding="utf-8"
                    ) as handle:
                        (row,) = csv.DictReader(handle)
                    self.assertEqual(row["articulos_citados"], number)
                    self.assertEqual(row["articulo_encontrado"], "152.2")
                    self.assertEqual(row["en_articulo_citado"], expected)
