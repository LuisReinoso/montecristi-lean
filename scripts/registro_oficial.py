# ============================================================
# Listado de ediciones del Registro Oficial
# Author: Daniel Sanchez
# Purpose: Función compartida por los scripts de descarga: lista las
#          ediciones de un tipo en un mes con el endpoint AJAX de WordPress
#          del sitio del Registro Oficial.
# Inputs:  registroficial.gob.ec
# Outputs: Lista de ediciones (título, número, fecha, URL del PDF)
# ============================================================

# %% 0. Setup
import json
import re
import urllib.parse
import urllib.request

listing_url = "https://www.registroficial.gob.ec/wp-admin/admin-ajax.php"
user_agent = "Mozilla/5.0 (montecristi-lean)"

# Ids internos del sitio. El año 2001 es 1956 y suben de uno en uno hasta
# 2023 (1978); 2024, 2025 y 2026 saltan a 1998, 2000 y 2002. Los meses son
# 1979 (enero) a 1990 (diciembre) para todos los años.
year_ids = {year: 1956 + year - 2001 for year in range(2001, 2024)}
year_ids |= {2024: 1998, 2025: 2000, 2026: 2002}
month_ids = {month: 1978 + month for month in range(1, 13)}
# Carpetas: Registro Oficial, Suplementos, Ediciones Constitucionales e
# Índice mensual de legislación.
folder_ids = {
    "registro_oficial": 1954,
    "suplemento": 1991,
    "constitucional": 1995,
    "indice": 1993,
}

spanish_months = {
    "enero": 1,
    "febrero": 2,
    "marzo": 3,
    "abril": 4,
    "mayo": 5,
    "junio": 6,
    "julio": 7,
    "agosto": 8,
    "septiembre": 9,
    "octubre": 10,
    "noviembre": 11,
    "diciembre": 12,
}


def list_month(folder: str, year: int, month: int) -> list[dict]:
    """Todas las ediciones de un tipo en un mes, recorriendo las páginas de 12."""
    editions = []
    page = 1
    while True:
        form = urllib.parse.urlencode(
            {
                "action": "get_term_post_kilur_con_imagen",
                "year_id": year_ids[year],
                "mes_id": month_ids[month],
                "id_carpeta": folder_ids[folder],
                "name_folder": "",
                "page": page,
            }
        ).encode()
        request = urllib.request.Request(
            listing_url, data=form, headers={"User-Agent": user_agent}
        )
        body = urllib.request.urlopen(request, timeout=60).read()
        html = json.loads(body)["data"]

        # Cada tarjeta trae tipo, número, fecha y enlace de descarga.
        cards = re.findall(
            r"card__title_post_imagen'>([^<]*)</h4>\s*"
            r"<h4 class='card__title_numero_imagen'>[^<]*?(\d+)\s*</h4>\s*"
            r"<p class='txt_fecha_post_imagen'>[^,]*,\s*(\d+)\s+(\w+)\s+(\d{4})</p>\s*"
            r"<p class='txt_fecha_post_imagen'>[^<]*</p>\s*"
            r"<a href='([^']+)'",
            html,
        )
        if not cards:
            return editions
        for title, number, day, month_name, year_text, url in cards:
            month_number = spanish_months[month_name.lower()]
            editions.append(
                {
                    "titulo": title.strip(),
                    "numero": int(number),
                    "fecha": f"{year_text}-{month_number:02d}-{int(day):02d}",
                    "url": url.replace("http://", "https://"),
                }
            )
        page += 1
