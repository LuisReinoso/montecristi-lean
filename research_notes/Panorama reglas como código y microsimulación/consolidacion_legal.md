# Consolidación, versionado, referencias cruzadas e IA jurídica: inventario para Ecuador (diciembre de 2026)

Notas de investigación del 12 de diciembre de 2026. Sobre la confianza de las fuentes: la información de Ecuador sale sobre todo de páginas de proveedores y directorios de MCP. Los proyectos legalize-* se verificaron en su repositorio, en el sitio o en el registro de paquetes. Los datos marcados "(conocimiento previo, no reverificado en esta sesión)" no se comprobaron en línea en esta sesión y deben confirmarse antes de publicarlos.

## 1. Fuentes comerciales y gratuitas de Ecuador (Lexis, Fiel Web/Ediciones Legales, CEP, derechoecuador, Registro Oficial, Asamblea, Corte Constitucional)

### Takeaway
Ecuador no tiene un texto consolidado oficial, gratuito y versionado. La consolidación con historial y comparación de versiones existe solo detrás de un muro de pago, en Lexis (planes LOYAL y TOTAL). Ediciones Legales (Fielweb) y CEP ofrecen funciones parecidas de "evolución normativa". Ningún proveedor publica precios.

### Cited Findings
- Lexis Ecuador tiene dos planes. LOYAL "cuenta con las funciones clásicas de LEXIS", entre ellas "legislación actualizada e histórica". TOTAL es "el servicio PREMIUM de LEXIS", con "afectaciones históricas" de las leyes y un gestor de causas judiciales. Nota: LOYAL es un plan de suscripción, no un asistente de IA, aunque la pregunta inicial lo trataba como asistente. — [Lexis, biblioteca: Constitución](https://www.lexis.com.ec/biblioteca/constitu)
- Lexis anuncia un "comparativo de normas" que "te permite comparar entre varias versiones de una ley". La página no aclara si la función está en LOYAL o solo en TOTAL. — [Lexis, biblioteca](https://www.lexis.com.ec/biblioteca/constitu)
- Lexis dice cubrir normativa "desde el año 1830, incluyendo reformas y normas históricas", con imágenes de los Registros Oficiales originales desde 1830. — [Lexis, biblioteca](https://www.lexis.com.ec/biblioteca/constitu)
- Lexis anuncia "LEXIS IA", con dos herramientas: "Legislación IA" y "Jurisprudencia IA". Según la empresa, las respuestas se basan en su propia base de datos. Es material promocional. — [Blog de LEXIS: Lexis IA](https://www.lexis.com.ec/blog/legaltech/lexis-ia-la-revolucion-de-la-inteligencia-artificial-en-el-derecho-ecuatoriano)
- La página de planes de Lexis habla de "Descuentos especiales para suscripciones anuales", pero no muestra precios ("No hay productos disponibles"). — [Lexis, biblioteca](https://www.lexis.com.ec/biblioteca/constitu)
- "eSilec" (nombre del sistema de Lexis) no aparece en las páginas actuales de Lexis revisadas. — [Lexis, biblioteca](https://www.lexis.com.ec/biblioteca/constitu)
- Ediciones Legales anuncia "Fielweb +vip" como "La IA jurídica que ya está cambiando el futuro". — [Ediciones Legales en LinkedIn](https://ec.linkedin.com/in/edicioneslegales)
- Un manual de la base CEP (cepweb), publicado por la Universidad Técnica de Machala, define "evolución normativa" como el "historial de la normativa legal reformada, y organizada cronológicamente". — [Manual de cepweb, UTMachala (2019)](https://biblioteca.utmachala.edu.ec/wordpress/wp-content/uploads/2019/07/manual_cepweb.pdf)
- Derecho Ecuador (derechoecuador.com) publica artículos sobre herramientas de IA para abogados y menciona herramientas ajustadas al COIP y al COGEP, sin nombrarlas como productos de versionado. — [Derecho Ecuador](https://derechoecuador.com/?p=50872)
- Hay copias de ediciones del Registro Oficial de 2025 y 2026 alojadas en el repositorio de la Corte Constitucional (esacc.corteconstitucional.gob.ec), en PDF y por edición, no consolidadas. — [Ejemplo de PDF del Registro Oficial](https://esacc.corteconstitucional.gob.ec/storage/api/v1/10_DWL_FL/eyJjYXJwZXRhIjoicm8iLCJ1dWlkIjoiMzI3MTYzODItNDg3NC00MDRhLWFmMWUtYTk3ZmY1ZTdiMzhkLnBkZiJ9)
- Tesis de referencia: Mayra Alexandra Vela-Cevillano, "El acceso fáctico a la normativa ecuatoriana vigente en forma confiable, gratuita e inmediata para cualquier administrado", Maestría en Ciencia de la Legislación, Buenos Aires, marzo de 2020. Corrección: está en el repositorio de la Universidad del Salvador (racimo.usal.edu.ar), no en la UBA como decía el encargo. — [PDF de la tesis (USAL)](https://racimo.usal.edu.ar/7817/1/5000263022-El%20acceso%20f%C3%A1ctico%20a%20la%20normativa%20ecuatoriana%20vigente%20en%20forma%20confiable%2C%20gratuita%20e%20inmediata.pdf)
- La tesis cita un grupo focal de abogados del sector público (Vela y Feijoó, 2019). Para acceder a la legislación, los abogados usan páginas web de instituciones públicas (27 %), Google (23 %), códigos impresos de editoriales (19 %), suscripciones privadas (19 %) y consultas a colegas (8 %). El Registro Oficial es la "opción final", con 4 %. — [Tesis de Vela-Cevillano](https://racimo.usal.edu.ar/7817/1/5000263022-El%20acceso%20f%C3%A1ctico%20a%20la%20normativa%20ecuatoriana%20vigente%20en%20forma%20confiable%2C%20gratuita%20e%20inmediata.pdf)
- La tesis contrapone Ecuador con Argentina. Argentina tiene el Digesto Jurídico (Ley 24.967 de 1998, con la consolidación al 31 de marzo de 2013 aprobada por la Ley 26.939 de 2014) y dos sistemas gratuitos, Infoleg y SAIJ. — [Tesis de Vela-Cevillano](https://racimo.usal.edu.ar/7817/1/5000263022-El%20acceso%20f%C3%A1ctico%20a%20la%20normativa%20ecuatoriana%20vigente%20en%20forma%20confiable%2C%20gratuita%20e%20inmediata.pdf)
- vLex también vende contenido legal ecuatoriano. — [vLex, Ecuador](https://vlex.com/ecuador-law/)

### Inferences
- El hueco de mercado es claro. Lexis tiene el historial y la comparación de versiones, pero cerrados y con licencia que prohíbe redistribuir. El repo ya lo trata así: `data/raw/` no se redistribuye. No existe un equivalente abierto que se pueda leer por máquina.
- El dato de que el Registro Oficial sea la última opción (4 %) apoya la tesis de legalize-ec: la fuente primaria existe, pero no se usa para saber qué texto está vigente.

### Gaps
- No hay precios públicos de Lexis, Fielweb ni CEP.
- No encontré una página de producto que confirme el nombre "Evolución Normativa" en Fielweb. El término está confirmado para CEP (cepweb) y Lexis usa la frase "evolución normativa" en su promoción.
- No revisé directamente las funciones de búsqueda del sitio del Registro Oficial (registroficial.gob.ec), de la Asamblea Nacional ni del buscador de la Corte Constitucional. Por conocimiento previo, no reverificado: el Registro Oficial publica ediciones en PDF y no consolida, y la Asamblea publica proyectos y textos aprobados, no textos consolidados versionados.
- Solo pude extraer el texto de una parte de la tesis (unas 5.500 palabras), así que no tengo sus conclusiones finales.

## 2. IA jurídica y MCP para Ecuador (Deley, mkna, @ansvar/ecuadorian-law-mcp, otras)

### Takeaway
Existe al menos un MCP de leyes ecuatorianas (Ansvar Systems), pero ningún listado consultado menciona historial de reformas ni consulta a una fecha dada: es búsqueda de texto completo. No pude verificar "Deley" ni "mkna" más allá de un listado en Glama. Ningún producto ecuatoriano verificado ofrece un historial abierto, commit por reforma.

### Cited Findings
- `@ansvar/ecuadorian-law-mcp` (Ansvar Systems) se describe como "Ecuador legislation via MCP -- full-text search across statutes and provisions". Se instala con `npx @ansvar/ecuadorian-law-mcp@1.0.0` y tiene un endpoint alojado en `https://ecuadorian-law-mcp.vercel.app/mcp`. — [Ficha en mcp-find](https://mcp-find-web.vercel.app/servers/eu-ansvar-ecuadorian-law-mcp); [ClaudeMarket](https://www.claudemarket.ai/mcp/Ansvar-Systems/ecuadorian-law-mcp)
- Un listado de directorio nombra el Registro Oficial (registroficial.gob.ec) como fuente primaria de Ansvar y advierte que la cobertura "may vary by version". — [Ficha en mcp-find](https://mcp-find-web.vercel.app/servers/eu-ansvar-ecuadorian-law-mcp)
- Ansvar mantiene una serie de MCP por país: uruguayo, marfileño, brasileño, español y mexicano, entre otros. — [Socket: @ansvar/uruguayan-law-mcp](https://socket.dev/npm/package/@ansvar/uruguayan-law-mcp); [pkgstats: @ansvar/mexican-law-mcp](https://www.pkgstats.com/pkg:@ansvar/mexican-law-mcp)
- Estado al 12 de diciembre de 2026: el repositorio de GitHub `Ansvar-Systems/ecuadorian-law-mcp` devolvió 404 y el registro de npm no devolvió metadatos para el paquete. Podría haberse retirado, renombrado o hecho privado. No está confirmado. — consulta directa a github.com y registry.npmjs.org (sin URL que citar)
- Glama lista un conector llamado "mkna: Ecuador's official documents" (ai.mkna/mkna), pero la página de detalle devolvió 404. Los resultados de búsqueda no aportaron nada más. — [Glama, resultado de búsqueda](https://glama.ai/mcp/connectors/ai.mkna/mkna)
- La herramienta EcuDataMCP (DweskZ/EcuDataMCP), usada en este entorno, incluye herramientas de búsqueda de regulaciones (`search_regulaciones`, `get_regulacion_info`) sobre datos abiertos del gobierno ecuatoriano. Es un servidor MCP de datos, no de texto legal consolidado. — [EcuDataMCP en GitHub](https://github.com/DweskZ/EcuDataMCP)
- Contexto: el 15 de septiembre de 2026 el pleno de la Asamblea archivó el proyecto de Ley Orgánica de Regulación y Promoción de la IA, con 88 votos. — [ECIJA](https://www.ecija.com/actualidad-insights/mapa-regulatorio-de-la-inteligencia-artificial-donde-quedara-ecuador/index.md) (dato del resumen de búsqueda; conviene confirmarlo)
- Hay prensa sobre una "primera plataforma ecuatoriana de inteligencia artificial" de asesoría jurídica, pero el fragmento no la nombra. — [Corresponsables](https://www.corresponsables.com/ecu/actualidad/lo-mas-destacado-de-la-semana-en-noticias-de-sostenibilidad-y-rse-2/)
- Los competidores comerciales de IA verificados son LEXIS IA (Legislación IA y Jurisprudencia IA) y Fielweb +vip (ver la sección 1).

### Inferences
- Ninguno de los MCP verificados para Ecuador ofrece consultas como "qué decía el art. X en la fecha T" ni diffs por edición del Registro Oficial. legalize-ec sería el primero en hacerlo de forma abierta.
- La serie de Ansvar parece producida en masa: decenas de países con la misma plantilla. Es probable que use corpus de terceros sin historial de versiones. Es una inferencia y no está confirmada.

### Gaps
- No encontré ninguna fuente sobre "Deley": ni sitio, ni registro, ni prensa. No puedo afirmar que exista.
- No pude verificar qué hace "mkna" ni quién está detrás.
- No pude confirmar el estado real de `@ansvar/ecuadorian-law-mcp` (404 en GitHub, sin datos en npm).

## 3. legalize-es / legalize.dev, legalize-mx-mcp y legalize-mcp (Matematic Solutions)

### Takeaway
legalize.dev, de Enrique López, es el modelo más cercano a legalize-ec: una ley por archivo Markdown, un commit por reforma con la fecha oficial, y API REST y MCP con consultas a una fecha. Al 11 de diciembre de 2026 cubre 33 jurisdicciones, pero no a Ecuador ni a México. legalize-mx-mcp, de elimorals, cubre México con el mismo enfoque. legalize-mcp, de Matematic, es un MCP no oficial sobre el corpus de legalize-dev.

### Cited Findings
- legalize-es se creó en marzo de 2026. Enrique López, consultor de TI independiente, dice haberlo desarrollado en algo menos de cuatro horas con Claude Code. — [GIGAZINE (25 de abril de 2026)](https://gigazine.net/gsc_news/en/20260425-legalize-es/); [Xataka](https://www.xataka.com/aplicaciones/alguien-ha-cogido-12-000-leyes-espanolas-ha-pasado-a-codigo-fuente-autentica-joya-para-buscar-legislacion)
- Estructura de legalize-es: "Cada ley es un archivo; cada reforma es un commit con la fecha real de publicación oficial". Usa directorios `es/` para el Estado y `es-XX/` para las comunidades autónomas, con códigos ELI; un manifiesto `.legalize.yml`, y frontmatter YAML con el rango normativo. Cada commit lleva `Source-Date` (publicación) y `Effective-Date`, y hay un commit por fase de vigencia. Si el BOE no fija vigencia, se marca `effective_date_unknown_blocks`. — [GitHub legalize-dev/legalize-es](https://github.com/legalize-dev/legalize-es)
- La rama `main` de legalize-es tiene 63.940 commits. La fuente es la API de datos abiertos del BOE y su legislación consolidada. — [GitHub legalize-es](https://github.com/legalize-dev/legalize-es)
- Licencias: el código del pipeline (repo legalize-pipeline) es MIT. Los datos siguen las condiciones de reutilización del BOE, que exigen citar la fuente. Límites declarados: el historial depende de lo que dé el BOE, las imágenes se referencian sin copiarse y se excluyen los actos judiciales y las correcciones sueltas. — [GitHub legalize-es](https://github.com/legalize-dev/legalize-es)
- legalize.dev, actualizado el 11 de diciembre de 2026, lista 33 jurisdicciones: Andorra, España, Francia, Suecia, Austria, Alemania, Estonia, Chile, Lituania, Portugal, Uruguay, Letonia, Macedonia del Norte, Polonia, Grecia, Chequia, Bélgica, Noruega, Irlanda, Argentina, Italia, EE. UU., Países Bajos, Dinamarca, Suiza, Liechtenstein, Luxemburgo, Finlandia, la UE, Eslovaquia, Reino Unido, Colombia y Rumanía. Ecuador y México no están. — [legalize.dev](https://legalize.dev)
- Totales en legalize.dev: 871.943 leyes, 1.076.562 reformas y 6.660.896 artículos. Por país, los mayores son Portugal (179.193), Reino Unido (87.927), Italia (77.632) y Colombia (71.900). — [legalize.dev](https://legalize.dev)
- legalize.dev ofrece una API REST en JSON (leyes, reformas, diffs, búsqueda) y un conector MCP para leer el corpus, incluido "what a law said on a given date". Tiene una sección de precios sin cifras visibles y se declara "automated reproduction of official sources" y "not an official or verified legal text". El contacto es enrique@legalize.dev. — [legalize.dev](https://legalize.dev)
- Hay cifras de cobertura que no coinciden entre fuentes: 8.600, 12.000 o 12.235 leyes españolas, y "31 países y 659.425 leyes" en abril de 2026. Son cifras de prensa con distintas fechas de corte. — [Xataka](https://www.xataka.com/aplicaciones/alguien-ha-cogido-12-000-leyes-espanolas-ha-pasado-a-codigo-fuente-autentica-joya-para-buscar-legislacion); [civictech.guide](https://directory.civictech.guide/listing/spanish-legislation-now-versioned-as-git-repository-with-8600-laws)
- legalize-mcp, de Matematic Solutions (paquete PyPI v0.2.4, Apache-2.0), dice ser "Unofficial MCP server (not affiliated with legalize-dev)". Lee el corpus git público de 32 jurisdicciones (21 de la UE): at, be, cz, de, ee, es, eu, fi, fr, gr, ie, it, lt, lu, lv, nl, pl, pt, ro, se, sk, ad, ar, ch, cl, co, kr, li, no, uk, us y uy. Usa la "Legalize Format Spec v0.2", con frontmatter de 8 campos al estilo ELI. Cada respuesta lleva `source_url` (oficial), `github_url` y `human_readable_citation`. Herramientas: `legalize_list_countries`, `legalize_search_laws` (requiere `GITHUB_TOKEN`), `legalize_get_meta` y otras. Su README dice que "An official legalize-dev MCP server is in development against the legalize.dev API". — [PyPI legalize-mcp](https://pypi.org/project/legalize-mcp/); [GitHub matematicsolutions/legalize-mcp](https://github.com/matematicsolutions/legalize-mcp)
- legalize-mx-mcp, de elimorals (MIT, v0.1.0, beta pública, último commit el 30 de octubre de 2026, 10 estrellas): MCP y CLI para normas federales, estatales y municipales de México. Indexa unas 215.000 normas de 53 fuentes oficiales (catálogo de la SCJN, 31 congresos estatales y la Consejería de la CDMX, Cámara de Diputados, DOF, periódicos oficiales estatales y unos 600 portales municipales). Unas 34.000 normas tienen texto consolidado y versionado. Incluye un censo de los 2.478 municipios. — [ClaudePluginHub: legalize-mx](https://www.claudepluginhub.com/plugins/elimorals-legalize-mx)
- Herramientas de legalize-mx-mcp: `buscar_norma`, `leer_norma` (texto vigente o a una fecha), `articulo`, `historial` (reformas con fecha, decreto y artículos afectados), `diff` (cambios entre dos fechas, artículo por artículo), `fuentes`, `cobertura`, `dof_del_dia`, `leer_nota_dof` y `actualizar_indice`. El índice pesa unos 90 MB y se descarga de Hugging Face; el texto y el historial vienen de un repo público de GitHub. Se distribuye como plugin de Claude Code con una skill en español. — [ClaudePluginHub: legalize-mx](https://www.claudepluginhub.com/plugins/elimorals-legalize-mx)
- Otro MCP mexicano, `beg-lag/mcp-leyes`, responde preguntas sobre leyes federales según el texto vigente en una fecha dada, sin cuenta. — [claudemarketplaces: mcp-leyes](https://claudemarketplaces.com/mcp/beg-lag/mcp-leyes)

### Inferences
- legalize-ec puede adoptar el formato de legalize-dev (frontmatter, `Source-Date`/`Effective-Date`, manifiesto `.legalize.yml`) y así ser compatible con las herramientas existentes, como el MCP de Matematic y la API de legalize.dev. Incluso podría proponerse como la jurisdicción `ec` del proyecto. La diferencia de fondo está en la fuente: España tiene el BOE consolidado como insumo, y Ecuador no tiene un consolidado oficial. legalize-ec tendría que reconstruir la consolidación desde las ediciones del Registro Oficial, con el problema de licencias si se apoya en Lexis.
- legalize-mx-mcp es el mejor análogo latinoamericano en funciones (`historial`, `diff`, texto a una fecha), con México en un contexto de fuentes fragmentadas.

### Gaps
- No se ven los precios de la API de legalize.dev.
- No confirmé directamente el repositorio de legalize-mx-mcp en GitHub. Los datos vienen del README reproducido en el directorio.
- La API de GitHub no estaba habilitada en esta sesión, así que no pude obtener estrellas ni fechas de creación de los repos de legalize-dev.

## 4. Modelos internacionales y países latinoamericanos con ley consolidada y versionada oficial y gratuita

### Takeaway
Los modelos de referencia son legislation.gov.uk (consultas a una fecha), EUR-Lex con ELI (versiones consolidadas fechadas), Justice Laws de Canadá (XML con versiones en GitHub), USLM y el US Code (XML con puntos de publicación) y Akoma Ntoso (estándar OASIS). En América Latina, Chile (LeyChile, de la BCN) tiene el sistema oficial versionado más maduro. Colombia (SUIN-Juriscol), Argentina (Infoleg y SAIJ) y México (Cámara de Diputados) publican textos vigentes o con notas de reforma, con distintos grados de versionado. Ecuador no tiene nada equivalente.

### Cited Findings
- LeyChile (BCN) se lanzó en 2008. Tiene el texto completo de las normas y "sus versiones (disponibles desde 1998)", ofrece servicios web con el texto en XML y guarda las normas y sus vinculaciones en XML nativo. datos.bcn.cl publica datos enlazados de LeyChile. — [IFLA 2012, Sifaqui](https://cdn.ifla.org/past-wlic/2012/214-sifaqui-es.pdf); [Revista Bits, U. de Chile](https://revistasdex.uchile.cl/index.php/bits/article/download/1777/1722/6136)
- La BCN publica además la "Historia de la Ley" con las modificaciones de cada norma. — [BCN, Historia de la Ley](https://www.bcn.cl/historiadelaley/nc/historia-de-la-ley/8166)
- Akoma Ntoso es un estándar XML para representar, reutilizar e intercambiar documentos legislativos, jurídicos y parlamentarios. — [Revista Bits, U. de Chile](https://revistasdex.uchile.cl/index.php/bits/article/download/1777/1722/6136)
- Argentina: Digesto Jurídico (Leyes 24.967 y 26.939) e Infoleg y SAIJ, gratuitos. — [Tesis de Vela-Cevillano](https://racimo.usal.edu.ar/7817/1/5000263022-El%20acceso%20f%C3%A1ctico%20a%20la%20normativa%20ecuatoriana%20vigente%20en%20forma%20confiable%2C%20gratuita%20e%20inmediata.pdf)
- legalize.dev ya reproduce en git, a partir de fuentes oficiales, la legislación de Chile, Uruguay, Argentina y Colombia (71.900 normas). Es un indicio de que esos países publican textos consolidados que se pueden aprovechar. — [legalize.dev](https://legalize.dev)
- Comparativo de EE. UU.: Xcential diseñó USLM (United States Legislative Markup) y convirtió todo el US Code a USLM, lo que abrió la puerta al control de versiones de la ley. — [Data Foundation: Version Control for Law](https://datafoundation.org/news/blogs/335/335-Version-Control-for-Law-Tracking-Changes-in-the-US-Congress)
- Conocimiento previo, no reverificado en esta sesión:
  - legislation.gov.uk (The National Archives) permite ver cualquier disposición "as it stood" en una fecha (URL con `/YYYY-MM-DD`), con anotaciones de efectos y una API XML (CLML) y Akoma Ntoso. — [legislation.gov.uk](https://www.legislation.gov.uk)
  - EUR-Lex publica versiones consolidadas fechadas con identificadores ELI. — [EUR-Lex ELI](https://eur-lex.europa.eu/eli-register/about.html)
  - Justice Canada publica la ley consolidada federal en XML en GitHub (justicecanada/laws-lois-xml), con historial. — [GitHub laws-lois-xml](https://github.com/justicecanada/laws-lois-xml)
  - El US Code en USLM se publica con "release points". — [uscode.house.gov](https://uscode.house.gov/download/download.shtml)
  - LexML Brasil es un portal e identificador URN de normas, no un consolidador. Los textos compilados están en planalto.gov.br. — [LexML](https://www.lexml.gov.br)
  - SUIN-Juriscol (Colombia, Ministerio de Justicia) publica normas con notas de vigencia y modificaciones. — [SUIN-Juriscol](https://www.suin-juriscol.gov.co)
  - Akoma Ntoso es estándar OASIS (LegalDocML) desde 2018. — [OASIS LegalDocML](https://www.oasis-open.org/committees/legaldocml/)

### Inferences
- América Latina con texto oficial consolidado y gratuito: Chile (versiones fechadas desde 1998, XML) y, con menos versionado, Argentina, Colombia y México. Brasil compila en Planalto. Ecuador y, en parte, Perú dependen de editoriales privadas. Lo de Perú es una inferencia sin fuente en esta sesión.
- Para legalize-ec conviene combinar identificadores ELI o URN (estilo LexML) para cada artículo y versión con un mapeo a Akoma Ntoso, lo que facilita la interoperabilidad futura.

### Gaps
- No verifiqué en esta sesión las páginas oficiales de SUIN-Juriscol, LexML, legislation.gov.uk, EUR-Lex ni laws-lois-xml (los bloques de conocimiento previo están marcados).
- No hice una comparación sistemática país por país del versionado oficial en América Latina (Perú, Uruguay/IMPO, Costa Rica/SCIJ y otros).

## 5. Herramientas de análisis de impacto legislativo (grafos de referencias, comparación de proyectos, redes de citas)

### Takeaway
La herramienta oficial más avanzada de "qué cambia este proyecto en la ley vigente" es la Comparative Print Suite de la Cámara de Representantes de EE. UU. (de Xcential, sobre USLM). Ninguna herramienta latinoamericana verificada hace análisis de impacto de reformas. Lo más cercano son el `diff` entre fechas de legalize-mx-mcp y el "comparativo de normas" de Lexis.

### Cited Findings
- La Comparative Print Suite de la Cámara de EE. UU. muestra cómo un proyecto cambiaría la ley vigente, en qué difieren dos versiones de un proyecto y cómo una enmienda cambia un proyecto ("How an Amendment Changes a Bill", en la Advanced Edition). Se lanzó para toda la Cámara en octubre de 2022, tras un piloto con comités. — [Clerk QR, Comparative Print (CHA)](https://cha.house.gov/_cache/files/3/9/390c899d-e729-4f36-858a-95e714e40686/562D7B08D545367030A69C99C7D0D4DE.clerk-qr2-comparative-print-project.pdf); [Presentación del Clerk/GPO, World e-Parliament 2021](https://usgpo.github.io/innovation/resources/SlideDeck_UnitedStatesHouse_ComparativePrints-WorldeParliament2021-June-17-Released.pdf)
- Un informe del Clerk del 30 de diciembre de 2024 dice que la herramienta había dado servicio a 417 usuarios del personal de la Cámara. Si el US Code se actualiza, el sistema avisa cuando una enmienda no puede ejecutarse correctamente. — [Informes trimestrales del Clerk (CHA)](https://cha.house.gov/_cache/files/8/0/80476491-aaa6-48d4-8eb4-7d6e4cfadb12/A4CB6FA0A79A98056427D7273E3E0B0F4DD40F0FA8CB1FC311288F7B8882B600.clerk-qr17-comparative-print.pdf)
- Xcential creó USLM y convirtió el US Code, la base de esa comparación. — [Data Foundation](https://datafoundation.org/news/blogs/335/335-Version-Control-for-Law-Tracking-Changes-in-the-US-Congress)
- La herramienta `diff` de legalize-mx-mcp compara dos fechas artículo por artículo, y `historial` lista los decretos y artículos afectados. — [ClaudePluginHub: legalize-mx](https://www.claudepluginhub.com/plugins/elimorals-legalize-mx)
- La API de legalize.dev expone endpoints de reformas y diffs. — [legalize.dev](https://legalize.dev)
- La "Historia de la Ley" de la BCN registra las modificaciones de cada norma chilena. — [BCN](https://www.bcn.cl/historiadelaley/nc/historia-de-la-ley/8166)

### Inferences
- Un motor de impacto de reformas para Ecuador tendría que resolver lo mismo que la Comparative Print Suite: ejecutar instrucciones de enmienda ("sustitúyase el inciso…") sobre un texto base estructurado. Esa es justamente la pieza que falta en Ecuador. El grafo de referencias cruzadas entre artículos sería un paso adicional que no ofrece ninguna herramienta verificada para Ecuador.

### Gaps
- No obtuve fuentes en esta sesión sobre Xcential LegisPro, Lex Machina, grafos comerciales de citas (Shepard's, KeyCite) ni literatura académica sobre redes de citas legales. Por conocimiento previo, no reverificado: hay trabajos de Bommarito y Katz sobre la red de citas del US Code (2010), y de Fowler y colegas sobre redes de citas de la Corte Suprema de EE. UU. (2007). Conviene confirmarlos antes de citarlos.
- No encontré ningún grafo público de referencias cruzadas de la legislación ecuatoriana.
