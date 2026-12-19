# Microsimulación fiscal y análisis fiscal independiente en América Latina, con foco en Ecuador (notas al 12-dic-2026)

Notas de investigación. Cada afirmación lleva su fuente. Lo que no se pudo verificar en esta sesión está en "Gaps". Varias fuentes de UNU-WIDER (PDF) devolvieron 403 al descargar, así que algunos detalles del modelo vienen de las páginas resumen y no del informe completo.

## 1. ECUAMOD (UNU-WIDER SOUTHMOD): quién, datos, políticas, acceso, versiones, estudios

### Takeaway
ECUAMOD es el único modelo de microsimulación impuestos-transferencias abierto (para investigación no comercial) de Ecuador. Lo lanzó UNU-WIDER en 2016 con el IAEN y el equipo de EUROMOD (ISER, Essex). Hoy su socio local es FLACSO Ecuador y lo coordina H. Xavier Jara (LSE III). Corre en el software EUROMOD sobre ENEMDU de diciembre (2019 a 2022) y ENIGHUR 2011/12, y simula políticas de 2011 a 2024. El SRI no figura como socio. Funcionarios del BCE y de los ministerios de economía y finanzas han recibido capacitación.

### Cited Findings
- ECUAMOD se lanzó en 2016. Se desarrolló con el Instituto de Altos Estudios Nacionales (IAEN) y el equipo EUROMOD del ISER (Universidad de Essex). El socio de país actual es FLACSO Ecuador. — [UNU-WIDER, página ECUAMOD](https://wider.unu.edu/node/153113)
- Simula políticas de 2011 a 2024. Datos: ENIGHUR 2011/12 y ENEMDU de diciembre de 2019, 2020, 2021 y 2022, con resultados representativos a nivel nacional y subnacional. — [UNU-WIDER, página ECUAMOD](https://wider.unu.edu/node/153113)
- Acceso: gratis para investigación no comercial, por solicitud en un formulario de WIDER ("You may request access to the model"). — [UNU-WIDER, página ECUAMOD](https://wider.unu.edu/node/153113)
- La última versión que lista la página es la v5.1, con informe de país v5.1; la v5.0 también aparece. No se pudo abrir el informe v5.1 para confirmar fecha ni años de política. — [UNU-WIDER, página ECUAMOD](https://wider.unu.edu/node/153113)
- Informe v4.3 (mayo de 2024, bundle SOUTHMOD_A2.0, software EUROMOD). Autores: H. Xavier Jara, Fernando Martín, Lourdes Montesdeoca, Leonardo Vera y María Gabriela Colmenarez (LSE III, FLACSO Ecuador, UNU-WIDER, SASPRI). Según una búsqueda, cubre 2011 a 2023. — [UNU-WIDER, informe v4.3](https://wider.unu.edu/publication/southmod-country-report-ecuador-ecuamod-v43); [PDF v4.3](https://www.wider.unu.edu/sites/default/files/Publications/Report/PDF/CR-ECUAMOD-v4-3.pdf)
- Informes anteriores: v1.2 (2018), v1.4 (2011 a 2018, julio de 2019; Jara, Lee, Montesdeoca, Varela), v1.5 (2020) y v2.0 (2011 a 2020, septiembre de 2021). — [v1.4](https://www3.wider.unu.edu/sites/default/files/Publications/Report/PDF/SOUTHMOD-Ecuador-2019-V1.4.pdf); [v1.5](https://www3.wider.unu.edu/sites/default/files/Publications/Report/PDF/SOUTHMOD-Ecuador-v1-5.pdf); [v2.0](https://www3.wider.unu.edu/sites/default/files/Publications/Report/PDF/SOUTHMOD-Ecuador-v2-0.pdf)
- Varias capacitaciones desde 2016, con funcionarios del Banco Central del Ecuador y de los "Ministries of Economic Policy and Finance of Ecuador". La primera fue en Quito en febrero de 2017. — [UNU-WIDER, página ECUAMOD](https://wider.unu.edu/node/153113); [primera capacitación](https://www.wider.unu.edu/event/ecuamod-training-tax-benefit-microsimulation-model-ecuador)
- La página de ECUAMOD no menciona al SRI. — [UNU-WIDER, página ECUAMOD](https://wider.unu.edu/node/153113)
- Estudios con ECUAMOD que lista WIDER: seguro de desempleo y protección de ingresos; ajustes por ingresos altos y reformas tributarias; estabilizadores automáticos y políticas de emergencia en el COVID-19; efectos sobre empleo y pobreza de políticas "in-work"; elección discreta de oferta laboral e informalidad. — [UNU-WIDER, página ECUAMOD](https://wider.unu.edu/node/153113)
- Trabajos fundacionales: estudio de factibilidad de Jara (WIDER WP 2015/128); Amores y Jara, tres reformas hipotéticas contra la pobreza en la vejez con ECUAMOD v1.0 (EUROMOD WP EM 2/18); Jara y Varela sobre redistribución (WIDER WP 2017/177). — [WP 2015/128](https://www.wider.unu.edu/sites/default/files/Publications/Working-paper/PDF/wp2015-128.pdf); [EM 2/18](https://www.iser.essex.ac.uk/research/publications/working-papers/euromod/em2-18.pdf); [WP 2017/177](https://econpapers.repec.org/RePEc:unu:wpaper:wp2017-177)

### Inferences
- ECUAMOD es un modelo de hogares estático y sin módulo de empresas. Sus datos de entrada (ENEMDU) son de acceso público del INEC, pero el modelo (parámetros y código EUROMOD) se pide por formulario y no está en un repositorio público con historial de versiones. Por eso queda espacio para un motor abierto y versionado que además incluya empresas (estados financieros de Supercías).
- Que el SRI no aparezca como socio sugiere que ECUAMOD no usa microdatos administrativos de declaraciones. Su impuesto a la renta se imputa desde la encuesta (inferencia, sin verificar en el informe completo).

### Gaps
- No se pudo abrir el PDF de los informes v4.3 ni v5.1 (403). Faltan la lista exacta de políticas simuladas y no simuladas (IR, IVA, aportes IESS, BDH, pensiones, décimos, etc.), la validación contra la recaudación del SRI y la fecha de la v5.1.
- No se encontraron estudios de la Universidad Andina ni de la PUCE ligados a ECUAMOD.

## 2. Otros modelos SOUTHMOD/EUROMOD en la región y estudios de incidencia (CEQ, BM, BID, CEPAL)

### Takeaway
SOUTHMOD tiene cuatro modelos andinos coordinados por Xavier Jara en LSE III: BOLMOD, COLMOD, ECUAMOD y PERUMOD. Las versiones públicas más recientes encontradas son de 2024. La incidencia fiscal tipo CEQ para Ecuador tiene como referencia el CEQ WP 28 (2015), con datos de 2011.

### Cited Findings
- LSE III lista BOLMOD, COLMOD, ECUAMOD y PERUMOD. Xavier Jara coordina su mantenimiento y uso. LSE III es socio de SOUTHMOD desde 2022, con financiamiento de Norad. — [LSE III SOUTHMOD](https://www.lse.ac.uk/International-Inequalities/Research/Global-Inequalities-Observatory/SOUTHMOD-simulating-tax-and-benefit-policies-for-development); [UNU-WIDER ECUAMOD](https://wider.unu.edu/node/153113)
- BOLMOD v2.1 (Bolivia): Cristina Arancibia y David Macas, 2019 a 2023, mayo de 2024. — [PDF BOLMOD v2.1](https://www.wider.unu.edu/sites/default/files/Publications/Report/PDF/CR-BOLMOD-v2-1.pdf); [BOLMOD v2.0](https://wider.unu.edu/publication/southmod-country-report-bolivia-bolmod-v20)
- COLMOD (Colombia): informes v2.3 y v2.4, hechos por el Observatorio de Desarrollo y Política Social (ODEPS) de la Universidad Externado. — [COLMOD v2.3](https://wider.unu.edu/publication/southmod-country-report-colombia-colmod-v23); [COLMOD v2.4](https://wider.unu.edu/publication/southmod-country-report-colombia-colmod-v24)
- PERUMOD v2.5 (Perú): Javier Torres y Rodrigo Chang, Universidad del Pacífico, 2019 a 2023, mayo de 2024. — [PERUMOD v2.5](https://wider.unu.edu/publication/southmod-country-report-peru-perumod-v25)
- CEQ WP 28, "Social Spending, Taxes and Income Redistribution in Ecuador" (febrero de 2015), de F. P. Llerena Pinto, M. C. Llerena Pinto, M. A. Llerena Pinto y R. Saá. Datos de 2011 (ENIGHUR). Encuentra que los impuestos directos son progresivos. El antecedente es Arteta (2006), con ENIGHUR 2003-04. — [CEQ WP 28](https://commitmentoequity.org/publications_files/Ecuador/CEQWPNo28%20SocSpendTaxIncomeRedistEcuador%20Feb%202015.pdf)
- El PNUD publicó un análisis del sistema tributario de Ecuador (Serie PDS n.º 45, dic. 2023 / ene. 2024). — [PNUD PDS 45](https://www.undp.org/sites/g/files/zskgke326/files/2024-01/undp-rblac-pds-number45-tributario-ecuador-es.pdf)
- Hay un documento del Banco Mundial de 2024 con análisis fiscal y distributivo de Ecuador (aparece en la búsqueda de CEQ, sin abrir). — [Banco Mundial 2024](https://documents1.worldbank.org/curated/en/099050924131583105/pdf/P17797312232cd05b1881f1bffe33c0cfd2.pdf)

### Inferences
- No apareció ningún "LATAMMOD" único. La red regional es SOUTHMOD (WIDER y LSE), con un modelo por país.

### Gaps
- No se verificaron: un CEQ de Ecuador más reciente que 2011 (Banco Mundial o CEQ Institute), herramientas del BID para simular reformas en Ecuador, ni estudios de CEPAL con microsimulación para Ecuador. El PDF del Banco Mundial de 2024 no se abrió.
- No se buscaron modelos fuera de SOUTHMOD (p. ej., Uruguay o Brasil con microsimuladores propios).

## 3. Ecuador: dictamen del MEF, consejo fiscal, think tanks

### Takeaway
El art. 74, núm. 15, del COPLAFIP obliga al MEF a emitir un dictamen previo, obligatorio y vinculante sobre normas con impacto en recursos públicos. Para leyes, eso aplica solo a los proyectos de iniciativa del Ejecutivo, y el dictamen se emite antes de enviarlos a la Asamblea. Ecuador no tiene consejo fiscal independiente ni oficina presupuestaria en la Asamblea: el COPLAFIP vigente (última reforma en el R.O. 142 de 13-X-2025) no los menciona.

### Cited Findings
- Texto del art. 74, núm. 15, COPLAFIP: "Dictaminar en forma previa, obligatoria y vinculante sobre todo proyecto de ley, decreto, acuerdo, resolución, o cualquier otro instrumento legal o administrativo que tenga impacto en los recursos públicos o que genere obligaciones no contempladas en los presupuestos del Sector Público no Financiero, exceptuando a los Gobiernos Autónomos Descentralizados. Las Leyes a las que hace referencia este numeral serán únicamente las que provengan de la iniciativa del Ejecutivo en cuyo caso el dictamen previo tendrá lugar antes del envío del proyecto de ley a la Asamblea Nacional". Las decisiones que renuncien a ingresos del PGE sin dictamen favorable son nulas. — [COPLAFIP, texto del MEF, última reforma R.O. 142 13-X-2025](https://ire.finanzas.gob.ec/content/2026/legal/COPLAFIP_RO_142_2025.pdf)
- Art. 74, núm. 14: el MEF debe "participar y asesorar" en proyectos de ley con incidencia en los recursos del sector público. Núm. 17: dictamen vinculante sobre la disponibilidad de recursos para incrementos salariales pactados. La normativa del IESS, ISSFA e ISSPOL con impacto fiscal directo requiere dictamen favorable previo. — [COPLAFIP](https://ire.finanzas.gob.ec/content/2026/legal/COPLAFIP_RO_142_2025.pdf)
- En la práctica, el dictamen se adjunta al oficio presidencial que envía el proyecto ("En cumplimiento del numeral 15 del artículo 74 ... adjunto el respectivo dictamen emitido por el Ministerio de Economía y Finanzas"). Un ejemplo es la ley de urgencia de 2022, con el oficio MEF-VGF-2022-0388-O citado en el informe legislativo. — [Informe 1er debate, Asamblea 2022](https://www.asambleanacional.gob.ec/sites/default/files/private/asambleanacional/filesasambleanacionalnameuid-29/Leyes%202013-2017/1833-glasso/Inf_1er_debate_Ley_Transf_Dig_Audivisual_AN-CDEP-2022-0298-M.pdf); [Oficio T.117-SGJ-24-0047, ene. 2024](https://www.lahora.com.ec/wp-content/uploads/2024/01/Oficio-No.-T.-117-SGJ-24-0047.pdf) (no se pudo abrir, 403)
- En la sentencia 32-21-IN/21 de la Corte Constitucional consta la posición del MEF: las reformas de origen legislativo que crean obligaciones no previstas en el PGE contravienen el art. 135 de la Constitución, y algunas iniciativas no analizaron su impacto fiscal. — [Corte Constitucional (resumen de búsqueda)](https://esacc.corteconstitucional.gob.ec/storage/api/v1/10_DWL_FL/e2NhcnBldGE6J2VzY3JpdG8nLCB1dWlkOicyYmM4MTUzNy00NjJkLTQwNGUtYTJkYi04ZmFmNDU4OTEyOTEucGRmJ30=)
- El MEF publica informes de seguimiento de las reglas fiscales (anual 2024, anual 2025, trimestrales 2025 y I trimestre 2026). — [Seguimiento reglas fiscales 2025](https://www.finanzas.gob.ec/wp-content/uploads/2026/03/Informe-Seguimiento-a-las-Reglas-Fiscales-2025.pdf); [I trim. 2026](https://www.finanzas.gob.ec/wp-content/uploads/2026/07/Informe-de-Seguimiento-a-las-Reglas-Fiscales-I-trimestre-2026-publicacion.pdf)
- Una búsqueda en el texto vigente del COPLAFIP no encontró "consejo fiscal", "fiscal independiente" ni "institución fiscal". — [COPLAFIP](https://ire.finanzas.gob.ec/content/2026/legal/COPLAFIP_RO_142_2025.pdf) (búsqueda propia en el PDF)
- Para la reforma del IVA de 2024, la Comisión de Desarrollo Económico de la Asamblea estimó unos USD 1.777 millones anuales con su texto, frente a unos USD 1.306 millones del Gobierno. — [Primicias, comisión](https://primicias.ec/noticias/economia/reforma-tributaria-iva-empresas-bancos); [Primicias, Gobierno](https://primicias.ec/noticias/economia/iva-reforma-tributaria-daniel-noboa)

### Inferences
- Los proyectos de iniciativa legislativa no reciben un costeo oficial previo. La Asamblea no tiene una unidad técnica propia de costeo (no se encontró ninguna), así que sus cifras dependen de la información del Ejecutivo o del SRI. Ese es el hueco que una oficina tipo PBO o un motor abierto podría llenar.
- No se encontró que los dictámenes del MEF se publiquen de forma sistemática: aparecen como anexos en los expedientes legislativos. Su contenido (método, supuestos) no se pudo revisar.

### Gaps
- No se pudo leer el texto de un dictamen del MEF para describir su contenido (extensión, método, si cuantifica efectos distributivos).
- No se verificó qué hacen en costeo de reformas Grupo FARO, CEDES, el Observatorio de Política Fiscal, Fundación Ecuador Libre ni IDEA. Las búsquedas no devolvieron análisis propios de esas organizaciones.

## 4. SRI: estadísticas, gasto tributario, microdatos, estimaciones de reformas

### Takeaway
El SRI estima cada año el gasto tributario para la proforma del PGE, con manual, nota metodológica y hoja de cálculo. Lo desagrega por deciles con declaraciones de IR (formulario 102 y anexos de relación de dependencia). Publica estadísticas de recaudación (incluida la herramienta Saiku) y atiende pedidos de información con fines académicos sin costo, pero la información es reservada (art. 101 LRTI). No se encontró un archivo público de microdatos anonimizados de declaraciones.

### Cited Findings
- El oficio SRI-SRI-2025-0253-OF (1-oct-2025) remite al MEF la estimación del gasto tributario 2024 y las proyecciones 2025-2028, con manual, informe, nota metodológica y hoja de cálculo. El SRI incorporó el cambio de las Cuentas Nacionales del BCE desde la estimación de 2023. — [MEF, Gasto Tributario (oct. 2025)](https://www.finanzas.gob.ec/wp-content/uploads/2025/10/3.-Gasto-Tributario.pdf)
- El gasto tributario de renta en 2024 fue de USD 1.871,51 millones (28,30 % del gasto tributario total, 1,50 % del PIB). — [Infografía MEF Gasto tributario 2024](https://www.finanzas.gob.ec/wp-content/uploads/2026/06/Infografia-Gasto-tributario-2024.pdf)
- La proforma 2027 incluye una estimación del SRI: 2025 como ejercicio cerrado y 2026 a 2029 como proyecciones. — [Teleamazonas](https://www.teleamazonas.com/actualidad/noticias/economia/proforma-2027-ecuador-dejara-recaudar-beneficios-tributarios-132268/)
- El SRI desagrega el gasto tributario de personas naturales por deciles de ingreso con el formulario 102 y los anexos de relación de dependencia. — [Primicias](https://www.primicias.ec/economia/beneficios-exoneraciones-impuestos-personas-empresas-gasto-salud-educacion-109812/)
- Hay un trámite de "requerimientos de información tributaria con fines académicos" para investigadores, tesistas y estudiantes, sin costo, que pide carta y respaldo académico. Base legal: art. 101 LRTI, que declara reservada la información tributaria. — [gob.ec, trámite SRI](https://www.gob.ec/sri/tramites/requerimientos-informacion-tributaria-fines-academicos-0)
- Hay un trámite de estadísticas agregadas de recaudación (SRI-025-01-01). Además, trabajos académicos usan la plataforma Saiku de "estadísticas multidimensionales" del SRI. — [gob.ec, estadísticas agregadas](https://www.gob.ec/sri/tramites/consulta-estadisticas-agregadas-recaudacion-impuestos-administrados-servicio-rentas-internas); [UPS tesis](https://dspace.ups.edu.ec/bitstream/123456789/24401/1/UPS-MSQ516.pdf)
- IVA al 15 % (2024): el SRI preparó la estimación de USD 1.306 millones anuales, anexa al proyecto. La recaudación de IVA en 2024 fue de USD 9.767 millones, 15,6 % más que los USD 8.444 millones de 2023. El Decreto 470 (4-dic-2024) mantuvo el 15 % para 2025. — [Primicias](https://primicias.ec/noticias/economia/iva-reforma-tributaria-daniel-noboa); [El Comercio](https://www.elcomercio.com/actualidad/negocios/iva-del-15-cumple-un-ano-en-ecuador-estas-son-las-cifras/)
- El MEF publica informes de seguimiento al Plan de Fortalecimiento y Sostenibilidad Fiscal, que dan seguimiento a medidas y recaudación (julio y octubre de 2025). — [MEF jul. 2025](https://www.finanzas.gob.ec/wp-content/uploads/2026/01/Informe-de-Seguimiento-al-Plan-de-Fortalecimiento-y-Sostenibilidad-Fiscal-Julio-2025.pdf)

### Inferences
- Las estimaciones de impacto existen (gasto tributario, anexos de proyectos), pero son agregadas y de recaudación, no distributivas por hogar. El modelo detrás de ellas no es público.

### Gaps
- No se verificaron estimaciones publicadas del SRI o el MEF para la Ley de Desarrollo Económico (nov. 2021) ni para las leyes económicas de 2023.
- No se confirmó si el SRI publica tabulados de IR por tramo de ingreso, ni si existe un archivo de microdatos anonimizados (tipo "muestra de declaraciones").

## 5. Instituciones fiscales independientes de la región: ¿costean reformas? ¿usan microsimulación?

### Takeaway
Se verificó que el CFA de Chile (Ley 21.148) evalúa en el Congreso proyectos grandes en 2025-2026 (reforma previsional, proyecto de "Reconstrucción Nacional"), con foco en riesgos fiscales y no en distribución. En México, el CIEP (think tank) usa "herramientas de simulación" propias para el paquete fiscal 2026. Sobre Perú, Colombia, Uruguay y Brasil no se obtuvo evidencia en esta sesión.

### Cited Findings
- El CFA de Chile es un organismo autónomo, técnico y consultivo creado por la Ley 21.148. — [Ley 21.148](https://www.bcn.cl/leychile/navegar?idNorma=1129007)
- En mayo de 2026 el CFA presentó ante las comisiones de Hacienda sus observaciones al proyecto de "Reconstrucción Nacional" del gobierno de Kast: 11 riesgos fiscales y déficit al menos hasta 2031. — [CNN Chile](https://www.cnnchile.com/pais/la-dura-advertencia-del-cfa-sobre-la-mega-reforma-de-kast-identifica-11-riesgos-fiscales-y-asegura-que-el-proyecto-presenta-deficit-al-menos-hasta-2031/); [Emol](https://www.emol.com/noticias/Nacional/2026/05/08/1199423/oposicion-diferencia-vision-cfa.html)
- El CFA publicó en junio de 2025 un informe sobre los riesgos fiscales de la reforma previsional (Ley 21.735). — [CFA, cms.hacienda.cl](https://cms.hacienda.cl/cfa/assets/documento/descargar/553ce4560b486/1749747299)
- El SII de Chile publica cada año el gasto tributario (p. ej., 2025-2031). — [SII](https://www.sii.cl/aprenda_sobre_impuestos/estudios/gasto_tributario_2025-2031.pdf)
- El CIEP (México) basa sus proyecciones del paquete 2026 en datos históricos y en "herramientas de simulación del CIEP". El Centro de Estudios de las Finanzas Públicas (CEFP) de la Cámara de Diputados es la oficina presupuestaria legislativa mexicana y publica notas sobre los paquetes. — [CIEP boletín oct. 2025](https://ciep.mx/wp-content/uploads/2025/10/Boletin-de-Cambios-Propuestos-en-la-Miscelanea-2026_01-de-Octubre-JHR.pdf); [CEFP](https://www.cefp.gob.mx/publicaciones/documento/2025/cefp0392025.pdf)

### Inferences
- Los consejos fiscales de la región se centran en la sostenibilidad y las reglas fiscales (agregados). La microsimulación distributiva de reformas la hacen sobre todo la academia (SOUTHMOD) y think tanks, no los consejos.

### Gaps
- Sin verificar en esta sesión (solo conocimiento previo, no citar sin confirmar): Consejo Fiscal del Perú (opiniones sobre proyectos de ley con costo), Comité Autónomo de la Regla Fiscal de Colombia (CARF, Ley 2155 de 2021), Consejo Fiscal Asesor de Uruguay, IFI del Senado de Brasil (2016), y si el CIEP ofrece simuladores públicos en línea.

## 6. Estudios de impacto del salario básico unificado (SBU) en Ecuador

### Takeaway
No se encontró ninguna microsimulación del SBU (ni con ECUAMOD ni oficial). La evidencia es econométrica (tesis universitarias) o descriptiva (prensa y consultoras). El SBU es de USD 482 en 2026 y será de USD 500 desde el 1-ene-2027.

### Cited Findings
- El SBU es de USD 482 en 2026 y sube a USD 500 en 2027. Según una consultora, el 59,6 % de los trabajadores con empleo e ingresos gana menos de USD 500. — [Primicias](https://www.primicias.ec/economia/trabajadores-ecuador-salario-basico-empleo-informal-138050/)
- Según el INEC, el 52,8 % de los ocupados estaba en el sector informal en 2025. — [Primicias](https://www.primicias.ec/economia/trabajadores-ecuador-salario-basico-empleo-informal-138050/)
- Universidad del Azuay (ENEMDU 2010, 2019 y 2023): el salario mínimo no incide significativamente en el acceso al empleo adecuado urbano. — [UAzuay](https://dspace.uazuay.edu.ec/bitstream/datos/17136/1/22661.pdf)
- Universidad Católica de Cuenca (2011 a 2024): relación positiva entre el salario mínimo y el empleo informal por sector. — [UCACUE](https://dspace.ucacue.edu.ec/bitstreams/2d980f81-9146-4876-b81b-669b923c46b8/download)
- Hay una tesis de FLACSO de 2025 que aparece en la búsqueda sobre el tema (sin abrir). — [FLACSO 2025](https://repositorio.flacsoandes.edu.ec/bitstream/10469/23572/2/TFLACSO-2025JSJJ.pdf)
- Análisis de prensa sobre salario mínimo, productividad y empleo formal. — [Revista Gestión/Primicias](https://www.primicias.ec/revistagestion/analisis/salario-minimo-sube-productividad-empleo-formal-ecuador-116450/)

### Inferences
- Un motor que combine ENEMDU (trabajadores) con estados financieros de Supercías (costo laboral de las empresas) podría simular el efecto mecánico del SBU sobre salarios, aportes al IESS, décimos y masa salarial. No se encontró que alguien lo haga hoy.

### Gaps
- No se verificó si el MDT o el MEF publican el informe técnico que respalda la fijación anual del SBU, ni sus estimaciones de impacto.
