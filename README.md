<p align="center"><img src="sitio/sello.svg" alt="Sello de Montecristi.lean: una balanza apoyada en el Chimborazo, bajo el sol" width="200"></p>

# Montecristi.lean

Formalización de normas ecuatorianas en [Lean 4](https://lean-lang.org/).
Página del proyecto: <https://danielstats.io/montecristi/>. La Constitución se redactó en
Montecristi y es la base de todo el ordenamiento; por eso el proyecto empieza por ella y lleva su nombre.

Esta primera versión cubre artículos de la Constitución de 2008 y del Código
del Trabajo.

*English summary: a Lean 4 formalization of Ecuadorian law, starting with the
2008 Constitution and the Labour Code. Each article becomes a definition that
computes what the law says, plus theorems that Lean checks: bounds,
monotonicity, and conformity of the Labour Code with the Constitution.*

## Qué hace

Cada artículo formalizado se escribe en tres partes:

1. **El texto.** El docstring cita el artículo tal como está en el texto
   consolidado (ver `docs/fuentes.md`).
2. **La regla.** Una definición que calcula lo que dice el artículo: cuántos
   días de vacaciones corresponden, cuánto se paga por un despido, si una
   persona vota obligatoriamente.
3. **Las propiedades.** Teoremas que Lean comprueba. Por ejemplo:
   - la indemnización por despido va siempre de 3 a 25 meses de remuneración
     y nunca baja con más tiempo de servicio;
   - el reparto de utilidades nunca entrega más que el 15 %;
   - el Art. 4 del Código del Trabajo es la misma regla que el Art. 326.2 de
     la Constitución;
   - la Constitución prevalece sobre el Código en cualquier conflicto.

Formalizar obliga a resolver lo que el texto deja abierto. Cada decisión de
ese tipo está numerada en `docs/interpretaciones.md` y citada en el código.
Cada una dice su fundamento; no son criterios de ningún tribunal.

## Compilar

Hace falta [elan](https://github.com/leanprover/elan), que instala la versión
de Lean fijada en `lean-toolchain` (4.36.0). El proyecto no depende de Mathlib.

```powershell
lake build
```

Si la compilación termina sin errores, todas las pruebas y todos los ejemplos
son correctos.

## Página web

`sitio/plantilla.html` es la página del proyecto: cómo funciona, el avance commit
por commit, los hallazgos, cada norma con sus módulos, teoremas y referencias, y
las interpretaciones. `scripts/generar_sitio.py` la llena con los ledgers, la
verificación de citas, las tablas de `data/remisiones/` y `data/fallas/`,
`docs/interpretaciones.md` y el historial de git, y escribe `sitio/index.html`
(no se guarda en git). El flujo `.github/workflows/pages.yml` la genera y la
publica en GitHub Pages en cada push a `main`.

En la pestaña de la Constitución o del Código del Trabajo se puede elegir
un artículo por la lista o el mapa. La ficha distingue los derogados y
enlaza cada módulo por separado. Si el informe agrupa artículos con punto
o innumerados, solo se muestra el total de citas de esa norma.

- `sitio/normas.json`: una entrada por norma (carpeta de Lean, ledger, prefijo
  de interpretaciones, tablas de referencias). Para sumar una ley a la página
  basta agregar su entrada.
- `sitio/hallazgos.json`: los casos de la sección de hallazgos; el enunciado de
  cada teorema se lee del código.
- `sitio/extractos.json`: las declaraciones de Lean que la sección "Cómo
  funciona" muestra completas.

```powershell
python scripts/generar_sitio.py
```

## Estructura

```text
LeyesEcuador/
├── Basico.lean                     dinero en centavos, porcentajes, repartos
├── Constitucion/
│   ├── Jerarquia.lean              Arts. 417 a 420, 422, 424 a 426, 438
│   ├── DerechosPoliticos.lean      Arts. 61 a 65
│   ├── Familia.lean                Arts. 67 y 68
│   ├── FuncionEjecutiva.lean       Arts. 142, 144, 146, 147, 149, 151 a 154, 157
│   ├── FuerzasArmadas.lean         Arts. 5, 159 a 162, 188
│   ├── ControlSocial.lean          Arts. 205 a 210, 212, 213
│   ├── ServicioPublico.lean        Arts. 53, 54, 225, 226, 228 a 233
│   ├── Propiedad.lean              Arts. 57, 322, 323, 376, 402
│   ├── Territorio.lean             Arts. 238, 240, 243 a 247, 249, 251 a 258, 269, 273, 389, 390
│   ├── EmpresasPublicas.lean       Arts. 313, 315, 316
│   ├── Educacion.lean              Arts. 28, 345, 348, 352 a 356
│   ├── Salud.lean                  Arts. 362, 364 a 366
│   ├── Cultura.lean                Arts. 378, 379
│   ├── SeguridadSocial.lean        Arts. 369 a 374
│   ├── Ambiente.lean               Arts. 318, 396 a 398, 401, 405, 407, 408, 411
│   ├── Garantias.lean              Arts. 11, 18, 41, 42, 51, 66, 76, 79, 80, 84, 86 a 94, 99
│   ├── AdultosMayores.lean         Arts. 36 a 38
│   ├── AtencionPrioritaria.lean    Arts. 35, 47, 330
│   ├── Competencias.lean           Arts. 261 a 264, 267
│   ├── Asamblea.lean               Arts. 118, 119, 121 a 124, 126 a 131, 145, 148, 150
│   ├── Participacion.lean          Arts. 101, 103, 104, 441, 442, 444
│   ├── Reformas.lean               Arts. 441 a 444: qué admite cada vía, plazos, referéndum 2024
│   ├── Escanos2025.lean            Art. 118 con el Censo 2022: 128 escaños por provincia, 130 con Quito aparte; Guayaquil aparte sumaría 1 o 2
│   ├── Elecciones.lean             Arts. 105 a 110, 112 a 115, 117, 143, 218 a 224
│   ├── Legislacion.lean            Arts. 132 a 139
│   ├── EstadoExcepcion.lean        Arts. 164 a 166
│   ├── Organismos.lean             Arts. 235 a 237, 271, 428, 429, 431 a 437, 440
│   ├── Nacionalidad.lean           Arts. 6 a 8
│   ├── FinanzasPublicas.lean       Arts. 120, 140, 280, 286 a 301, 303, 305, 307 a 309, 311, 312, 339
│   ├── FuncionJudicial.lean        Arts. 77, 168, 171, 172, 174, 176, 179 a 187, 189, 190, 192, 193, 195, 196, 200, 202, 203, 215, 216
│   └── Trabajo.lean                Arts. 33, 46.2, 326.2, 326.3, 327, 328, 332
├── COGEP/                          COGEP: 10 módulos
├── COIP/                           COIP: 41 módulos
├── COOTAD/                         COOTAD: 16 módulos
├── CodigoCivil/                    Código Civil: 52 módulos
├── CodigoDemocracia/               Código de la Democracia: 12 módulos
├── CodigoMonetario/                Código Monetario: 22 módulos
├── CodigoTributario/               Código Tributario: 17 módulos
├── Coplafip/                       COPLAFIP: 14 módulos
├── DefensaConsumidor/              Defensa del Consumidor: 8 módulos
├── Discapacidades/                 Personas con Discapacidad: 6 módulos
├── LOGJCC/                         LOGJCC: 10 módulos
├── LOSEP/                          LOSEP: 10 módulos
├── LeyCompanias/                   Ley de Compañías: 25 módulos
├── LeySeguridadSocial/             Ley de Seguridad Social: 11 módulos
├── RegimenTributario/              LRTI: 11 módulos
├── Acuerdos/
│   └── SalarioBasico.lean          salario básico 2024-2026
└── CodigoTrabajo/
    ├── Principios.lean             Arts. 4, 7
    ├── Contratos.lean              Art. 15
    ├── ClasesContrato.lean         Arts. 12, 14, 16.1, 17, 19, 20, 21, 40 y el innumerado del teletrabajo
    ├── ContratoGrupo.lean          Arts. 31, 32, 34
    ├── TrabajoJuvenil.lean         Arts. 34.1 a 34.4
    ├── Capacidad.lean              Arts. 23, 35 a 39, 41
    ├── ObligacionesEmpleador.lean  Arts. 42 (numerales 4, 5, 6, 9, 19, 24, 25, 27, 30, 31, 33), 42.2 a 42.4, 43
    ├── Prohibiciones.lean          Arts. 44, 46.1
    ├── Jornada.lean                Arts. 47, 55
    ├── Descansos.lean              Arts. 50 a 54, 62, 65 a 68, 93
    ├── JornadaEspecial.lean        Arts. 47.1, 47.2, 48, 49, 56 a 60
    ├── Menores.lean                Arts. 134, 136
    ├── Vacaciones.lean             Art. 69
    ├── VacacionesPago.lean         Arts. 71 a 76
    ├── Salarios.lean               Arts. 79, 82 a 85, 89 a 92, 94, 95
    ├── PoliticaSalarial.lean       Arts. 81, 118, 122, 123, 127, 128, 130 a 133.1
    ├── Remuneraciones.lean         Arts. 97, 111, 113
    ├── Utilidades.lean             Arts. 98 a 109 (sin 103)
    ├── Decimos.lean                Arts. 111 a 115
    ├── Terminacion.lean            Arts. 185, 188
    ├── ProteccionMenores.lean      Arts. 134, 135, 137 a 139, 141, 142, 144, 147, 149, 150, 156 e innumerados
    ├── Maternidad.lean             Arts. 152, 152.1, 152.2, 153 a 155 e innumerado tras 152.4
    ├── Aprendices.lean             Arts. 157, 159, 164, 165, 168
    ├── DespidoIneficaz.lean        Arts. 187, 195.1 a 195.3
    ├── CausasTerminacion.lean      Arts. 169 a 177, 179, 182, 191
    ├── Indemnizaciones.lean        Arts. 184, 185, 188, 190, 192 a 195
    ├── FondoReserva.lean           Arts. 196 a 200
    └── Remisiones.lean             estructura de 2005 y chequeos (generado)
scripts/
├── descargar_registro_oficial.py   baja las ediciones de data/ediciones.csv
├── extraer_texto.py                PDF a texto, columna por columna
├── comparar_citas.py               busca las citas de los .lean y su artículo
├── remisiones_constitucion.py      remisiones y leyes que nombra la Constitución
├── cobertura_constitucion.py       cuenta el ledger de cobertura de la Constitución
├── cobertura_codigo_trabajo.py     cuenta el ledger de cobertura del Código del Trabajo
├── cobertura_norma.py              cuenta el ledger de las demás leyes (python scripts/cobertura_norma.py <norma>)
├── verificar_remisiones.py         chequeos 1 y 2; escribe Remisiones.lean
├── mutar_citas.py                  prueba de mutación del comparador de citas
├── plazos_constitucion.py          plazos y umbrales, y si tienen consecuencia
├── explicar_texto_vigente.py       de qué fuente sale cada palabra del texto vigente
└── reconstruir_constitucion.py     aplica las reformas al texto de 2008 y compara
data/
├── ediciones.csv                   ediciones del R.O. a bajar (base y reformas)
├── registro-oficial.csv            lo que se bajó, con su URL
├── derogaciones.csv                normas derogadas y su R.O. (a mano)
├── reformas-constitucion.csv       cada instrucción de reforma, con sus anclas
├── reformas/                       reformas posteriores al consolidado, transcritas del R.O.
├── texto/                          texto extraído de cada edición
├── remisiones/, fallas/            resultados de los chequeos
└── raw/                            PDF (fuera de git)
docs/
├── fuentes.md                      fuentes de cada texto y sus fechas
├── chequeos.md                     resultados de los chequeos
└── interpretaciones.md             decisiones de interpretación (I-01, ...)
```

Para rehacer los datos (Python con `pypdf` y `pymupdf`, y `pdftotext`):

```sh
python scripts/descargar_registro_oficial.py
python scripts/extraer_texto.py
python scripts/comparar_citas.py
python scripts/verificar_remisiones.py
python scripts/explicar_texto_vigente.py
python scripts/reconstruir_constitucion.py
```

## Cobertura

| Norma | Formalizado | Citado sin regla |
|-------|-------------|------------------|
| Constitución | 6 (inciso 3), 7, 8, 46.2, 62, 77.1 (flagrancia), 77.9, 103, 104 (incisos 3 y 5), 105, 106 (plazos y mayorías), 114 (inciso 1), 118 (numerales 1 y 2), 119, 120.1 (fecha de posesión), 121 a 124 (directiva, sesiones, bancadas), 126 (reglamento), 128 (fuero), 129 (mayorías), 130 (mayoría y plazo), 131 (juicio político), 133 (leyes orgánicas), 134 a 136 (iniciativa y requisitos), 137 (plazo de objeción), 138, 139 (dictamen), 140, 142, 143 (incisos 2 y 3), 144, 145, 146, 148 (plazo), 149, 150, 151 a 153 (ministros), 157 (consejos de igualdad), 107 (gastos electorales), 109, 110, 112, 113, 117 (partidos, candidaturas y reforma electoral), 180, 181, 184, 185 (Consejo de la Judicatura y Corte Nacional), 186, 187, 189 (jueces), 188 (militares y policías), 205 (Transparencia), 207, 208, 209, 210 (Consejo de Participación), 174, 192, 203 (justicia), 216 (Defensoría del Pueblo), 236, 237 (Procuraduría), 36 (adultos mayores), 63, 64 (derechos políticos), 68 (adopción), 86, 89 (garantías jurisdiccionales), 225, 230 a 232 (sector público y servicio público), 296 (informes semestrales), 316 (empresas mixtas), 356 (gratuidad), 243, 244, 245, 247, 249, 251 a 256, 269 (territorio), 160 y 162 (Fuerzas Armadas), 165 (derechos suspendibles), 218, 220, 222, 224 (CNE y TCE), 164 (causales), 166 (notificación y plazos), 179 (integración y período), 182 (integración y períodos), 183, 196 (requisitos y período), 200 (requisitos y período), 271, 286, 290 (numerales 1 y 3), 295, 298, 301, 326.2, 326.3, 328 (inembargabilidad, utilidades), 419 (tratados), 424, 425, 432 (inciso 1), 433, 434 (comisión), 436 (numerales 8 y 10), 438 (dictámenes), 441, 442 (iniciativa y referéndum), 444, 42, 51, 76, 91 (garantías), 92 (solicitud previa en el hábeas data), 127 (asambleístas), 147, 154 (atribuciones del Ejecutivo), 202 (justicia), 206, 212, 213 (control social), 219, 221 (CNE y TCE), 233 (servicio público), 235, 428, 431, 435, 437 (organismos y Corte Constitucional), 238, 257, 258, 273 (territorio), 261 a 264, 267 (competencias), 287, 288, 291 a 293, 299, 300, 303, 305, 307 a 309, 311, 312 (finanzas públicas y sistema financiero), 313, 315 (sectores estratégicos y empresas públicas), 369 a 374 (seguridad social), 418 (jerarquía), 318, 396 a 398, 401, 405, 407, 408, 411 (agua y ambiente), 66, 79, 80, 84, 88, 90, 93, 94 (derechos y garantías), 35, 47, 330 (atención prioritaria y discapacidad), 37, 38 (adultos mayores), 28, 345, 348, 352 a 355 (educación), 362, 365, 366 (salud), 61, 65 (derechos políticos), 101 (silla vacía), 108, 115 (organizaciones políticas y campaña), 132 (materias de ley), 171, 172, 176, 190, 193, 195, 215 (justicia), 226, 228 (servicio público), 240, 246, 389, 390 (territorio y gestión de riesgos), 280, 289, 294, 297, 339 (planificación e inversión), 327 (trabajo), 378, 379 (cultura), 417, 420, 422, 426 (tratados y aplicación directa), 429, 440 (Corte Constitucional), 11, 49, 57, 67, 100, 125, 266, 274, 279, 323, 376 (artículos que remiten a la ley o a un criterio de juicio), 5, 159, 161 (bases militares, órdenes y servicio cívico-militar), 18, 41, 87, 99 (información, asilo, medidas cautelares y acción ciudadana), 53, 54, 229 (servicios y servidores públicos), 168 (numerales 3 a 5), 223 (publicidad electoral), 322, 402 (conocimientos colectivos), 364 (adicciones) | 33 |
| Código del Trabajo | 347 artículos de los Títulos I a VII (contrato, jornada, remuneraciones, menores, terminación, fondo de reserva, jubilación patronal, contrato colectivo, trabajos especiales, riesgos del trabajo, sindicatos, conflictos colectivos, huelga, autoridades, sanciones y prescripción); la lista completa está en `data/cobertura-codigo-trabajo.csv` | 269 |

El estado de cada artículo de la Constitución (1 a 444) está en
`data/cobertura-constitucion.csv`: formalizado, sin_regla o pendiente. Para
contarlo: `python scripts/cobertura_constitucion.py`.

El Código del Trabajo tiene su ledger en `data/cobertura-codigo-trabajo.csv`
(677 filas): 347 formalizados, 269 sin regla, 61 derogados y 0 pendientes. Para
contarlo y comprobar que cada artículo formalizado cita su texto:
`python scripts/cobertura_codigo_trabajo.py`.

### Otras leyes

Desde el 12 de diciembre de 2026 el proyecto suma otras leyes. Cada una tiene su
carpeta en `LeyesEcuador/`, su ledger `data/cobertura-<norma>.csv` y su entrada en
`sitio/normas.json`. `pendiente` quiere decir que el artículo no se ha leído o que tiene
una regla que aún no se formaliza. Para contar una ley: `python scripts/cobertura_norma.py <norma>`.

| Norma | Artículos | Formalizado | Sin regla | Derogado | Pendiente | Citas |
|-------|----------:|------------:|----------:|---------:|----------:|------:|
| Código Civil | 2.425 | 818 | 1.566 | 41 | 0 | 1.299 |
| COGEP | 443 | 140 | 303 | 0 | 0 | 251 |
| COIP | 821 | 603 | 208 | 10 | 0 | 1.253 |
| Código Monetario | 578 | 292 | 256 | 30 | 0 | 640 |
| COPLAFIP | 234 | 133 | 96 | 5 | 0 | 308 |
| COOTAD | 649 | 196 | 360 | 93 | 0 | 380 |
| Código Tributario | 412 | 147 | 151 | 114 | 0 | 224 |
| Código de la Democracia | 424 | 176 | 223 | 25 | 0 | 342 |
| Defensa del Consumidor | 104 | 48 | 43 | 13 | 0 | 105 |
| LOGJCC | 202 | 95 | 107 | 0 | 0 | 194 |
| Personas con Discapacidad | 144 | 44 | 100 | 0 | 0 | 101 |
| LOSEP | 173 | 89 | 83 | 1 | 0 | 220 |
| Ley de Compañías | 723 | 376 | 324 | 23 | 0 | 672 |
| LRTI | 229 | 95 | 107 | 27 | 0 | 268 |
| Ley de Seguridad Social | 352 | 132 | 187 | 33 | 0 | 244 |

Suman 7.913 artículos: 3.384 formalizados, 4.114 sin regla, 415 derogados y 0
pendientes, con 6.501 citas. Del Código Monetario y Financiero solo se cubre el Libro I.

## Cómo agregar un artículo

1. Copia el texto vigente del artículo desde un texto consolidado y anota la
   fuente en `docs/fuentes.md`.
2. Ponlo en el docstring de la definición, entre comillas o como cita.
3. Escribe la regla con números naturales; el dinero va en centavos.
4. Si el texto deja algo abierto, registra la decisión en
   `docs/interpretaciones.md` y cita su número.
5. Prueba al menos una propiedad. Si el artículo desarrolla un derecho
   constitucional, prueba que lo respeta (`*_conforme_*`).
6. Agrega un `example` con un caso concreto que se pueda comprobar con
   `decide`.

## Límites

- Esto no es asesoría legal ni financiera. Las reglas y las interpretaciones son del
  proyecto y no reemplazan el criterio de un abogado ni de un juez.
- Las citas se compararon con el Registro Oficial y con el texto vigente de
  Lexis (ver `docs/chequeos.md`). Ecuador no publica un texto consolidado
  oficial, así que el texto vigente viene de una copia privada.
- Lo que cambiaron las reformas de octubre y diciembre de 2026 al Código Tributario y al COOTAD
  todavía no está en un consolidado. Esas citas se comparan con una transcripción del Registro
  Oficial hecha para el proyecto (`data/reformas/`).
- Solo se formalizan reglas que se pueden calcular. Los principios generales
  (Art. 1, Art. 33) quedan citados.

## Licencia

El código está bajo la licencia MIT (ver `LICENSE`). Los textos de las
normas citadas son del Registro Oficial del Ecuador.
