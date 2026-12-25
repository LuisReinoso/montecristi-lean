import LeyesEcuador.Constitucion.Territorio

/-!
# Creación y fusión de regiones, provincias, cantones, parroquias, distritos metropolitanos y circunscripciones indígenas (COOTAD, Arts. 15, 16, 19, 23, 27, 74 a 76, 78 a 81, 95 y 96)

Autor: Daniel Sánchez

Los requisitos de población y superficie para formar regiones, provincias y
distritos metropolitanos, las votaciones que inician cada proceso y los plazos
de la Asamblea, la Corte Constitucional y el Consejo Nacional Electoral. Donde
el Código repite una regla de la Constitución (Arts. 244, 245, 247 y 257) se
prueba igual a ella.

Los requisitos de creación de cantones (Art. 22) y de parroquias rurales (Art.
26), que sustituyó la ley del R.O.-3S. 425 (9-XII-2026), están en
`CootadReformaTerritorio.lean`.
-/

namespace LeyesEcuador.COOTAD

open LeyesEcuador.Constitucion

/-! ## Arts. 15 y 16: regiones -/

/-- Art. 15: "Dos o más provincias con continuidad territorial, superficie
regional mayor a veinte mil kilómetros cuadrados y un número de habitantes que
en su conjunto sea superior al cinco por ciento (5%) de la población nacional
formarán regiones de acuerdo con la Constitución y la ley." Además, "que el
territorio de la región a conformarse no supere el veinte por ciento del total
del territorio nacional." Las condiciones de equilibrio, afinidad y
complementariedad van como un solo dato. -/
def cumpleRequisitosDeRegion (provincias superficieKm2 habitantes poblacionNacional
    superficieNacionalKm2 : Nat) (continuidad equilibrioAfinidadYComplementariedad : Bool) :
    Bool :=
  puedeFormarRegion provincias superficieKm2 habitantes poblacionNacional continuidad
    && 5 * superficieKm2 ≤ superficieNacionalKm2 && equilibrioAfinidadYComplementariedad

/-- Toda región que cumple el Art. 15 cumple el Art. 244 de la Constitución. -/
theorem region_del_codigo_cumple_la_constitucion (p s h n t : Nat) (c e : Bool)
    (hr : cumpleRequisitosDeRegion p s h n t c e = true) :
    puedeFormarRegion p s h n c = true := by
  simp only [cumpleRequisitosDeRegion, Bool.and_eq_true] at hr
  exact hr.1.1

/-- El tope del veinte por ciento del territorio es un requisito que la
Constitución no pone: una región de 60 000 km² en un país de 256 000 km² cumple
el Art. 244 pero no el Art. 15. -/
example : puedeFormarRegion 3 60000 1000000 17000000 true = true ∧
    cumpleRequisitosDeRegion 3 60000 1000000 17000000 256000 true true = false := by decide

/-- Art. 16, literal a): la iniciativa "se iniciará con las resoluciones
adoptadas por los consejos provinciales respectivos, con el voto favorable de
las dos terceras partes de los integrantes de cada consejo." Votos a favor e
integrantes de cada consejo. -/
def iniciativaDeRegionAprobada (consejos : List (Nat × Nat)) : Bool :=
  consejos.all (fun (votos, integrantes) => alMenos 2 3 votos integrantes)

/-- Art. 16, literal b): "La Asamblea Nacional aprobará el proyecto de ley en un
plazo máximo de ciento veinte días contados desde su recepción, en caso de no
pronunciarse dentro de este plazo, se considerará aprobado. Para negar o
archivar el proyecto de ley, la Asamblea requerirá de los votos de las dos
terceras partes de sus integrantes". Es la regla del Art. 245 de la
Constitución. -/
def asambleaNiegaProyectoDeRegion (votos integrantes : Nat) : Bool := alMenos 2 3 votos integrantes

theorem negar_region_es_la_regla_constitucional (v i : Nat) :
    asambleaNiegaProyectoDeRegion v i = puedeNegarProyectoRegion v i := rfl

/-- Art. 16, literal b): el plazo de la Asamblea es el del Art. 245 de la
Constitución. -/
theorem plazo_de_la_asamblea_es_el_constitucional : plazoAsambleaRegion = 120 := rfl

/-- Art. 16, literal d): la Corte Constitucional "verificará su conformidad con
la Constitución en un plazo máximo de cuarenta y cinco días contados a partir de
la fecha de presentación; vencido el plazo, en caso de no emitirse el dictamen,
se entenderá que éste es favorable." "Con las modificaciones, la Corte
Constitucional emitirá su dictamen en un plazo máximo de diez días". Plazo de
la Corte según sea la primera revisión o la de un estatuto corregido. -/
def plazoDeLaCorte (estatutoCorregido : Bool) : Nat := if estatutoCorregido then 10 else 45

/-- Dictamen favorable por silencio: pasaron más días que el plazo sin
dictamen, también en la segunda revisión (I-742). -/
def dictamenFavorablePorSilencio (dias : Nat) (estatutoCorregido huboDictamen : Bool) : Bool :=
  !huboDictamen && decide (plazoDeLaCorte estatutoCorregido < dias)

/-- Art. 16, literal e): los prefectos solicitarán al Consejo Nacional
Electoral, "dentro de los quince días siguientes, la convocatoria a consulta
popular en dichas provincias". "El Consejo Nacional Electoral realizará la
convocatoria a consulta popular dentro de los cuarenta y cinco días siguientes
a la fecha de presentación de la solicitud." -/
def consultaDeRegionATiempo (diasHastaLaSolicitud diasHastaLaConvocatoria : Nat) : Bool :=
  diasHastaLaSolicitud ≤ 15 && diasHastaLaConvocatoria ≤ 45

/-- Art. 16, literal f): "Si la consulta fuera aprobada por la mayoría absoluta
de los votos válidamente emitidos en cada provincia, la ley y el estatuto
entrarán en vigencia". Votos a favor y votos válidos de cada provincia. -/
def consultaDeRegionAprobada (provincias : List (Nat × Nat)) : Bool :=
  provincias.all (fun (si, validos) => consultaAprobadaEnProvincia si validos)

/-- Si una sola provincia no aprueba, la región no se forma; según el literal
g), la consulta puede repetirse en esa provincia. -/
example : consultaDeRegionAprobada [(60, 100), (50, 100)] = false := by decide
example : consultaDeRegionAprobada [(60, 100), (51, 100)] = true := by decide

/-! ## Art. 19: provincias -/

/-- Art. 19: "a) Una población residente en el territorio de la futura
provincia de al menos el tres por ciento de la población total nacional; b) Una
extensión territorial de al menos diez mil kilómetros cuadrados". "d) Los
cantones que promuevan el proceso de provincialización deberán tener al menos
diez años de creación". La delimitación, los informes favorables y la consulta
popular (literales c, e y f) van como un solo dato. -/
def cumpleRequisitosDeProvincia (poblacion poblacionNacional superficieKm2 : Nat)
    (aniosDeCadaCanton : List Nat) (delimitacionInformesYConsulta : Bool) : Bool :=
  3 * poblacionNacional ≤ 100 * poblacion && 10000 ≤ superficieKm2
    && aniosDeCadaCanton.all (10 ≤ ·) && delimitacionInformesYConsulta

/-- Una provincia con 3 % de la población y 10 000 km² cumple el mínimo; un
cantón de nueve años lo impide. -/
example : cumpleRequisitosDeProvincia 510000 17000000 10000 [12, 30] true = true := by decide
example : cumpleRequisitosDeProvincia 510000 17000000 10000 [12, 9] true = false := by decide

/-- Las cifras de una provincia no alcanzan para una región aunque se junten
dos: con el mínimo de cada una, la superficie llega a 20 000 km², que no es
"mayor a veinte mil". -/
example : puedeFormarRegion 2 20000 1020000 17000000 true = false := by decide

/-! ## Arts. 23 y 27: fusión de cantones y parroquias rurales -/

/-- Art. 23: "Dos o más cantones contiguos podrán fusionarse por iniciativa
propia para constituirse en un nuevo cantón, para lo que se requerirá contar
con el voto favorable de la mayoría absoluta de los miembros de los respectivos
concejos municipales." Art. 27: "Dos o más parroquias rurales contiguas de un
cantón podrán fusionarse por iniciativa propia, para constituirse en una nueva
parroquia rural, para lo que se requerirá contar con el voto favorable de la
mayoría absoluta de los miembros de las respectivas juntas parroquiales." Votos
a favor y miembros de cada órgano. -/
def fusionAprobada (organos : List (Nat × Nat)) : Bool :=
  2 ≤ organos.length && organos.all (fun (votos, miembros) => mayoriaAbsoluta votos miembros)

/-- Art. 23: la ley de fusión "ordenará que se convoque a elecciones de
autoridades dentro de los subsiguientes cuarenta y cinco días." Art. 27: "dentro
de los próximos cuarenta y cinco días." -/
def eleccionesTrasFusionATiempo (dias : Nat) : Bool := dias ≤ 45

/-- Un solo cantón no se fusiona consigo mismo, igual que en las mancomunidades
del Art. 243 de la Constitución. -/
theorem fusion_exige_dos (o : List (Nat × Nat)) (h : fusionAprobada o = true) :
    puedeMancomunarse o.length = true := by
  simp only [fusionAprobada, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [puedeMancomunarse, decide_eq_true_eq]
  exact h.1

example : fusionAprobada [(5, 9), (4, 7)] = true := by decide
example : fusionAprobada [(5, 9), (3, 7)] = false := by decide

/-! ## Arts. 74 a 81: distritos metropolitanos autónomos -/

/-- Art. 74: "El cantón o conjunto de cantones contiguos en los que existan
conurbaciones, con un número de habitantes mayor al siete por ciento de la
población nacional podrán constituir un distrito metropolitano autónomo". -/
def puedeConstituirDistrito (habitantes poblacionNacional : Nat) (conurbacion : Bool) : Bool :=
  conurbacion && 7 * poblacionNacional < 100 * habitantes

/-- El Art. 74 es el Art. 247 de la Constitución. -/
theorem distrito_es_la_regla_constitucional (h n : Nat) (c : Bool) :
    puedeConstituirDistrito h n c = puedeFormarDistritoMetropolitano h n c := by
  simp [puedeConstituirDistrito, puedeFormarDistritoMetropolitano]

/-- Art. 75: la iniciativa "se iniciará con la resolución o resoluciones
adoptadas por el o los concejos municipales respectivos, con el voto favorable
de la mayoría absoluta de sus integrantes." -/
def iniciativaDeDistritoAprobada (concejos : List (Nat × Nat)) : Bool :=
  concejos.all (fun (votos, integrantes) => mayoriaAbsoluta votos integrantes)

/-- Para iniciar un distrito basta la mayoría absoluta; para una región hacen
falta dos tercios (Art. 16): todo concejo que llega a dos tercios llega a la
mayoría absoluta, pero no al revés. -/
theorem dos_tercios_dan_mayoria_absoluta (v i : Nat) (hi : 0 < i) (h : alMenos 2 3 v i = true) :
    mayoriaAbsoluta v i = true := by
  simp only [alMenos, mayoriaAbsoluta, decide_eq_true_eq] at *
  omega

example : iniciativaDeDistritoAprobada [(8, 15)] = true ∧
    iniciativaDeRegionAprobada [(8, 15)] = false := by decide

/-- Art. 76: el Presidente "lo remitirá en un plazo máximo de diez días a la
Asamblea Nacional". "La Asamblea Nacional aprobará el proyecto de Ley en un
plazo máximo de ciento veinte días, contados desde su recepción; y en caso de
no pronunciarse dentro de este plazo, se considerará aprobado. Para negar o
archivar el proyecto de ley la Asamblea requerirá de los votos de las dos
terceras partes de sus integrantes." -/
def remisionDelProyectoDeDistritoATiempo (dias : Nat) : Bool := dias ≤ 10

/-- El silencio y la mayoría para negar son los mismos que para las regiones. -/
def proyectoDeDistritoAprobadoPorSilencio (dias : Nat) (huboDecision : Bool) : Bool :=
  aprobadoPorSilencio dias huboDecision

/-- Art. 78: la Corte Constitucional "verificará su conformidad con la
Constitución en un plazo máximo de cuarenta y cinco días contados a partir de
la fecha de presentación. Vencido el plazo, en caso de no emitirse el dictamen
correspondiente, se entenderá que es favorable." "Con las modificaciones, la
Corte Constitucional emitirá su dictamen en un plazo máximo de diez días". Son
los plazos del Art. 16, literal d), con el mismo silencio (I-742). -/
def dictamenDeDistritoPorSilencio (dias : Nat) (estatutoCorregido huboDictamen : Bool) : Bool :=
  dictamenFavorablePorSilencio dias estatutoCorregido huboDictamen

example : dictamenDeDistritoPorSilencio 46 false false = true ∧
    dictamenDeDistritoPorSilencio 45 false false = false ∧
    dictamenDeDistritoPorSilencio 11 true false = true := by decide

/-- Art. 79: los alcaldes "solicitarán al Consejo Nacional Electoral, dentro de
los quince días siguientes, la convocatoria a consulta popular". "El Consejo
Nacional Electoral realizará la convocatoria a consulta popular dentro de los
cuarenta y cinco días siguientes a la fecha de presentación de la solicitud." -/
def consultaDeDistritoATiempo (diasHastaLaSolicitud diasHastaLaConvocatoria : Nat) : Bool :=
  consultaDeRegionATiempo diasHastaLaSolicitud diasHastaLaConvocatoria

/-- Art. 80: "Si la consulta fuera aprobada por la mayoría absoluta de los
votos válidamente emitidos en el cantón o de ser el caso, en cada cantón, la ley
y el estatuto entrarán en vigencia". -/
def consultaDeDistritoAprobada (cantones : List (Nat × Nat)) : Bool :=
  consultaDeRegionAprobada cantones

/-- Art. 80: "Sólo en caso de conformarse el distrito metropolitano con más de
un cantón, el Consejo Nacional Electoral convocará a elecciones de alcalde o
alcaldesa y concejales o concejalas metropolitanos del nuevo distrito en un
plazo máximo de cuarenta y cinco días una vez aprobada la consulta." -/
def haceFaltaEleccionDelDistrito (cantones : Nat) : Bool := 1 < cantones

/-- Art. 81: la consulta no aprobada "podrá volver a convocarse después de un
año contado desde que se llevó a efecto la consulta anterior, únicamente en el
cantón donde no haya sido aprobada". Meses desde la consulta anterior (I-731). -/
def puedeRepetirConsultaDeDistrito (mesesDesdeLaAnterior : Nat) : Bool := 12 ≤ mesesDesdeLaAnterior

/-! ## Arts. 95 y 96: circunscripciones territoriales indígenas, afroecuatorianas y montubias -/

/-- Art. 95: las comunas, comunidades, pueblos y nacionalidades, "con el
respaldo del 10% de los habitantes de la respectiva circunscripción o de la
mayoría absoluta de las autoridades de los gobiernos comunitarios, solicitarán
al Consejo Nacional Electoral la convocatoria a consulta." -/
def solicitudComunitariaValida (respaldos habitantes votosAutoridades autoridades : Nat) : Bool :=
  10 * habitantes ≤ 100 * respaldos || mayoriaAbsoluta votosAutoridades autoridades

/-- Art. 95: "En caso de que sea el gobierno autónomo descentralizado a través
de su órgano legislativo el que tenga la iniciativa, deberá contar con el voto
favorable de las tres cuartas partes de sus integrantes." -/
def iniciativaDelGADValida (votos integrantes : Nat) : Bool := alMenos 3 4 votos integrantes

/-- Art. 95: "El Consejo Nacional Electoral deberá realizar la convocatoria para
la consulta dentro de los cuarenta y cinco días siguientes a la fecha de la
petición." -/
def convocatoriaIndigenaATiempo (dias : Nat) : Bool := dias ≤ 45

/-- La consulta se aprueba con las dos terceras partes de los votos válidos del
Art. 257 de la Constitución. Art. 95: "En caso de que el resultado de la
consulta sea negativo en relación a la propuesta, la iniciativa podrá ser
retomada después de un lapso mínimo de dos años." Meses desde la consulta
(I-731). -/
def puedeRetomarIniciativaIndigena (mesesDesdeLaConsulta : Nat) : Bool := 24 ≤ mesesDesdeLaConsulta

/-- Quien llega a tres cuartos llega también a los dos tercios. -/
theorem tres_cuartos_dan_dos_tercios (v i : Nat) (h : iniciativaDelGADValida v i = true) :
    alMenos 2 3 v i = true := by
  simp only [iniciativaDelGADValida, alMenos, decide_eq_true_eq] at *
  omega

example : iniciativaDelGADValida 9 12 = true ∧ iniciativaDelGADValida 8 12 = false := by decide

/-- Art. 96: los órganos de gobierno "adoptarán la decisión con el voto
favorable de la mayoría absoluta de sus integrantes." -/
def fusionIndigenaAprobada (organos : List (Nat × Nat)) : Bool := fusionAprobada organos

/-- Art. 96: el Presidente remite el proyecto "sin modificaciones y en un plazo
máximo de treinta días". "Si el proyecto no es tratado en el plazo máximo de
ciento ochenta días, entrará en vigencia por el ministerio de Ley." Para
parroquias, el concejo "tendrá ciento ochenta días para tratarlo, caso
contrario entrará en vigencia por el ministerio de la ley." -/
def fusionIndigenaRigePorLey (diasSinTratar : Nat) (fueTratado : Bool) : Bool :=
  !fueTratado && decide (180 < diasSinTratar)

def remisionDeFusionIndigenaATiempo (dias : Nat) : Bool := dias ≤ 30

/-- Para la fusión indígena el silencio de la Asamblea tarda más que para una
región o un distrito: 180 días contra 120. -/
example : aprobadoPorSilencio 150 false = true ∧ fusionIndigenaRigePorLey 150 false = false := by
  decide

end LeyesEcuador.COOTAD
