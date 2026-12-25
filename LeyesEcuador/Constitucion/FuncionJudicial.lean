import LeyesEcuador.Constitucion.Organismos

/-!
# Función Judicial (Constitución, Arts. 77, 168, 171, 172, 176, 179 a 187, 189, 190, 193, 195, 196, 200, 215 y 216)

Autor: Daniel Sánchez

Los plazos de la detención en flagrancia y de la prisión preventiva, la
integración de la Corte Nacional de Justicia y del Consejo de la Judicatura,
y los requisitos y períodos de jueces nacionales, Fiscal General y notarios.

El Art. 179 rige con el texto aprobado en el referéndum del 7-V-2011
(R.O.-S. 490, 13-VII-2011). En 2008 el Consejo tenía nueve vocales, que no
podían ser reelegidos; el texto de 2011 tiene cinco delegados y ya no
prohíbe la reelección. El mismo referéndum sustituyó el Art. 77.1 (el plazo
de veinticuatro horas no cambió) y agregó al Art. 77.9 la suspensión del
plazo cuando la persona procesada demora el juicio.
-/

namespace LeyesEcuador.Constitucion

/-! ## Art. 77: detención y prisión preventiva -/

/-- Art. 77, numeral 1: en los delitos flagrantes "no podrá mantenerse a la
persona detenida sin formula de juicio por más de veinticuatro horas". -/
def detencionFlagranteValida (horas : Nat) : Bool := horas ≤ 24

/-- Las dos clases de delito del Art. 77.9. El Código Orgánico Integral
Penal ya no usa esta división; su Art. 541, numeral 4 (texto de 2014), la
traduce: son de reclusión los delitos con pena privativa de libertad de más
de cinco años, y de prisión los demás. -/
inductive ClaseDelito where
  | prision
  | reclusion
  deriving Repr, DecidableEq

/-- La clase según la pena máxima en meses, con la regla del COIP. Se usa el
máximo de la pena del delito (I-24). -/
def claseSegunPena (penaMaximaMeses : Nat) : ClaseDelito :=
  if 60 < penaMaximaMeses then .reclusion else .prision

/-- Art. 77, numeral 9: "la prisión preventiva no podrá exceder de seis meses
en las causas por delitos sancionados con prisión, ni de un año en los casos
de delitos sancionados con reclusión". Seis meses se cuentan como 180 días y
un año como 365 (I-23). -/
def limitePrisionPreventiva : ClaseDelito → Nat
  | .prision => 180
  | .reclusion => 365

/-- Art. 77, numeral 9: "Si se exceden estos plazos, la orden de prisión
preventiva quedará sin efecto." El plazo "se suspenderá ipso jure" mientras
la persona procesada demora su juzgamiento: esos días no cuentan.
`diasPreso` cuenta desde que se hizo efectiva la orden. Una condena, aunque no esté
ejecutoriada, interrumpe el plazo (sentencia 22-20-CN/24, I-271); la prisión no
puede volverse indefinida, pero la Corte no fijó un número de días. -/
def prisionCaducada (c : ClaseDelito) (diasPreso diasDemoraProcesado : Nat)
    (condenaDictada : Bool) : Bool :=
  !condenaDictada && decide (limitePrisionPreventiva c < diasPreso - diasDemoraProcesado)

/-- Sin condena ni demoras del procesado, nadie pasa más de un año en prisión
preventiva: al día 366 la orden caducó, sea cual sea el delito. -/
theorem a_lo_sumo_un_anio (c : ClaseDelito) (dias : Nat) (h : 365 < dias) :
    prisionCaducada c dias 0 false = true := by
  simp only [prisionCaducada, Bool.not_false, Bool.true_and, decide_eq_true_eq]
  cases c <;> simp only [limitePrisionPreventiva] <;> omega

/-- Después de la condena este plazo ya no opera. -/
theorem condena_interrumpe (c : ClaseDelito) (dias demora : Nat) :
    prisionCaducada c dias demora true = false := rfl

/-- La demora del procesado alarga el plazo exactamente en los días que
duró, ni uno más. -/
theorem demora_alarga_lo_justo (c : ClaseDelito) (dias demora : Nat) (s : Bool) :
    prisionCaducada c (dias + demora) demora s = prisionCaducada c dias 0 s := by
  simp [prisionCaducada]

/-- Un delito con pena máxima de cinco años es de prisión: la orden caduca a
los seis meses. Con un mes más de pena, al año. -/
example : limitePrisionPreventiva (claseSegunPena 60) = 180 := by decide
example : limitePrisionPreventiva (claseSegunPena 61) = 365 := by decide

/-! ## Arts. 179 y 182: Consejo de la Judicatura y Corte Nacional de Justicia -/

/-- Art. 179: "El Consejo de la Judicatura se integrará por 5 delegados y sus
respectivos suplentes", elegidos de ternas enviadas por cinco autoridades. -/
inductive ProponenteConsejo where
  | presidenteCorteNacional
  | fiscalGeneral
  | defensorPublico
  | funcionEjecutiva
  | asambleaNacional
  deriving Repr, DecidableEq

def proponentesConsejo : List ProponenteConsejo :=
  [.presidenteCorteNacional, .fiscalGeneral, .defensorPublico, .funcionEjecutiva,
    .asambleaNacional]

def delegadosConsejo : Nat := 5

/-- Un delegado por cada autoridad que envía terna. -/
theorem un_delegado_por_proponente : proponentesConsejo.length = delegadosConsejo := rfl

/-- Art. 179: los miembros "durarán en el ejercicio de sus funciones 6
años". -/
def aniosConsejo : Nat := 6

/-- Art. 182: "La Corte Nacional de Justicia estará integrada por juezas y
jueces en el número de veinte y uno", designados "para un periodo de nueve
años; no podrán ser reelectos y se renovarán por tercios cada tres años". -/
def juecesCorteNacional : Nat := 21

def aniosCorteNacional : Nat := 9

/-- Siete jueces nacionales cambian en cada renovación. -/
theorem siete_por_renovacion : juecesCorteNacional / 3 = 7 := rfl

/-- La Corte Nacional y la Corte Constitucional (Art. 432) se renuevan con el
mismo esquema: períodos de nueve años y un tercio cada tres años. -/
theorem mismo_esquema_que_corte_constitucional :
    aniosCorteNacional = aniosPeriodoCorte ∧ juecesCorteNacional % 3 = miembrosCorte % 3 :=
  ⟨rfl, rfl⟩

/-- Art. 182: la presidencia de la Corte Nacional "durará en sus funciones
tres años", lo mismo que separa dos renovaciones. -/
def aniosPresidenciaCorteNacional : Nat := 3

theorem presidencia_entre_renovaciones :
    aniosPresidenciaCorteNacional = aniosEntreRenovaciones := rfl

/-! ## Arts. 183, 196 y 200: requisitos y períodos -/

/-- Lo que los Arts. 183, 196 y 200 necesitan saber de una abogada o un
abogado. Los años de ejercicio cuentan la abogacía, la judicatura y la
docencia universitaria en ciencias jurídicas; los de materia penal y los de
abogacía son parte de ellos. -/
structure Abogado where
  ecuatoriano : Bool
  enGoceDerechosPoliticos : Bool
  tituloTercerNivelDerecho : Bool
  aniosEjercicio : Nat
  aniosEjercicioPenal : Nat
  aniosAbogacia : Nat
  probidadNotoria : Bool
  conocimientosGestion : Bool := false
  deriving Repr

/-- Art. 183: ser ecuatoriano "y hallarse en goce de los derechos políticos",
título en Derecho y haber ejercido "con probidad notoria la profesión de
abogada o abogado, la judicatura o la docencia universitaria en ciencias
jurídicas, por un lapso mínimo de diez años". -/
def cumpleArt183 (a : Abogado) : Bool :=
  a.ecuatoriano && a.enGoceDerechosPoliticos && a.tituloTercerNivelDerecho
    && a.probidadNotoria && 10 ≤ a.aniosEjercicio

/-- Art. 196: lo mismo, más "conocimientos en gestión administrativa", con
los diez años "en materia penal". -/
def cumpleArt196 (a : Abogado) : Bool :=
  a.ecuatoriano && a.enGoceDerechosPoliticos && a.tituloTercerNivelDerecho
    && a.conocimientosGestion && a.probidadNotoria && 10 ≤ a.aniosEjercicioPenal

/-- Art. 200: "Para ser notaria o notario se requerirá tener título de tercer
nivel en Derecho legalmente reconocido en el país, y haber ejercido con
probidad notoria la profesión de abogada o abogado por un lapso no menor de
tres años." -/
def cumpleArt200 (a : Abogado) : Bool :=
  a.tituloTercerNivelDerecho && a.probidadNotoria && 3 ≤ a.aniosAbogacia

/-- Quien puede ser Fiscal General puede ser juez nacional: los diez años en
materia penal son diez años de ejercicio. -/
theorem fiscal_puede_ser_juez (a : Abogado) (hp : a.aniosEjercicioPenal ≤ a.aniosEjercicio)
    (h : cumpleArt196 a = true) : cumpleArt183 a = true := by
  simp only [cumpleArt196, cumpleArt183, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, h5⟩, h6⟩ := h
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, by omega⟩

/-- El Art. 200 no pide la nacionalidad ecuatoriana ni los derechos
políticos: una abogada extranjera con título reconocido y tres años de
ejercicio cumple los requisitos constitucionales para ser notaria. -/
example :
    cumpleArt200 ⟨false, false, true, 3, 0, 3, true, false⟩ = true ∧
      cumpleArt183 ⟨false, false, true, 3, 0, 3, true, false⟩ = false := by
  decide

/-- Art. 196: el Fiscal General "desempeñará sus funciones durante seis años
y no podrá ser reelegido". Art. 200: los notarios "permanecerán en sus
funciones seis años y podrán ser reelegidos por una sola vez". -/
def aniosFiscalGeneral : Nat := 6

def aniosMaximosNotario : Nat := 6 * 2

/-- Un notario puede estar más tiempo en el cargo que un juez de la Corte
Nacional (nueve años, sin reelección) o el Fiscal General. -/
theorem notario_mas_que_juez :
    aniosCorteNacional < aniosMaximosNotario ∧ aniosFiscalGeneral < aniosMaximosNotario := by
  decide

/-! ## Arts. 180, 181, 184 y 185: Consejo de la Judicatura y Corte Nacional -/

/-- Art. 180: las vocales y los vocales cumplen "ser ecuatoriana o ecuatoriano y
estar en goce de los derechos políticos", tener "título de tercer nivel en Derecho"
y haber ejercido "con probidad e idoneidad notorias" por "un lapso mínimo de diez
años". Son los mismos requisitos del Art. 183 (judicatura nacional); las ramas
afines se leen como título en Derecho (I-37). La idoneidad notoria se recibe junto con la probidad
notoria, en el mismo campo (I-58). -/
def cumpleArt180 (a : Abogado) : Bool := cumpleArt183 a

/-- Los requisitos de vocal del Consejo son los mismos que los del juez nacional. -/
theorem vocal_como_juez_nacional (a : Abogado) (h : cumpleArt180 a = true) :
    a.ecuatoriano = true ∧ a.tituloTercerNivelDerecho = true ∧ 10 ≤ a.aniosEjercicio := by
  simp only [cumpleArt180, cumpleArt183, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.2, h.2⟩

/-- Art. 181: "Las decisiones del Consejo de la Judicatura se tomarán por mayoría
simple." Hay mayoría simple si los votos a favor superan a los contrarios; un
empate no basta. -/
def mayoriaSimple (afirmativos contrarios : Nat) : Bool := contrarios < afirmativos

example : mayoriaSimple 3 2 = true := by decide
example : mayoriaSimple 2 2 = false := by decide

/-- Art. 184, numeral 2: el precedente se funda "en los fallos de triple
reiteración". Art. 185: las salas remiten al pleno cuando "reiteren por tres
ocasiones la misma opinión sobre un mismo punto". Se cuentan las sentencias:
con la tercera que repite la opinión se remite al pleno (I-38). -/
def remitePleno (sentenciasIguales : Nat) : Bool := 3 ≤ sentenciasIguales

example : remitePleno 2 = false := by decide
example : remitePleno 3 = true := by decide

/-- Art. 185: "Si en dicho plazo no se pronuncia, o sí ratifica el criterio, esta
opinión constituirá jurisprudencia obligatoria." El plazo es de hasta sesenta
días. -/
def jurisprudenciaObligatoria (pronunciadoEnSesentaDias ratifica : Bool) : Bool :=
  !pronunciadoEnSesentaDias || ratifica

/-- Si el pleno decide dentro del plazo y no ratifica, la opinión de la sala no
se vuelve obligatoria. -/
theorem pleno_que_se_aparta_evita_jurisprudencia :
    jurisprudenciaObligatoria true false = false := rfl

/-- Art. 185: el cambio de criterio exige razones motivadas y "su fallo deberá ser
aprobado de forma unánime por la sala". -/
def puedeCambiarJurisprudencia (razonesMotivadas unanimeDeSala : Bool) : Bool :=
  razonesMotivadas && unanimeDeSala

/-- Sin unanimidad de la sala no hay cambio de un criterio obligatorio. -/
theorem cambio_exige_unanimidad (razones : Bool) :
    puedeCambiarJurisprudencia razones false = false := by
  simp [puedeCambiarJurisprudencia]

/-! ## Arts. 186, 187 y 189: cortes provinciales, permanencia y jueces de paz -/

/-- Art. 186: "En cada cantón existirá al menos una jueza o juez especializado en
familia, niñez y adolescencia y una jueza o juez especializado en adolescentes
infractores". "En las localidades donde exista un centro de rehabilitación social
existirá, al menos, un juzgado de garantías penitenciarias." Son mínimos, no
topes. -/
def juzgadosEspecializadosMinimos (cantones localidadesConCentroDeRehabilitacion : Nat) : Nat :=
  2 * cantones + localidadesConCentroDeRehabilitacion

theorem mas_cantones_mas_juzgados (a b : Nat) (h : a ≤ b) (c : Nat) :
    juzgadosEspecializadosMinimos a c ≤ juzgadosEspecializadosMinimos b c := by
  unfold juzgadosEspecializadosMinimos
  omega

example : juzgadosEspecializadosMinimos 10 3 = 23 := by decide

/-- Art. 187: los servidores judiciales "tienen derecho a permanecer en el
desempeño de sus cargos mientras no exista una causa legal para separarlos", y
"Aquellos que no alcancen los mínimos requeridos, serán removidos." -/
def permaneceEnCargo (causaLegalDeSeparacion cumpleMinimos : Bool) : Bool :=
  !causaLegalDeSeparacion && cumpleMinimos

/-- Quien no alcanza los mínimos de evaluación deja el cargo, aunque no haya otra
causa legal. -/
theorem sin_minimos_no_permanece (causa : Bool) :
    permaneceEnCargo causa false = false := by
  simp [permaneceEnCargo]

/-- Art. 189: las juezas y jueces de paz "En ningún caso podrá disponer la
privación de la libertad ni prevalecerá sobre la justicia indígena". -/
def puedeDisponerPrivacionLibertad (esJuezDePaz : Bool) : Bool := !esJuezDePaz

/-- Art. 189: "Para ser jueza o juez de paz no se requerirá ser profesional en
Derecho." Basta el domicilio en la comunidad y la elección por ella. -/
def puedeSerJuezDePaz (domicilioEnLaComunidad eleccionComunitaria : Bool) : Bool :=
  domicilioEnLaComunidad && eleccionComunitaria

theorem juez_de_paz_no_priva_libertad : puedeDisponerPrivacionLibertad true = false := rfl

example : puedeSerJuezDePaz true true = true := by decide
example : puedeSerJuezDePaz false true = false := by decide

/-! ## Arts. 174, 192 y 203: servidores judiciales, Defensoría Pública y rehabilitación -/

/-- Art. 174: los servidores judiciales "no podrán ejercer la abogacía ni desempeñar otro
empleo público o privado, excepto la docencia universitaria fuera de horario de trabajo". -/
def puedeTenerOtroEmpleo (esDocenciaUniversitaria fueraDeHorario : Bool) : Bool :=
  esDocenciaUniversitaria && fueraDeHorario

example : puedeTenerOtroEmpleo false true = false := by decide
example : puedeTenerOtroEmpleo true false = false := by decide
example : puedeTenerOtroEmpleo true true = true := by decide

/-- Art. 174: "Las juezas y jueces no podrán ejercer funciones de dirección en los partidos y
movimientos políticos, ni participar como candidatos en procesos de elección popular". -/
def puedeSerCandidatoJuez (esJuez : Bool) : Bool := !esJuez

theorem juez_no_es_candidato : puedeSerCandidatoJuez true = false := rfl

/-- Art. 192: la Defensora o el Defensor Público General reúnen título de tercer nivel en
Derecho, "conocimientos en gestión administrativa" y diez años de ejercicio. Son los
requisitos del Art. 196 sin el ejercicio penal. -/
def cumpleArt192 (a : Abogado) : Bool :=
  a.ecuatoriano && a.enGoceDerechosPoliticos && a.tituloTercerNivelDerecho
    && a.conocimientosGestion && a.probidadNotoria && 10 ≤ a.aniosEjercicio

/-- Art. 192: "desempeñará sus funciones durante seis años y no podrá ser reelegido". -/
def aniosDefensorPublico : Nat := 6

def puedeReelegirseDefensorPublico (periodosCumplidos : Nat) : Bool := periodosCumplidos < 1

theorem defensor_publico_no_reelegible (n : Nat) (h : 1 ≤ n) :
    puedeReelegirseDefensorPublico n = false := by
  simp [puedeReelegirseDefensorPublico]
  omega

/-- Art. 203, numeral 1: "Únicamente las personas sancionadas con penas de privación de
libertad, mediante sentencia condenatoria ejecutoriada, permanecerán internas en los
centros de rehabilitación social". Los cuarteles no son lugares autorizados. Se modelan
los centros de detención provisional como los de quienes no tienen condena firme (I-44). -/
inductive LugarPrivacion where
  | centroRehabilitacion
  | centroDetencionProvisional
  | cuartelOTro
  deriving Repr, DecidableEq

def puedeEstarPrivadoEn (lugar : LugarPrivacion) (condenaEjecutoriada : Bool) : Bool :=
  match lugar with
  | .centroRehabilitacion => condenaEjecutoriada
  | .centroDetencionProvisional => !condenaEjecutoriada
  | .cuartelOTro => false

/-- Un condenado con sentencia firme no puede estar en un centro de detención provisional. -/
theorem condenado_no_en_detencion_provisional :
    puedeEstarPrivadoEn .centroDetencionProvisional true = false := rfl

/-- Ningún cuartel es lugar para privar de libertad a la población civil. -/
theorem cuartel_nunca_autorizado (c : Bool) : puedeEstarPrivadoEn .cuartelOTro c = false := rfl

/-- Art. 186 y 203: el Art. 203, numeral 3, da a los jueces de garantías penitenciarias la
protección de las personas internas. Se modela solo la regla de lugar. -/
example : puedeEstarPrivadoEn .centroRehabilitacion true = true := by decide

/-! ## Art. 202: organismo de rehabilitación social -/

/-- Art. 202: "La Presidenta o Presidente de la República designará a la ministra o ministro de
Estado que presidirá el organismo." -/
def presidePorMinistro (esMinistro designadoPorLaPresidencia : Bool) : Bool :=
  esMinistro && designadoPorLaPresidencia

theorem sin_ministro_no_preside (designado : Bool) : presidePorMinistro false designado = false := rfl

/-- Un ministro que la Presidencia no designó tampoco preside. -/
theorem sin_designacion_no_preside (ministro : Bool) : presidePorMinistro ministro false = false := by
  cases ministro <;> rfl

/-! ## Art. 216: Defensoría del Pueblo -/

/-- Art. 216: para ser Defensora o Defensor del Pueblo "será necesario cumplir con los
mismos requisitos exigidos para las juezas y jueces de la Corte Nacional de Justicia y
acreditar amplia trayectoria en la defensa de los derechos humanos". La trayectoria se
recibe como dato (I-40). -/
def cumpleArt216 (a : Abogado) (trayectoriaDerechosHumanos : Bool) : Bool :=
  cumpleArt183 a && trayectoriaDerechosHumanos

/-- Sin trayectoria en derechos humanos no hay candidatura, aunque cumpla los
requisitos de juez nacional. -/
theorem sin_trayectoria_no_basta (a : Abogado) : cumpleArt216 a false = false := by
  simp [cumpleArt216]

/-- La Defensoría exige lo mismo que la Corte Nacional, más la trayectoria. -/
theorem defensor_cumple_requisitos_de_juez (a : Abogado) (h : cumpleArt216 a true = true) :
    cumpleArt183 a = true := by
  simpa [cumpleArt216] using h

/-! ## Art. 171: justicia indígena -/

/-- Art. 171: las autoridades indígenas aplicarán "normas y procedimientos propios para la
solución de sus conflictos internos, y que no sean contrarios a la Constitución y a los derechos
humanos reconocidos en instrumentos internacionales". Una decisión que los contraría no vale. Los
casos que atentan contra la vida los juzga solo la justicia penal ordinaria, aunque ocurran dentro
de la comunidad (regla obligatoria de la sentencia 113-14-SEP-CC, I-270). -/
def decisionIndigenaValida (dentroDeSuAmbitoTerritorial contrariaALaConstitucionODerechosHumanos
    atentaContraLaVida : Bool) : Bool :=
  dentroDeSuAmbitoTerritorial && !contrariaALaConstitucionODerechosHumanos && !atentaContraLaVida

/-- Art. 171: "El Estado garantizará que las decisiones de la jurisdicción indígena sean
respetadas por las instituciones y autoridades públicas. Dichas decisiones estarán sujetas al
control de constitucionalidad." -/
def sujetaAControlDeConstitucionalidad : Bool := true

theorem decision_contraria_invalida (d v : Bool) : decisionIndigenaValida d true v = false := by
  cases d <;> rfl

/-- Un caso contra la vida nunca es de la jurisdicción indígena. -/
theorem caso_contra_la_vida_es_de_la_justicia_penal (d c : Bool) :
    decisionIndigenaValida d c true = false := by
  simp [decisionIndigenaValida]

/-! ## Arts. 172 y 176: responsabilidad e ingreso de los jueces -/

/-- Art. 172: "Las juezas y jueces serán responsables por el perjuicio que se cause a las partes
por retardo, negligencia, denegación de justicia o quebrantamiento de la ley." Basta una de las
cuatro causas. -/
def juezRespondePorPerjuicio (retardo negligencia denegacion quebrantamiento perjuicioCausado : Bool) : Bool :=
  (retardo || negligencia || denegacion || quebrantamiento) && perjuicioCausado

theorem retardo_basta (n d q : Bool) : juezRespondePorPerjuicio true n d q true = true := by
  simp [juezRespondePorPerjuicio]

theorem sin_perjuicio_no_responde (r n d q : Bool) : juezRespondePorPerjuicio r n d q false = false := by
  simp [juezRespondePorPerjuicio]

/-- Art. 176: "Con excepción de las juezas y jueces de la Corte Nacional de Justicia, las
servidoras y servidores judiciales deberán aprobar un curso de formación general y especial, y
pasar pruebas teóricas, prácticas y psicológicas para su ingreso al servicio judicial." -/
def debeAprobarCursoYPruebas (juezDeLaCorteNacional : Bool) : Bool := !juezDeLaCorteNacional

theorem corte_nacional_sin_curso : debeAprobarCursoYPruebas true = false := rfl

/-- Art. 176: los procedimientos de designación "deberán contemplar un concurso de oposición y
méritos, impugnación y control social". Los tres a la vez. -/
def designacionJudicialValida (concurso impugnacion controlSocial : Bool) : Bool :=
  concurso && impugnacion && controlSocial

/-! ## Art. 190: arbitraje y mediación -/

/-- Clase de arbitraje. -/
inductive ClaseDeArbitraje where
  | enDerecho
  | enEquidad
  deriving Repr, DecidableEq

/-- Art. 190: los procedimientos alternativos se aplicarán "en materias en las que por su
naturaleza se pueda transigir". Y: "En la contratación pública procederá el arbitraje en
derecho, previo pronunciamiento favorable de la Procuraduría General del Estado". -/
def arbitrajeProcede (materiaTransigible contratacionPublica : Bool) (clase : ClaseDeArbitraje)
    (pronunciamientoFavorableDeLaProcuraduria : Bool) : Bool :=
  materiaTransigible &&
    (!contratacionPublica || (clase == .enDerecho && pronunciamientoFavorableDeLaProcuraduria))

/-- En la contratación pública no cabe el arbitraje en equidad. -/
theorem contratacion_publica_sin_equidad (p : Bool) :
    arbitrajeProcede true true .enEquidad p = false := by
  cases p <;> rfl

/-- Lo que no se puede transigir no va a arbitraje. -/
theorem materia_no_transigible (c : Bool) (k : ClaseDeArbitraje) (p : Bool) :
    arbitrajeProcede false c k p = false := rfl

/-! ## Arts. 193 y 195: defensa gratuita y Fiscalía -/

/-- Art. 193: las facultades de Derecho mantendrán servicios de defensa gratuita, y "Para que
otras organizaciones puedan brindar dicho servicio deberán acreditarse y ser evaluadas por parte
de la Defensoría Pública." -/
def puedeBrindarDefensaGratuita (facultadDeDerecho acreditadaYEvaluada : Bool) : Bool :=
  facultadDeDerecho || acreditadaYEvaluada

theorem otra_organizacion_sin_acreditar : puedeBrindarDefensaGratuita false false = false := rfl

/-- Art. 195: "De hallar mérito acusará a los presuntos infractores ante el juez competente". -/
def fiscaliaAcusa (hallaMerito juezCompetente : Bool) : Bool := hallaMerito && juezCompetente

theorem sin_merito_no_acusa : fiscaliaAcusa false true = false := rfl

theorem sin_juez_competente_no_acusa : fiscaliaAcusa true false = false := rfl

/-! ## Art. 215: Defensoría del Pueblo -/

/-- Art. 215: la Defensoría tiene como funciones "la protección y tutela de los derechos de los
habitantes del Ecuador y la defensa de los derechos de las ecuatorianas y ecuatorianos que estén
fuera del país". -/
def competenciaDeLaDefensoria (habitaElEcuador ecuatoriano : Bool) : Bool :=
  habitaElEcuador || ecuatoriano

/-- Una persona extranjera que vive en el Ecuador está protegida; una que vive fuera, no. -/
theorem extranjero_residente_protegido : competenciaDeLaDefensoria true false = true := rfl
theorem extranjero_fuera_no_protegido : competenciaDeLaDefensoria false false = false := rfl

/-- Las acciones que la Defensoría puede patrocinar según el Art. 215, numeral 1. -/
inductive AccionPatrocinable where
  | proteccion
  | habeasCorpus
  | accesoALaInformacion
  | habeasData
  | incumplimiento
  | accionCiudadana
  | reclamoPorServicios
  | otra
  deriving Repr, DecidableEq

/-- Art. 215, numeral 1: "El patrocinio, de oficio o a petición de parte, de las acciones de
protección, hábeas corpus, acceso a la información pública, hábeas data, incumplimiento, acción
ciudadana y los reclamos por mala calidad o indebida prestación de los servicios públicos o
privados." -/
def puedePatrocinar : AccionPatrocinable → Bool
  | .otra => false
  | _ => true

/-- La acción extraordinaria de protección (Art. 94) no está en la lista. -/
theorem extraordinaria_no_listada : puedePatrocinar .otra = false := rfl

/-! ## Art. 168: principios de la administración de justicia -/

/-- Art. 168, numeral 3: "ninguna autoridad de las demás funciones del Estado podrá desempeñar
funciones de administración de justicia ordinaria, sin perjuicio de las potestades
jurisdiccionales reconocidas por la Constitución." -/
def puedeAdministrarJusticia (esDeLaFuncionJudicial potestadReconocidaEnLaConstitucion : Bool) :
    Bool :=
  esDeLaFuncionJudicial || potestadReconocidaEnLaConstitucion

theorem otra_funcion_sin_potestad_no_juzga : puedeAdministrarJusticia false false = false := rfl

/-- Art. 168, numeral 4: "El acceso a la administración de justicia será gratuito. La ley
establecerá el régimen de costas procesales." Lo gratuito es el acceso; las costas son aparte. -/
def pagoPorAccederALaJusticia (_cuantia : Nat) : Nat := 0

theorem acceso_gratuito_sin_importar_la_cuantia (a b : Nat) :
    pagoPorAccederALaJusticia a = pagoPorAccederALaJusticia b := rfl

/-- Art. 168, numeral 5: "En todas sus etapas, los juicios y sus decisiones serán públicos, salvo
los casos expresamente señalados en la ley." La etapa no es una condición. -/
def juicioEsPublico (excepcionExpresaEnLaLey : Bool) : Bool := !excepcionExpresaEnLaLey

/-- Un juez no puede cerrar una audiencia por su sola decisión: hace falta la ley. -/
theorem sin_ley_el_juicio_es_publico : juicioEsPublico false = true := rfl

example : juicioEsPublico true = false := by decide

end LeyesEcuador.Constitucion
