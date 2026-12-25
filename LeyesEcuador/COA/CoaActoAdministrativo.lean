import LeyesEcuador.CodigoTributario.PlazosTributarios

/-!
# El acto administrativo y su nulidad (Código Orgánico Administrativo, Arts. 98 a 109, 120 y 128)

Autor: Daniel Sánchez

Qué distingue a un acto administrativo de los demás, qué necesita para ser válido y eficaz, cuándo
es nulo y desde qué fecha deja de valer.

La división principal es la del Art. 105: el acto nulo no se puede convalidar y cualquier otra
infracción se puede subsanar.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

open CodigoTributario (Fecha)

/-! ## Arts. 98, 120, 128 y 131: tres declaraciones unilaterales -/

/-- Efectos de una declaración unilateral de la administración. -/
structure Declaracion where
  /-- Sus efectos son directos. -/
  directa : Bool
  /-- Alcanza a personas en general y no a una determinada. -/
  general : Bool
  /-- Se agota con su cumplimiento. -/
  seAgota : Bool
  deriving Repr, DecidableEq

/-- Clase de la declaración. -/
inductive ClaseDeDeclaracion where
  | actoAdministrativo
  | actoDeSimpleAdministracion
  | actoNormativo
  | otra
  deriving Repr, DecidableEq

/-- Art. 98: el acto administrativo "produce efectos jurídicos individuales o generales, siempre que
se agote con su cumplimiento y de forma directa". Art. 120: el acto de simple administración
"produce efectos jurídicos individuales y de forma indirecta". Art. 128: el acto normativo "produce
efectos jurídicos generales, que no se agota con su cumplimiento y de forma directa". -/
def clasificar (d : Declaracion) : ClaseDeDeclaracion :=
  match d.directa, d.general, d.seAgota with
  | true, _, true => .actoAdministrativo
  | true, true, false => .actoNormativo
  | false, false, _ => .actoDeSimpleAdministracion
  | _, _, _ => .otra

/-- Entre un acto administrativo general y uno normativo solo cambia si se agota: un llamado a
concurso y un reglamento alcanzan a cualquiera, pero el primero se cumple una vez. -/
theorem general_no_quiere_decir_normativo (seAgota : Bool) :
    clasificar ⟨true, true, seAgota⟩ = if seAgota then .actoAdministrativo else .actoNormativo := by
  cases seAgota <;> rfl

/-- Lo que hace un acto normativo de la administración. -/
structure ActoNormativo where
  restringeDerechos : Bool
  regulaReservaDeLey : Bool
  exigeRequisitosFueraDeLaLey : Bool
  invadeOtraCompetencia : Bool
  delegaLaCompetenciaNormativa : Bool
  conCompetencia : Bool
  deriving Repr, DecidableEq

/-- Art. 131: la administración no puede "Restringir los derechos y garantías constitucionales",
"Regular materias reservadas a la ley", "Solicitar requisitos adicionales para el ejercicio de
derechos y garantías distintos a los previstos en la ley", "Regular materias asignadas a la
competencia de otras administraciones", "Delegar la competencia normativa de carácter
administrativo" ni "Emitir actos normativos de carácter administrativo sin competencia legal o
constitucional". -/
def normaPermitida (n : ActoNormativo) : Bool :=
  !n.restringeDerechos && !n.regulaReservaDeLey && !n.exigeRequisitosFueraDeLaLey &&
    !n.invadeOtraCompetencia && !n.delegaLaCompetenciaNormativa && n.conCompetencia

/-- Un reglamento con competencia y sin otro defecto cae si pide un requisito que la ley no trae. -/
example : normaPermitida ⟨false, false, true, false, false, true⟩ = false ∧
    normaPermitida ⟨false, false, false, false, false, true⟩ = true := by decide

/-! ## Arts. 99 y 100: validez y motivación -/

/-- Lo que se examina en la motivación. -/
structure Motivacion where
  /-- Número 1: normas o principios y su alcance. -/
  senalaLaNorma : Bool
  /-- Número 2: hechos relevantes, sobre la evidencia del expediente. -/
  calificaLosHechos : Bool
  /-- Número 3: pertinencia de la norma para esos hechos. -/
  explicaLaPertinencia : Bool
  /-- Se remite a otro documento; si lo hace, si la referencia va en el texto y el documento consta
  en el expediente al que tuvo acceso la persona. -/
  remisionIncorporada : Option Bool
  /-- La decisión se deriva del procedimiento y de los fundamentos expuestos. -/
  decisionSeDesprende : Bool
  deriving Repr, DecidableEq

/-- Art. 100: la motivación exige "El señalamiento de la norma jurídica o principios jurídicos
aplicables y la determinación de su alcance", "La calificación de los hechos relevantes" y "La
explicación de la pertinencia del régimen jurídico invocado en relación con los hechos
determinados". Se puede remitir a otros documentos "siempre que la referencia se incorpore al texto
del acto administrativo y conste en el expediente al que haya tenido acceso la persona interesada".
Si la decisión "no se deriva del procedimiento o no se desprende lógicamente de los fundamentos
expuestos, se entenderá que no ha sido motivado". -/
def estaMotivado (m : Motivacion) : Bool :=
  m.senalaLaNorma && m.calificaLosHechos && m.explicaLaPertinencia &&
    m.remisionIncorporada.getD true && m.decisionSeDesprende

/-- Art. 99: "Son requisitos de validez: 1. Competencia 2. Objeto 3. Voluntad 4. Procedimiento 5.
Motivación". -/
structure RequisitosDelActo where
  competencia : Bool
  objeto : Bool
  voluntad : Bool
  procedimiento : Bool
  motivacion : Motivacion
  deriving Repr, DecidableEq

def cumpleRequisitosDeValidez (r : RequisitosDelActo) : Bool :=
  r.competencia && r.objeto && r.voluntad && r.procedimiento && estaMotivado r.motivacion

/-- Citar la norma y los hechos no basta: si la decisión no se desprende de ellos, falta un requisito
de validez. -/
theorem sin_logica_no_hay_validez (r : RequisitosDelActo)
    (h : r.motivacion.decisionSeDesprende = false) : cumpleRequisitosDeValidez r = false := by
  simp [cumpleRequisitosDeValidez, estaMotivado, h]

/-! ## Arts. 101 y 102: eficacia y retroactividad -/

/-- Art. 101: "El acto administrativo será eficaz una vez notificado al administrado." -/
def esEficaz (notificacion : Option Fecha) (hoy : Fecha) : Bool :=
  match notificacion with
  | some n => n.noDespues hoy
  | none => false

/-- Un acto sin notificar no se puede ejecutar nunca. -/
theorem sin_notificacion_no_hay_eficacia (hoy : Fecha) : esEficaz none hoy = false := rfl

/-- Art. 102: se puede dar efecto retroactivo a un acto "solo cuando produzca efectos favorables a la
persona y no se lesionen derechos o intereses legítimos de otra". "Los supuestos de hecho para la
eficacia retroactiva deben existir en la fecha a la que el acto se retrotraiga." -/
def puedeSerRetroactivo (favorable lesionaAOtraPersona supuestosYaExistian : Bool) : Bool :=
  favorable && !lesionaAOtraPersona && supuestosYaExistian

/-! ## Art. 105: causales de nulidad -/

/-- Vicios de un acto. Los ocho primeros campos siguen los números del Art. 105. -/
structure Vicios where
  contrarioAConstitucionYLey : Bool
  violaLosFines : Bool
  /-- Número 3: sin competencia por materia, territorio o tiempo. -/
  sinCompetencia : Bool
  /-- Número 4: dictado cuando ya venció el tiempo para ejercer la competencia. -/
  fueraDeTiempo : Bool
  actuacionImposible : Bool
  contradiceActoPresunto : Bool
  /-- Número 7: infracción penal declarada en sentencia ejecutoriada. -/
  origenEnInfraccionPenal : Bool
  origenEnActoDeSimpleAdministracion : Bool
  /-- Inciso final: constituye derechos contra el ordenamiento o sin los requisitos materiales. -/
  derechoSinRequisitos : Bool
  /-- Cualquier otra infracción al ordenamiento. -/
  otraInfraccion : Bool
  deriving Repr, DecidableEq

/-- Un acto sin vicios. -/
def sinVicios : Vicios :=
  ⟨false, false, false, false, false, false, false, false, false, false⟩

/-- Art. 105: es nulo el acto que "Sea contrario a la Constitución y a la ley"; "Viole los fines"
de la competencia; "Se dictó sin competencia por razón de la materia, territorio o tiempo"; "Se
dictó fuera del tiempo para ejercer la competencia, siempre que el acto sea gravoso para el
interesado"; "Determine actuaciones imposibles"; "Resulte contrario al acto administrativo presunto
cuando se haya producido el silencio administrativo positivo"; "Se origine en hechos que constituyan
infracción penal declarada en sentencia judicial ejecutoriada"; "Se origine de modo principal en un
acto de simple administración"; y el expreso o presunto que constituya "derechos en violación del
ordenamiento jurídico o en contravención de los requisitos materiales para su adquisición".

El vencimiento del tiempo se rige solo por el número 4, que es la regla especial (I-2007). -/
def esNulo (v : Vicios) (gravoso : Bool) : Bool :=
  v.contrarioAConstitucionYLey || v.violaLosFines || v.sinCompetencia ||
    (v.fueraDeTiempo && gravoso) || v.actuacionImposible || v.contradiceActoPresunto ||
    v.origenEnInfraccionPenal || v.origenEnActoDeSimpleAdministracion || v.derechoSinRequisitos

/-- Suerte de un acto según sus vicios. -/
inductive SuerteDelActo where
  | valido
  | subsanable
  | nulo
  deriving Repr, DecidableEq

/-- Art. 105: "El acto administrativo nulo no es convalidable. Cualquier otra infracción al
ordenamiento jurídico en que se incurra en un acto administrativo es subsanable." -/
def suerteDelActo (v : Vicios) (gravoso : Bool) : SuerteDelActo :=
  if esNulo v gravoso then .nulo
  else if v.otraInfraccion || v.fueraDeTiempo then .subsanable
  else .valido

/-- Decidir tarde anula lo que perjudica a la persona y no anula lo que la favorece. -/
theorem tarde_solo_anula_lo_gravoso :
    suerteDelActo { sinVicios with fueraDeTiempo := true } true = .nulo ∧
      suerteDelActo { sinVicios with fueraDeTiempo := true } false = .subsanable := by decide

/-- Un acto sin ninguno de los vicios es válido, sea gravoso o no. -/
theorem sin_vicios_es_valido (g : Bool) : suerteDelActo sinVicios g = .valido := by
  cases g <;> rfl

/-- Un acto nulo no pasa a subsanable por tener además otro vicio menor. -/
theorem nulo_aunque_haya_otro_vicio (v : Vicios) (g b : Bool) (h : esNulo v g = true) :
    suerteDelActo { v with otraInfraccion := b } g = .nulo := by
  have : esNulo { v with otraInfraccion := b } g = true := h
  simp [suerteDelActo, this]

/-! ## Arts. 104, 107 y 111: desde cuándo -/

/-- Art. 104: "Es válido el acto administrativo mientras no se declare su nulidad." -/
def seTienePorValido (nulidadDeclarada : Bool) : Bool := !nulidadDeclarada

/-- Art. 107: "La declaración de nulidad tiene efecto retroactivo a partir de la fecha de expedición
del acto declarado nulo, salvo que la nulidad sea declarada con respecto a los vicios subsanables."
"La declaración de nulidad con respecto a los derechos de terceros, adquiridos de buena fe, generará
efectos desde su expedición", es decir, desde que se expide la declaración (I-2008). Art. 111: la
nulidad con vicios subsanables "surte efectos únicamente desde la fecha de su declaración". -/
def efectosDeLaNulidadDesde (viciosSubsanables terceroDeBuenaFe : Bool)
    (expedicionDelActo declaracion : Fecha) : Fecha :=
  if viciosSubsanables || terceroDeBuenaFe then declaracion else expedicionDelActo

/-- La persona destinataria de un acto nulo lo pierde desde el origen; quien le compró de buena fe,
solo desde la declaración. -/
theorem tercero_de_buena_fe_protegido (expedicion declaracion : Fecha) :
    efectosDeLaNulidadDesde false false expedicion declaracion = expedicion ∧
      efectosDeLaNulidadDesde false true expedicion declaracion = declaracion := ⟨rfl, rfl⟩

/-! ## Art. 109: nulidad en parte -/

/-- Relación entre la parte nula y otra parte del acto. -/
structure OtraParte where
  esIndependiente : Bool
  esConsecuenciaDeLaNula : Bool
  /-- Sin la parte viciada no se habría dictado el resto. -/
  sinLaNulaNoSeDictaba : Bool
  deriving Repr, DecidableEq

/-- Art. 109: la nulidad en parte "no afecta a las otras partes que resulten independientes de
aquella nula, salvo que sea su consecuencia o la parte viciada sea de tal importancia, que sin ella
no se haya dictado el resto". -/
def seConserva (p : OtraParte) : Bool :=
  p.esIndependiente && !p.esConsecuenciaDeLaNula && !p.sinLaNulaNoSeDictaba

example : seConserva ⟨true, false, false⟩ = true ∧ seConserva ⟨true, false, true⟩ = false := by
  decide

/-- Art. 109: "Los actos nulos que contengan los elementos constitutivos de otro distinto, producen
los efectos de este, en cuyo caso la conversión se efectúa mediante acto administrativo con efectos
desde su notificación." -/
def efectosDeLaConversionDesde (tieneElementosDeOtroActo : Bool) (notificacion : Fecha) :
    Option Fecha :=
  if tieneElementosDeOtroActo then some notificacion else none

end LeyesEcuador.COA
