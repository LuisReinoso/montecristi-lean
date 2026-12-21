import LeyesEcuador.CodigoCivil.Matrimonio
import LeyesEcuador.CodigoCivil.Guardas

/-!
# Celebración, nulidad y término del matrimonio y de la unión de hecho; incapacidades de los guardadores (Código Civil, Arts. 94 a 139, 226 y 525 a 538)

Autor: Daniel Sánchez

> Son solemnidades esenciales para la validez del matrimonio

Este módulo reúne las reglas del Art. 102 y de los artículos vecinos que no tienen
plazos. Los plazos de la nulidad y del divorcio están en `Matrimonio.lean`.

Lean prueba que cumplir las solemnidades del Art. 102 incluye los dos testigos del Art.
100, que el único supuesto en que cabe el divorcio con el cónyuge protegido por el Art.
126 es el que dejó abierto la Corte Constitucional, y que dentro de un matrimonio nulo
la buena fe de uno basta para los hijos (Art. 94).
-/

namespace LeyesEcuador.CodigoCivil.Uniones

open LeyesEcuador.CodigoCivil

/-! ## Art. 94: matrimonio nulo con efectos civiles -/

/-- Art. 94: el matrimonio nulo celebrado con las solemnidades "surte los mismos efectos
civiles que el válido, respecto del cónyuge que, de buena fe y con justa causa de error,
lo contrajo, y respecto de los hijos concebidos dentro de dicho matrimonio." -/
def efectosParaElConyuge (conSolemnidades buenaFeConJustaCausa : Bool) : Bool :=
  conSolemnidades && buenaFeConJustaCausa

/-- Art. 94: "Pero dejará de surtir efectos civiles desde que falte la buena fe por parte
de ambos cónyuges." -/
def sigueSurtiendoEfectos (conSolemnidades buenaFeA buenaFeB : Bool) : Bool :=
  conSolemnidades && (buenaFeA || buenaFeB)

theorem basta_un_conyuge (s a b : Bool) :
    sigueSurtiendoEfectos s a b = (efectosParaElConyuge s a || efectosParaElConyuge s b) := by
  cases s <;> cases a <;> cases b <;> rfl

/-! ## Art. 98: quién demanda la nulidad -/

/-- Art. 98: por defectos de forma o por los impedimentos del Art. 95 demanda "Cualquiera
de los cónyuges". Por los vicios del consentimiento del Art. 96 "solamente podrá demandar
el cónyuge perjudicado." -/
def conyugePuedeDemandar (c : CausaDeNulidad) (esElPerjudicado : Bool) : Bool :=
  match c with
  | .vicio => esElPerjudicado
  | _ => true

/-! ## Arts. 100, 102 y 104: celebración -/

/-- Lo que consta en el acta. -/
structure Celebracion where
  /-- Numeral 1: "La comparecencia de las partes, por sí o por medio de apoderado
  especial, ante la autoridad competente". -/
  comparecen : Bool
  sinImpedimentosDirimentes : Bool
  consienten : Bool
  /-- Numeral 3: quién administrará la sociedad conyugal. -/
  designanAdministrador : Bool
  testigosHabiles : Nat
  actaSuscrita : Bool
  deriving DecidableEq, Repr

/-- Art. 100: "Siempre se requiere la presencia de dos testigos." -/
def testigosDelMatrimonio : Nat := 2

/-- Art. 102: solemnidades esenciales; el numeral 3 pide el consentimiento "y la
determinación obligatoria de quien administrará la sociedad conyugal" y el numeral 4,
"La presencia de dos testigos hábiles". -/
def celebracionValida (c : Celebracion) : Bool :=
  c.comparecen && c.sinImpedimentosDirimentes && c.consienten && c.designanAdministrador &&
    decide (testigosDelMatrimonio ≤ c.testigosHabiles) && c.actaSuscrita

theorem con_dos_testigos {c : Celebracion} (h : celebracionValida c = true) :
    2 ≤ c.testigosHabiles := by
  simp only [celebracionValida, testigosDelMatrimonio, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.2

example : celebracionValida ⟨true, true, true, true, 1, true⟩ = false ∧
    celebracionValida ⟨true, true, true, false, 2, true⟩ = false := by decide

/-- Contrayentes ante un agente diplomático o consular. -/
inductive Pareja where
  | dosEcuatorianos
  | ecuatorianoYExtranjero
  /-- Dice si ambos están domiciliados en la República. -/
  | dosExtranjeros (domiciliadosEnElEcuador : Bool)
  deriving DecidableEq, Repr

/-- Art. 104: los agentes del Ecuador casan "entre ecuatorianos, ecuatorianos y
extranjeros, y entre extranjeros domiciliados en la República." -/
def agenteEcuatorianoPuedeCasar : Pareja → Bool
  | .dosEcuatorianos | .ecuatorianoYExtranjero => true
  | .dosExtranjeros d => d

/-! ## Arts. 105, 126, 127 y 129: término del matrimonio -/

/-- Art. 105: el matrimonio termina "Por la muerte de uno de los cónyuges", por la
sentencia de nulidad, "Por sentencia ejecutoriada que concede la posesión definitiva de
los bienes del desaparecido" y por divorcio. -/
inductive CausaDeTermino where
  | muerte
  | sentenciaDeNulidad (ejecutoriada : Bool)
  | posesionDefinitiva (ejecutoriada : Bool)
  | divorcio (sentenciaInscrita : Bool)
  /-- Posesión provisional, separación de hecho, abandono: nada de eso termina el
  matrimonio. -/
  | otra
  deriving DecidableEq, Repr

/-- Arts. 105 y 128: "La sentencia de divorcio no surtirá efecto mientras no se
inscribiere en la oficina de registro civil correspondiente." -/
def terminaElMatrimonio : CausaDeTermino → Bool
  | .muerte => true
  | .sentenciaDeNulidad e | .posesionDefinitiva e | .divorcio e => e
  | .otra => false

/-- Art. 126: el vínculo del cónyuge que se volvió persona con discapacidad intelectual o
persona sorda que no puede darse a entender "no podrá disolverse por divorcio." La
Resolución 37 de la Corte Constitucional (R.O. 111, 26-XI-2025) declaró inconstitucional
aplicarlo cuando es ese cónyuge quien pide el divorcio por abandono injustificado de más
de seis meses (I-1526). -/
def cabeElDivorcio (hayConyugeProtegido loPideElProtegido porAbandono : Bool) : Bool :=
  !hayConyugeProtegido || (loPideElProtegido && porAbandono)

theorem unico_caso_con_protegido (p a : Bool) :
    cabeElDivorcio true p a = true ↔ p = true ∧ a = true := by simp [cabeElDivorcio]

/-- Art. 127: "Toda acción de divorcio se extingue por la muerte de uno de los cónyuges,
aún en el caso de que la demanda se hallare ya propuesta". -/
def accionDeDivorcioViva (murioUnConyuge : Bool) : Bool := !murioUnConyuge

/-- Art. 129: el matrimonio contraído en el Ecuador solo lo anulan o disuelven jueces
ecuatorianos "cuando uno de los cónyuges fuere ecuatoriano y existieren hijos menores de
edad o bajo su dependencia que residan en el Ecuador." -/
def exigeJuezEcuatoriano (contraidoEnElEcuador unoEsEcuatoriano hijosDependientesEnElEcuador : Bool) :
    Bool :=
  contraidoEnElEcuador && unoEsEcuatoriano && hijosDependientesEnElEcuador

/-! ## Arts. 131 a 134: segundas nupcias -/

/-- Art. 133: no se permite el matrimonio del progenitor con hijos bajo patria potestad
"sin que se le presente certificado auténtico del nombramiento de curador especial para
los objetos antedichos, o sin que preceda información sumaria" de que no tiene tales
hijos. Art. 132: el curador se nombra "aunque los hijos no tengan bienes propios de
ninguna clase en poder del padre o de la madre." -/
def segundasNupciasPermitidas (certificadoDeCurador informacionSumariaSinHijos : Bool) : Bool :=
  certificadoDeCurador || informacionSumariaSinHijos

/-- Art. 134: el progenitor por cuya negligencia no se hizo a tiempo el inventario "perderá
el derecho de suceder como legitimario, o como heredero abintestato, al hijo cuyos bienes
ha administrado." -/
def sucedeAlHijo (inventarioOportuno negligente administroBienes : Bool) : Bool :=
  inventarioOportuno || !negligente || !administroBienes

/-! ## Art. 139: sociedad de bienes -/

/-- Régimen de bienes de los cónyuges. -/
inductive Regimen where
  | sociedadConyugal
  | separacionDeBienes
  deriving DecidableEq, Repr

/-- Art. 139: por el matrimonio celebrado según la ley ecuatoriana "se contrae sociedad de
bienes entre los cónyuges." Los casados en nación extranjera que se domicilian en el
Ecuador "se mirarán como separados de bienes siempre que, en conformidad a las leyes bajo
cuyo imperio se casaron, no haya habido entre ellos sociedad de bienes." -/
def regimenSinCapitulaciones (casadosEnElExtranjero huboSociedadSegunEsaLey : Bool) : Regimen :=
  if casadosEnElExtranjero && !huboSociedadSegunEsaLey then .separacionDeBienes
  else .sociedadConyugal

/-! ## Art. 226: término de la unión de hecho -/

/-- Art. 226: causas por las que termina la unión de hecho. -/
inductive TerminoDeLaUnion where
  /-- Art. 226: "Por mutuo consentimiento expresado por instrumento público o ante una jueza o un
  juez de la familia, mujer, niñez y adolescencia." -/
  | mutuoConsentimiento (instrumentoPublicoOJuez : Bool)
  /-- Art. 226: por voluntad de uno "expresado por escrito ante la jueza o el juez competente". -/
  | voluntadDeUno (escritaAnteJuez : Bool)
  /-- Dice si el matrimonio es con una tercera persona. -/
  | matrimonio (conTercero : Bool)
  | muerte
  deriving DecidableEq, Repr

/-- Art. 226: termina "Por el matrimonio de uno de los convivientes con una tercera
persona". Art. 227: si se casan entre ellos, "la sociedad de bienes continúa como sociedad
conyugal." -/
def terminaLaUnion : TerminoDeLaUnion → Bool
  | .mutuoConsentimiento f => f
  | .voluntadDeUno f => f
  | .matrimonio t => t
  | .muerte => true

/-- La unión de hecho termina por voluntad de uno solo; el matrimonio no tiene una causa
equivalente en el Art. 105. -/
example : terminaLaUnion (.voluntadDeUno true) = true ∧ terminaElMatrimonio .otra = false := by
  decide

/-! ## Arts. 525 a 538: incapacidades de los guardadores -/

/-- Lo que vincula al candidato con el pupilo. -/
structure Candidato where
  /-- Art. 525. -/
  conyugeSeparadoJudicialmente : Bool := false
  /-- Art. 526. -/
  disputaElEstadoCivil : Bool := false
  /-- Art. 527: acreedor, deudor o litigante contra el pupilo. -/
  acreedorDeudorOLitigante : Bool := false
  /-- Art. 527: cónyuge, ascendiente o descendiente. -/
  conyugeAscendienteODescendiente : Bool := false
  /-- Art. 528: testamentario, y el testador conocía el crédito, deuda o litis. -/
  testadorConociaElConflicto : Bool := false
  /-- Art. 528: poca importancia, en concepto del juez. -/
  conflictoDePocaImportancia : Bool := false
  deriving DecidableEq, Repr

/-- Qué puede hacer el candidato. -/
inductive Aptitud where
  | incapaz
  /-- Con otros guardadores que le agregue el juez, o excluido por él. -/
  | noPuedeSerUnico
  | puedeSerUnico
  deriving DecidableEq, Repr

/-- Art. 525: "El cónyuge separado judicialmente no puede ser curador del otro." Art. 526:
"No podrá ser tutor o curador de una persona el que le dispute su estado civil." Art. 527:
"No pueden ser solos tutores o curadores de una persona los acreedores o deudores de la
misma"; al "cónyuge y a los ascendientes y descendientes del pupilo no se aplicará la
disposición de este artículo." Art. 528: tampoco se aplica al testamentario "si se prueba
que el testador tenía conocimiento del crédito, deuda o litis", ni a los conflictos "que
fueren de poca importancia, en concepto del juez." -/
def aptitud (c : Candidato) : Aptitud :=
  if c.conyugeSeparadoJudicialmente || c.disputaElEstadoCivil then .incapaz
  else if c.acreedorDeudorOLitigante && !c.conyugeAscendienteODescendiente &&
      !c.testadorConociaElConflicto && !c.conflictoDePocaImportancia then .noPuedeSerUnico
  else .puedeSerUnico

/-- El parentesco salva el conflicto patrimonial, no la disputa del estado civil. -/
example : aptitud { acreedorDeudorOLitigante := true } = .noPuedeSerUnico ∧
    aptitud { acreedorDeudorOLitigante := true, conyugeAscendienteODescendiente := true } =
      .puedeSerUnico ∧
    aptitud { disputaElEstadoCivil := true, conyugeAscendienteODescendiente := true } =
      .incapaz := by decide

/-- Art. 531: los guardadores que ocultaron una causa de incapacidad "perderán los
emolumentos correspondientes al tiempo en que, conociendo la incapacidad, ejercieron el
cargo." Emolumento por mes. -/
def emolumentosQueConserva (porMes mesesDeEjercicio mesesConociendoLaIncapacidad : Nat) : Nat :=
  porMes * (mesesDeEjercicio - mesesConociendoLaIncapacidad)

example : emolumentosQueConserva 10000 12 5 = 70000 := by decide

/-- Art. 534: quien ejerce "dos o más guardas de personas que no son hijos suyos, tendrá
derecho para pedir que se le exonere de una de ellas, a fin de encargarse de la guarda de
un hijo suyo, pero no podrá excusarse de ésta." -/
def puedePedirExoneracion (guardasDeNoHijos : Nat) (paraGuardarAUnHijo : Bool) : Bool :=
  decide (2 ≤ guardasDeNoHijos) && paraGuardarAUnHijo

/-- Art. 536: "No se admitirá como excusa el no hallar fiadores, si el que la alega tiene
bienes." -/
def excusaPorFaltaDeFiadores (noHallaFiadores tieneBienes : Bool) : Bool :=
  noHallaFiadores && !tieneBienes

end LeyesEcuador.CodigoCivil.Uniones
