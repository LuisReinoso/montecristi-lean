import LeyesEcuador.LOGJCC.NormasComunes
import LeyesEcuador.Constitucion.Organismos

/-!
# Acción extraordinaria de protección (LOGJCC, Arts. 58 a 63, 65 y 66)

Autor: Daniel Sánchez

Contra qué decisiones procede, quién la presenta, el término de veinte días, los requisitos de
la demanda, lo que verifica la sala de admisión y los términos para remitir el expediente y
resolver. También el término de la acción contra decisiones de la justicia indígena. Se
compara con los Arts. 94 y 437 de la Constitución (`procedeExtraordinaria` en `Garantias.lean`,
`admiteAccionExtraordinaria` en `Organismos.lean`).
-/

namespace LeyesEcuador.LOGJCC

/-! ## Arts. 58 y 59: objeto y legitimación -/

/-- La clase de decisión judicial impugnada. -/
inductive DecisionImpugnada where
  | sentencia
  | autoDefinitivo
  | resolucionConFuerzaDeSentencia
  | autoNoDefinitivo
  deriving Repr, DecidableEq

/-- Art. 58: la acción protege los derechos "en sentencias, autos definitivos, resoluciones con
fuerza de sentencia, en los que se hayan violado por acción u omisión derechos reconocidos en
la Constitución." -/
def decisionImpugnable : DecisionImpugnada → Bool
  | .autoNoDefinitivo => false
  | _ => true

/-- Art. 59: "La acción extraordinaria de protección puede ser interpuesta por cualquier persona
o grupo de personas que han o hayan debido ser parte en un proceso por sí mismas o por medio de
procurador judicial." -/
def legitimadoAEP (fueParte debioSerParte : Bool) : Bool := fueParte || debioSerParte

/-! ## Art. 60: término para accionar -/

/-- Art. 60: "El término máximo para la interposición de la acción será de veinte días contados
desde la notificación de la decisión judicial a la que se imputa la violación del derecho
constitucional, para quienes fueron parte; y, para quienes debieron serlo, el término correrá
desde que tuvieron conocimiento de la providencia." -/
def diasParaLaAccionExtraordinaria : Nat := 20

def aepATiempo (fueParte : Bool) (diasDesdeLaNotificacion diasDesdeElConocimiento : Nat) : Bool :=
  dentroDe diasParaLaAccionExtraordinaria
    (if fueParte then diasDesdeLaNotificacion else diasDesdeElConocimiento)

/-- Quien fue parte cuenta desde la notificación, aunque haya conocido la decisión después. -/
example : aepATiempo true 21 5 = false := by decide

/-- Quien debió ser parte cuenta desde que conoció la providencia. -/
example : aepATiempo false 300 20 = true := by decide

/-! ## Art. 61: requisitos de la demanda -/

/-- Art. 61, numeral 3: "Demostración de haber agotado los recursos ordinarios y
extraordinarios, salvo que sean ineficaces o inadecuados o que la falta de interposición de
estos recursos no fuera atribuible a la negligencia del titular del derecho constitucional
vulnerado." -/
def agotamientoSuficiente (agotoLosRecursos recursosIneficacesOInadecuados
    faltaPorNegligenciaPropia : Bool) : Bool :=
  agotoLosRecursos || recursosIneficacesOInadecuados || !faltaPorNegligenciaPropia

/-- La ley cubre todos los casos del Art. 94 de la Constitución: quien cumple el agotamiento
constitucional cumple el legal. -/
theorem agotamiento_cubre_la_constitucion (v a i n : Bool)
    (h : Constitucion.procedeExtraordinaria true v a n = true) :
    agotamientoSuficiente a i n = true := by
  cases v <;> cases a <;> cases i <;> cases n <;> simp_all [Constitucion.procedeExtraordinaria,
    agotamientoSuficiente]

/-- La ley agrega una salvedad que el Art. 94 no tiene: los recursos ineficaces o inadecuados
no hay que agotarlos, aunque su falta sea por negligencia del titular (I-1110). -/
example : agotamientoSuficiente false true true = true
    ∧ Constitucion.procedeExtraordinaria true true false true = false := ⟨rfl, rfl⟩

/-! ## Art. 62: admisión -/

/-- Art. 62: la judicatura que dictó la decisión debe "remitir el expediente completo a la Corte
Constitucional en un término máximo de cinco días." "La sala de admisión en el término de diez
días deberá verificar lo siguiente". -/
def diasParaRemitirElExpediente : Nat := 5

def diasParaAdmitir : Nat := 10

/-- Art. 63: "La Corte Constitucional tendrá el término máximo de treinta días contados desde la
recepción del expediente para resolver la acción." -/
def diasParaResolverAEP : Nat := 30

/-- Lo que la sala de admisión sabe de la demanda. -/
structure DemandaAEP where
  decision : DecisionImpugnada
  /-- Art. 61, numeral 2: la decisión está ejecutoriada. -/
  ejecutoriada : Bool
  fueParte : Bool
  debioSerParte : Bool
  diasDesdeLaNotificacion : Nat
  diasDesdeElConocimiento : Nat
  agotoLosRecursos : Bool
  recursosIneficacesOInadecuados : Bool
  faltaPorNegligenciaPropia : Bool
  argumentoClaroSobreElDerechoViolado : Bool
  relevanciaConstitucionalJustificada : Bool
  soloLoInjustoOEquivocado : Bool
  faltaOErroneaAplicacionDeLaLey : Bool
  apreciacionDeLaPrueba : Bool
  contraElTCEEnPeriodoElectoral : Bool
  /-- Art. 62, numeral 8: admitirla permite solventar una violación grave, fijar o corregir
  precedentes, o resolver un asunto de relevancia nacional. -/
  gravedadORelevancia : Bool
  deriving Repr

/-- Art. 62: la sala verifica, entre otros, "Que el fundamento de la acción no se agote
solamente en la consideración de lo injusto o equivocado de la sentencia", "Que el fundamento
de la acción no se sustente en la falta de aplicación o errónea aplicación de la ley", "Que el
fundamento de la acción no se refiera a la apreciación de la prueba por parte de la jueza o
juez", "Que la acción se haya presentado dentro del término establecido en el artículo 60 de
esta ley" y "Que la acción no se plantee contra decisiones del Tribunal Contencioso Electoral
durante el período electoral". Se suman los requisitos de los Arts. 58, 59 y 61. -/
def admisibleAEP (d : DemandaAEP) : Bool :=
  decisionImpugnable d.decision && d.ejecutoriada && legitimadoAEP d.fueParte d.debioSerParte
    && aepATiempo d.fueParte d.diasDesdeLaNotificacion d.diasDesdeElConocimiento
    && agotamientoSuficiente d.agotoLosRecursos d.recursosIneficacesOInadecuados
      d.faltaPorNegligenciaPropia
    && d.argumentoClaroSobreElDerechoViolado && d.relevanciaConstitucionalJustificada
    && !d.soloLoInjustoOEquivocado && !d.faltaOErroneaAplicacionDeLaLey
    && !d.apreciacionDeLaPrueba && !d.contraElTCEEnPeriodoElectoral && d.gravedadORelevancia

/-- Una demanda admitida cumple lo que la Corte constata según el Art. 437 de la Constitución:
decisión firme y alegación de violación de derechos. -/
theorem admisible_cumple_art437 (d : DemandaAEP) (h : admisibleAEP d = true) :
    Constitucion.admiteAccionExtraordinaria d.ejecutoriada
      d.argumentoClaroSobreElDerechoViolado = true := by
  simp only [admisibleAEP, Bool.and_eq_true] at h
  simp [Constitucion.admiteAccionExtraordinaria, h]

/-- Presentada el día 21, la demanda se inadmite aunque todo lo demás esté bien. -/
theorem fuera_de_termino_inadmisible (d : DemandaAEP) (hp : d.fueParte = true)
    (ht : 20 < d.diasDesdeLaNotificacion) : admisibleAEP d = false := by
  have : ¬ d.diasDesdeLaNotificacion ≤ 20 := by omega
  simp [admisibleAEP, aepATiempo, dentroDe, diasParaLaAccionExtraordinaria, hp, this]

/-- Discutir solo cómo el juez apreció la prueba no abre la acción. -/
theorem prueba_no_se_revisa (d : DemandaAEP) (h : d.apreciacionDeLaPrueba = true) :
    admisibleAEP d = false := by
  simp [admisibleAEP, h]

/-- Art. 62: la inadmisión "no será susceptible de apelación" y "La admisión de la acción no
suspende los efectos del auto o sentencia objeto de la acción." -/
def admisionSuspendeLaDecision : Bool := false

/-- Días de término desde la decisión hasta la sentencia de la Corte, a lo sumo, para quien fue
parte: 20 para presentar, 5 para remitir y 30 para resolver. La sala de admisión decide dentro
de esos 30 días, que corren desde la recepción del expediente. -/
theorem aep_a_lo_sumo :
    diasParaLaAccionExtraordinaria + diasParaRemitirElExpediente + diasParaResolverAEP = 55 :=
  rfl

/-! ## Arts. 65 y 66: decisiones de la justicia indígena -/

/-- Art. 65: la persona inconforme con la decisión indígena "podrá acudir a la Corte
Constitucional y presentar la impugnación de esta decisión, en el término de veinte días de que
la haya conocido." -/
def diasContraDecisionIndigena : Nat := 20

/-- El mismo término que la acción extraordinaria contra la justicia ordinaria, pero siempre
desde que se conoció la decisión. -/
theorem indigena_como_ordinaria : diasContraDecisionIndigena = diasParaLaAccionExtraordinaria :=
  rfl

/-- Art. 66, numeral 7: la acción verbal o escrita "será reducida a escrito por el personal de la
Corte dentro del término de veinte días." -/
def diasParaReducirAEscrito : Nat := 20

/-- Art. 65: procede contra la decisión indígena "por violar los derechos constitucionalmente
garantizados o discriminar a la mujer por el hecho de ser mujer". -/
def procedeContraDecisionIndigena (violaDerechos discriminaALaMujer : Bool)
    (diasDesdeQueLaConocio : Nat) : Bool :=
  (violaDerechos || discriminaALaMujer) && dentroDe diasContraDecisionIndigena diasDesdeQueLaConocio

example : procedeContraDecisionIndigena false true 20 = true := by decide
example : procedeContraDecisionIndigena true false 21 = false := by decide

end LeyesEcuador.LOGJCC
