import LeyesEcuador.Coplafip.CoplafipReglaDeuda

/-!
# Medidas preventivas, correctivas e infracciones (COPLAFIP, Art. 179 e innumerados 25 a 30 tras el Art. 177)

Autor: Daniel Sánchez

Qué se bloquea al acercarse al límite de deuda, qué pasa tras una advertencia
de incumplimiento, los plazos del plan de fortalecimiento y sostenibilidad
fiscal y las cinco infracciones de los servidores.
-/

namespace LeyesEcuador.Coplafip

/-! ## Medidas automáticas -/

/-- `innumerado-tras-177-25`: "Cuando el saldo de deuda pública se sitúe por encima del 95% de los límites
establecidos en los artículos correspondientes de este Código o cuando la política de gestión de
riesgos fiscales lo determine pertinente" se activa el bloqueo. Saldo y límite en la misma
unidad. -/
def bloqueoActivado (saldo limite : Nat) (loPideLaPoliticaDeRiesgos : Bool) : Bool :=
  decide (limite * 95 < saldo * 100) || loPideLaPoliticaDeRiesgos

/-- `innumerado-tras-177-25`: la entidad "no podrá realizar operaciones de endeudamiento que impliquen
incremento neto del saldo, quedando habilitada para ejecutar solo operaciones de manejo de tesorería no
superiores a trescientos sesenta (360) días." Se aplica también el límite del camino de reducción
(I-1720). -/
def operacionPermitida (bloqueada esManejoDeTesoreria : Bool) (plazoEnDias : Nat) : Bool :=
  !bloqueada || (esManejoDeTesoreria && decide (plazoEnDias ≤ 360))

example : bloqueoActivado 95 100 false = false := by decide
example : bloqueoActivado 96 100 false = true := by decide
example : operacionPermitida true true 361 = false := by decide

/-- El bloqueo llega antes que el incumplimiento: quien pasó el límite ya estaba bloqueado. -/
theorem bloqueo_precede_al_incumplimiento (saldo limite : Nat) (h : limite < saldo) :
    bloqueoActivado saldo limite false = true := by
  simp only [bloqueoActivado, Bool.or_false, decide_eq_true_eq]
  omega

/-- Con el límite del 57 % del PIB, el bloqueo empieza sobre el 54,15 %. En centésimas de punto. -/
example : bloqueoActivado 5415 5700 false = false ∧ bloqueoActivado 5416 5700 false = true := by
  decide

/-! ## Advertencia y medidas correctivas -/

inductive EfectoDeLaAdvertencia where
  | plazoCorriendo
  | riesgoMitigado
  | medidasCorrectivas
  deriving Repr, DecidableEq

/-- `innumerado-tras-177-26`: tras la advertencia la entidad actúa "en el plazo de un mes", y "Si no se
adoptasen las medidas se aplicarán las medidas correctivas previstas en este Código". Un mes son 30
días (I-1701). -/
def efectoDeLaAdvertencia (adoptoMedidas : Bool) (dias : Nat) : EfectoDeLaAdvertencia :=
  if adoptoMedidas then .riesgoMitigado
  else if dias ≤ 30 then .plazoCorriendo else .medidasCorrectivas

example : efectoDeLaAdvertencia false 30 = .plazoCorriendo := by decide
example : efectoDeLaAdvertencia false 31 = .medidasCorrectivas := by decide

/-! ## Plan de fortalecimiento y sostenibilidad fiscal -/

inductive OrigenDelPlan where
  | incumplimiento
  | suspensionDeReglas
  deriving Repr, DecidableEq

/-- `innumerado-tras-177-28`: el plan tiene seis contenidos mínimos. "En el caso de que el plan se origine por
la suspensión de las reglas, además contendrá lo siguiente": el cronograma y "Un análisis del perfil y
sensibilidad de la deuda pública". La identificación de las causas del incumplimiento se exige "cuando
se elabore por incumplimiento de reglas". -/
def contenidosExigidos : OrigenDelPlan → Nat
  | .incumplimiento => 6
  | .suspensionDeReglas => 6 - 1 + 2

/-- Suspender las reglas exige un plan más extenso que incumplirlas. -/
theorem suspension_exige_mas : contenidosExigidos .incumplimiento <
    contenidosExigidos .suspensionDeReglas := by decide

/-- `innumerado-tras-177-28`: la entidad aprueba "en el plazo de 15 días desde que se produzca el incumplimiento,
las reformas presupuestarias que garanticen el cumplimiento de los objetivos fiscales". -/
def reformasEnPlazo (diasDesdeElIncumplimiento : Nat) : Bool :=
  decide (diasDesdeElIncumplimiento ≤ 15)

/-- `innumerado-tras-177-29`: los planes se agregan al Subsistema de Información "en el plazo máximo de un mes
desde que se constate el incumplimiento". Corre desde la constatación y no desde el hecho
(I-1721). -/
def planRegistradoEnPlazo (diasDesdeLaConstatacion : Nat) : Bool :=
  decide (diasDesdeLaConstatacion ≤ 30)

/-- `innumerado-tras-177-28`: "El plan no podrá ser revocado, estará en vigor hasta que finalice el segundo
año". Termina antes si la entidad cumple y "una vez que el ente rector de las finanzas públicas emita un
informe favorable respecto a la capacidad para mantener el cumplimiento". El primer año es el del plan
(I-1721). -/
def planEnVigor (anioDelPlan anio : Nat) (yaCumple informeFavorable : Bool) : Bool :=
  decide (anioDelPlan ≤ anio) && decide (anio ≤ anioDelPlan + 1) && !(yaCumple && informeFavorable)

/-- Cumplir antes de tiempo no basta: falta el informe favorable. -/
example : planEnVigor 2026 2027 true false = true := by decide
example : planEnVigor 2026 2027 true true = false := by decide
example : planEnVigor 2026 2028 false false = false := by decide

/-- `innumerado-tras-177-30`: el seguimiento del plan se publica "trimestralmente", y "Las medidas correctivas
deberán ser aplicadas en el plazo máximo de 30 días, bajo responsabilidad personal de la máxima
autoridad de la entidad omisa." -/
def respondeLaMaximaAutoridad (medidasAplicadas : Bool) (dias : Nat) : Bool :=
  !medidasAplicadas && decide (30 < dias)

/-- Informes de seguimiento durante los dos años del plan. -/
def informesDelPlan : Nat := 2 * (12 / 3)

example : informesDelPlan = 8 := by decide
example : respondeLaMaximaAutoridad false 31 = true := by decide

/-! ## Art. 179: infracciones -/

/-- Las cinco infracciones del Art. 179, en su orden. -/
inductive Infraccion where
  | comprometerSinCertificacion
  | documentoSinAutorizacion
  | certificarSobreElTecho
  | negarInformacion
  | comprometerSinFuente
  deriving Repr, DecidableEq

/-- Lo que hizo un servidor encargado del manejo presupuestario. -/
structure ActuacionPresupuestaria where
  comprometio : Bool
  teniaCertificacion : Bool
  teniaFuente : Bool
  montoCertificado : Nat
  techo : Nat
  documentoNoAutorizado : Bool
  negoInformacionSinJustificar : Bool
  deriving Repr, DecidableEq

/-- Art. 179: son infracciones "Contraer compromisos, celebrar contratos o autorizar obligaciones, sin
certificación presupuestaria"; "Emitir documentos fiscales sin la correspondiente autorización o en
contravención de los procedimientos"; "Emitir certificaciones presupuestarias por sobre su techo
presupuestario"; "Negar injustificadamente el envío de la información solicitada por el ente rector de
las finanzas públicas"; y "Realizar compromisos presupuestarios sin identificar fuentes de
financiamiento." La sanción la fijan otras leyes. -/
def infracciones (a : ActuacionPresupuestaria) : List Infraccion :=
  (if a.comprometio && !a.teniaCertificacion then [.comprometerSinCertificacion] else []) ++
  (if a.documentoNoAutorizado then [.documentoSinAutorizacion] else []) ++
  (if a.techo < a.montoCertificado then [.certificarSobreElTecho] else []) ++
  (if a.negoInformacionSinJustificar then [.negarInformacion] else []) ++
  (if a.comprometio && !a.teniaFuente then [.comprometerSinFuente] else [])

/-- Un mismo compromiso puede ser dos infracciones: sin certificación y sin fuente. -/
example : infracciones ⟨true, false, false, 0, 100, false, false⟩ =
    [.comprometerSinCertificacion, .comprometerSinFuente] := by decide

/-- Quien certifica dentro del techo, con respaldo y sin ocultar nada, no comete ninguna. -/
theorem actuacion_regular (m t : Nat) (h : m ≤ t) :
    infracciones ⟨true, true, true, m, t, false, false⟩ = [] := by
  have : ¬ t < m := by omega
  simp [infracciones, this]

end LeyesEcuador.Coplafip
