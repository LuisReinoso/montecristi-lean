import LeyesEcuador.Basico

/-!
# Cobro de las indemnizaciones por riesgos del trabajo (Código del Trabajo, Arts. 401, 402, 403 y 409)

Autor: Daniel Sánchez

Cómo se cobra una indemnización por accidente o enfermedad profesional: su
preferencia frente a las hipotecas, el plazo para pagarla, el recargo por no
pagar a tiempo, la prescripción de la acción y la revisión del informe ante la
comisión central. Un año tiene 365 días (I-02); los plazos se cuentan sobre
números de día (I-190).

Los Arts. 404 a 408 (integración y funciones de las comisiones calificadoras de
riesgos) describen organismos y trámites sin cifras que se puedan calcular:
quedan sin regla. Del Art. 409 se formaliza solo la cuantía que abre la
revisión (numeral 3).

Las lecturas que el texto no fija son I-190 a I-192 y I-200 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 401: crédito privilegiado -/

/-- Clases de crédito que concurren sobre los bienes del empleador. -/
inductive ClaseDeCredito where
  | indemnizacionDeRiesgos
  | hipotecario
  | otro
  deriving Repr, DecidableEq

/-- Art. 401: "Lo que se deba por concepto de indemnizaciones según este título
se tendrá como crédito privilegiado, con preferencia, aun a los hipotecarios."
`tienePreferencia a b` dice si el crédito `a` se paga antes que el `b`. El texto
solo fija esa preferencia (I-192). -/
def tienePreferencia : ClaseDeCredito → ClaseDeCredito → Bool
  | .indemnizacionDeRiesgos, .hipotecario => true
  | _, _ => false

/-- La indemnización por riesgos se paga antes que el crédito hipotecario. -/
theorem indemnizacion_antes_que_hipoteca :
    tienePreferencia .indemnizacionDeRiesgos .hipotecario = true := rfl

/-- La preferencia no corre al revés. -/
theorem hipoteca_no_antes_que_indemnizacion :
    tienePreferencia .hipotecario .indemnizacionDeRiesgos = false := rfl

/-- Ningún crédito se prefiere a sí mismo. -/
theorem sin_preferencia_consigo_mismo (c : ClaseDeCredito) :
    tienePreferencia c c = false := by
  cases c <;> rfl

/-! ## Art. 402: plazo de pago y recargo -/

/-- Art. 402: el empleador deberá cubrir las indemnizaciones "dentro del plazo
que se le conceda, el que no podrá exceder de sesenta días, ni ser menor de
treinta." Días de plazo que el inspector puede conceder. -/
def plazoDePagoValido (dias : Nat) : Bool := 30 ≤ dias && dias ≤ 60

/-- Los plazos válidos son exactamente los de treinta a sesenta días. -/
theorem plazoDePagoValido_iff (dias : Nat) :
    plazoDePagoValido dias = true ↔ 30 ≤ dias ∧ dias ≤ 60 := by
  simp only [plazoDePagoValido, Bool.and_eq_true, decide_eq_true_eq]

/-- Art. 402: si la sentencia fuere condenatoria al empleador, "se recargarán
las indemnizaciones en un cincuenta por ciento". Indemnización con el recargo. -/
def indemnizacionConRecargo (indemnizacion : Centavos) : Centavos :=
  indemnizacion + porcentaje 50 indemnizacion

/-- Art. 402: "se abonen dobladas las rentas o pensiones vencidas desde la fecha
en que feneció el plazo dado por el inspector hasta el momento de la
liquidación". Rentas vencidas, dobladas (I-191). -/
def rentasVencidasDobladas (vencidas : Centavos) : Centavos := 2 * vencidas

/-- El recargo corre si el empleador no pagó dentro del plazo y la sentencia le
es condenatoria; se aplica "de oficio", aunque las partes no lo pidan. -/
def recargoAplica (pagadoEnPlazo sentenciaCondenatoria : Bool) : Bool :=
  !pagadoEnPlazo && sentenciaCondenatoria

/-- Lo que se liquida al empleador: indemnizaciones, con recargo si
corresponde, más las rentas vencidas dobladas. Sin pago en plazo ni sentencia
condenatoria, no hay doblez de las rentas: solo se paga lo debido. -/
def liquidacionDeRiesgo (pagadoEnPlazo sentenciaCondenatoria : Bool)
    (indemnizacion rentasVencidas : Centavos) : Centavos :=
  if recargoAplica pagadoEnPlazo sentenciaCondenatoria then
    indemnizacionConRecargo indemnizacion + rentasVencidasDobladas rentasVencidas
  else indemnizacion + rentasVencidas

/-- El recargo del cincuenta por ciento suma la mitad de la indemnización. -/
theorem indemnizacionConRecargo_eq (i : Nat) :
    indemnizacionConRecargo i = i + i / 2 := by
  simp only [indemnizacionConRecargo, porcentaje]
  show (i + i * 50 / 100 : Nat) = i + i / 2
  omega

/-- El recargo nunca deja menos que la indemnización ni más del doble. -/
theorem recargo_entre_uno_y_dos (i : Nat) :
    i ≤ indemnizacionConRecargo i ∧ indemnizacionConRecargo i ≤ 2 * i := by
  rw [indemnizacionConRecargo_eq]
  show i ≤ i + i / 2 ∧ i + i / 2 ≤ 2 * i
  omega

/-- Quien paga en plazo no sufre recargo ni dobla rentas. -/
theorem pago_en_plazo_sin_recargo (c : Bool) (i r : Nat) :
    liquidacionDeRiesgo true c i r = i + r := by
  simp [liquidacionDeRiesgo, recargoAplica]

/-- La mora con sentencia condenatoria nunca cuesta menos que pagar en plazo. -/
theorem mora_no_baja (i r : Nat) :
    liquidacionDeRiesgo true true i r ≤ liquidacionDeRiesgo false true i r := by
  have h := recargo_entre_uno_y_dos i
  have e2 : liquidacionDeRiesgo false true i r = indemnizacionConRecargo i + 2 * r := by
    simp [liquidacionDeRiesgo, recargoAplica, rentasVencidasDobladas]
  rw [pago_en_plazo_sin_recargo, e2, indemnizacionConRecargo_eq]
  show i + r ≤ i + i / 2 + 2 * r
  omega

/-- Ejemplo: US$ 10.000 de indemnización y US$ 300 de rentas vencidas, con mora y
sentencia: 10.000 + 5.000 + 600 dólares. -/
example : liquidacionDeRiesgo false true (usd 10000) (usd 300) = usd 15600 := by decide

/-! ## Art. 403: prescripción -/

/-- Art. 403: "Las acciones provenientes de este Título prescribirán en tres
años, contados desde que sobrevino el accidente o enfermedad." Si las
consecuencias se manifestaron después, el plazo corre "desde la fecha del
informe médico conferido por un facultativo autorizado del IESS". Y "en ningún
caso podrá presentarse la reclamación después de cuatro años de producido el
mismo". Los días son números de día; `informeMedico` es `none` si las
consecuencias no se manifestaron después. La reclamación hecha el último día
vale (I-190). -/
def reclamacionOportuna (accidente reclamacion : Nat) (informeMedico : Option Nat) : Bool :=
  let inicio := match informeMedico with
    | none => accidente
    | some informe => informe
  reclamacion ≤ inicio + 3 * 365 && reclamacion ≤ accidente + 4 * 365

/-- Nunca se reclama después de cuatro años del accidente. -/
theorem nunca_tras_cuatro_anios (a r : Nat) (i : Option Nat)
    (h : reclamacionOportuna a r i = true) : r ≤ a + 4 * 365 := by
  cases i <;> simp only [reclamacionOportuna, Bool.and_eq_true, decide_eq_true_eq] at h <;> omega

/-- Sin manifestación tardía rigen los tres años desde el accidente. -/
theorem sin_manifestacion_tardia (a r : Nat) :
    reclamacionOportuna a r none = true ↔ r ≤ a + 3 * 365 := by
  simp only [reclamacionOportuna, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Si el informe médico llega pasado el primer año, el tope de cuatro años
manda: el plazo de tres años desde el informe no se alcanza a usar entero. -/
theorem informe_tardio_manda_el_tope (a r i : Nat) (h : a + 365 ≤ i) :
    reclamacionOportuna a r (some i) = true ↔ r ≤ a + 4 * 365 := by
  simp only [reclamacionOportuna, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- El informe médico dentro del primer año alarga el plazo hasta tres años
desde el informe. -/
theorem informe_temprano_alarga (a r i : Nat) (h : i ≤ a + 365) :
    reclamacionOportuna a r (some i) = true ↔ r ≤ i + 3 * 365 := by
  simp only [reclamacionOportuna, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Ejemplo: accidente el día 0, secuelas con informe el día 700; se reclama el
día 1.400 (dentro de los cuatro años) pero no el 1.461. -/
example : reclamacionOportuna 0 1400 (some 700) = true ∧
    reclamacionOportuna 0 1461 (some 700) = false := by decide

/-! ## Art. 409, numeral 3: revisión ante la comisión central -/

/-- Art. 409, numeral 3: las comisiones centrales revisan el informe "cuando la
cuantía de la demanda excediere de US $ 200 dólares de los Estados Unidos de
América." Cuantía en centavos; hace falta que la supere (I-200). -/
def revisionCentralProcede (cuantia : Centavos) : Bool := usd 200 < cuantia

/-- Una demanda de exactamente US$ 200 no abre la revisión; un centavo más sí. -/
example : revisionCentralProcede (usd 200) = false ∧
    revisionCentralProcede (usd 200 + 1) = true := by decide

end LeyesEcuador.CodigoTrabajo
