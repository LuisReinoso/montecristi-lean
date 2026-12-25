import LeyesEcuador.Basico

/-!
# Prescripción (Código del Trabajo, Arts. 635 a 637)

Autor: Daniel Sánchez

Cuándo prescriben las acciones que nacen del trabajo: tres años como regla
general (Art. 635), un mes para tres acciones especiales (Art. 636), y cómo la
suspensión cambia el conteo, con un tope de cinco años (Art. 637).

El tiempo se cuenta en meses calendario completos (I-114) desde la terminación
de la relación laboral, que se toma como el momento en que la obligación se
hizo exigible (I-231, I-235). La suspensión se modela como tiempo que no cuenta
(I-234). El texto no prevé suspensión para los plazos de menos de tres años
(I-233).
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 635: tres años -/

/-- Art. 635: "Las acciones provenientes de los actos y contratos de trabajo prescriben en tres años, contados desde la terminación de la relación laboral, sin perjuicio de lo dispuesto en los artículos que siguen y en los demás casos de prescripción de corto tiempo, especialmente contemplados en este Código." -/
def mesesPrescripcionGeneral : Nat := 36

/-- Art. 637: "pero transcurridos cinco años desde que la obligación se hizo exigible, no se aceptará motivo alguno de suspensión y toda acción se declarará prescrita." -/
def mesesTopeDeSuspension : Nat := 60

/-- Con `plazo` meses de prescripción, `transcurridos` meses desde la terminación y
`suspendidos` meses en que la acción no corrió, dice si ya prescribió.
Para plazos de tres años o más, prescribe cuando el tiempo que cuenta llega al
plazo, o al cumplirse cinco años desde la terminación. Para plazos menores, el
texto no prevé suspensión y prescribe al cumplirse el plazo (I-233).

Un mes cuenta como transcurrido solo después de la media noche del día en que se
cumple (Código Civil, Arts. 33 y 34): el mismo día del aniversario la demanda
todavía llega a tiempo y han transcurrido 35 meses completos, no 36. -/
def accionPrescrita (plazo transcurridos suspendidos : Nat) : Bool :=
  if mesesPrescripcionGeneral ≤ plazo then
    decide (mesesTopeDeSuspension ≤ transcurridos) || decide (plazo ≤ transcurridos - suspendidos)
  else
    decide (plazo ≤ transcurridos)

/-- Sin suspensión, a los tres años prescribe la acción de plazo general. -/
example : accionPrescrita mesesPrescripcionGeneral mesesPrescripcionGeneral 0 = true := by
  decide

/-- Con doce meses de suspensión, tres años no bastan: a los 36 meses la acción
todavía no prescribe. -/
example : accionPrescrita mesesPrescripcionGeneral 36 12 = false := by decide

/-- Con doce meses de suspensión, prescribe a los 48 meses. -/
example : accionPrescrita mesesPrescripcionGeneral 48 12 = true := by decide

/-- Art. 637: a los cinco años desde que la obligación se hizo exigible la acción
prescribe, haya habido suspensión o no. -/
theorem cinco_anios_prescriben_aunque_haya_suspension (plazo t s : Nat)
    (hp : mesesPrescripcionGeneral ≤ plazo) (ht : mesesTopeDeSuspension ≤ t) :
    accionPrescrita plazo t s = true := by
  simp [accionPrescrita, hp, ht]

/-- Art. 637: mientras no pasen tres años contados sin la suspensión, ni cinco
años desde que la obligación se hizo exigible, la acción no prescribe. -/
theorem suspension_no_acorta_el_plazo (t s : Nat)
    (ht : t < mesesTopeDeSuspension) (hs : t - s < mesesPrescripcionGeneral) :
    accionPrescrita mesesPrescripcionGeneral t s = false := by
  have h1 : ¬ mesesTopeDeSuspension ≤ t := by
    simp only [mesesTopeDeSuspension] at ht ⊢; omega
  have h2 : ¬ mesesPrescripcionGeneral ≤ t - s := by
    simp only [mesesPrescripcionGeneral] at hs ⊢; omega
  simp [accionPrescrita, h1, h2]

/-- Antes del tope de cinco años, prescribir exige que el tiempo que cuenta (sin
la suspensión) llegue al plazo. -/
theorem tiempo_util_antes_del_tope (plazo t s : Nat) (h : accionPrescrita plazo t s = true)
    (hp : mesesPrescripcionGeneral ≤ plazo) (ht : t < mesesTopeDeSuspension) :
    plazo ≤ t - s := by
  simp only [accionPrescrita, hp, ite_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · simp only [mesesTopeDeSuspension] at h ht; omega
  · exact h

/-! ## Art. 636: un mes -/

/-- Las tres acciones del Art. 636, por letra. -/
inductive AccionEspecial where
  /-- Literal a): la de los trabajadores para volver a ocupar el puesto. -/
  | volverAlPuesto
  /-- Literal b): la de los empleadores para despedir o dar por terminado el contrato. -/
  | despedirOTerminar
  /-- Literal c): la de los empleadores por indemnización por ejecución defectuosa. -/
  | indemnizacionPorEjecucion
  deriving DecidableEq

/-- Art. 636: "Prescriben en un mes estas acciones:"

a) "La de los trabajadores para volver a ocupar el puesto que hayan dejado provisionalmente por causas legales;"

b) "La de los empleadores para despedir o dar por terminado el contrato con el trabajador; y,"

c) "La de los empleadores, para exigir del trabajador indemnización por imperfecta o defectuosa ejecución del trabajo ya concluido y entregado." -/
def plazoAccionEspecial : AccionEspecial → Nat := fun _ => 1

/-- Prescripción de las acciones del Art. 636, con `transcurridos` meses desde el
hecho que las origina (I-232). El texto no prevé suspensión para ellas (I-233). -/
def accionEspecialPrescrita (a : AccionEspecial) (transcurridos : Nat) : Bool :=
  accionPrescrita (plazoAccionEspecial a) transcurridos 0

/-- Un mes después del hecho, prescribe cualquiera de las tres. -/
theorem especial_prescribe_al_mes (a : AccionEspecial) :
    accionEspecialPrescrita a 1 = true := by
  cases a <;> simp [accionEspecialPrescrita, accionPrescrita, plazoAccionEspecial,
    mesesPrescripcionGeneral]

/-- Antes del primer mes, ninguna de las tres ha prescrito. -/
theorem especial_no_prescribe_antes_del_mes (a : AccionEspecial) :
    accionEspecialPrescrita a 0 = false := by
  cases a <;> simp [accionEspecialPrescrita, accionPrescrita, plazoAccionEspecial,
    mesesPrescripcionGeneral]

/-- Una acción del Art. 636 prescribe mucho antes que la general del Art. 635. -/
theorem especial_mas_corta_que_general (a : AccionEspecial) :
    plazoAccionEspecial a < mesesPrescripcionGeneral := by
  cases a <;> simp [plazoAccionEspecial, mesesPrescripcionGeneral]

end LeyesEcuador.CodigoTrabajo
