import LeyesEcuador.IdentidadCivil.IdentidadCedula
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Multas (LOGIDC, Arts. 89, 90 y 102)

Autor: Daniel Sánchez

Las tres multas de la ley, en centavos: por no actualizar la cédula, por renovarla tarde y
por la inscripción tardía de un nacimiento que el profesional de la salud debía registrar.

La multa por no registrar la residencia (Art. 75.8) se derogó en 2024. La obligación de
registrarla sigue en el Art. 75.3, sin sanción en esta ley.

El salario básico entra como dato, porque la ley solo dice de qué año es en el Art. 102; en los
otros dos se toma el del día en que se cobra (I-3220). Los montos se redondean hacia abajo al
centavo al final de la cuenta, no día por día (I-01, I-3221).
-/

namespace LeyesEcuador.IdentidadCivil

open CodigoCivil

/-- Art. 89: si no se actualizó a tiempo, "la multa de un valor equivalente al cinco por ciento del
salario básico unificado." Se cobra al emitir la nueva cédula. -/
def multaPorNoActualizar (sbu : Nat) (aTiempo : Bool) : Nat :=
  if aTiempo then 0 else porcentaje 5 sbu

/-- Art. 90: "multa equivalente al 1 por mil del salario básico unificado del trabajador en general por
cada día de retraso, hasta un máximo de un salario básico unificado del trabajador en general. Los
ecuatorianos en el exterior estarán exentos del pago de esta multa." -/
def multaPorRenovarTarde (sbu diasDeRetraso : Nat) (ecuatorianoEnElExterior : Bool) : Nat :=
  if ecuatorianoEnElExterior then 0 else min sbu (sbu * diasDeRetraso / 1000)

/-- Art. 102: si la inscripción de un nacimiento es extraordinaria por omisión del profesional de la salud
que atendió el parto, "una multa equivalente al 1% del salario básico unificado del trabajador en
general a la fecha de efectuarse la inscripción por cada día de retardo." -/
def multaDelProfesional (sbu diasDeRetardo : Nat) : Nat := sbu * diasDeRetardo / 100

/-- Días de retardo del Art. 102: los que pasan del plazo ordinario (I-3222). -/
def diasDeRetardo (l : LugarDelParto) (diasDesdeElNacimiento : Nat) : Nat :=
  diasDesdeElNacimiento - plazoDeInscripcion l

/-- Hay retardo si y solo si la inscripción es extraordinaria (Art. 25), que es cuando el Art. 102 pone la
multa. -/
theorem retardo_iff_extraordinaria (l : LugarDelParto) (d : Nat) :
    0 < diasDeRetardo l d ↔ esExtraordinaria l d = true := by
  simp only [diasDeRetardo, esExtraordinaria, decide_eq_true_eq]
  omega

/-! ## Topes -/

/-- La multa por renovar tarde nunca pasa de un salario básico. -/
theorem renovar_tarde_tope (s d : Nat) (x : Bool) : multaPorRenovarTarde s d x ≤ s := by
  unfold multaPorRenovarTarde
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

/-- Desde los mil días de retraso la multa es el salario básico completo y ya no sube. -/
theorem tope_a_los_mil_dias (s d : Nat) (h : 1000 ≤ d) :
    multaPorRenovarTarde s d false = s := by
  have h1 : s ≤ s * d / 1000 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    exact Nat.mul_le_mul_left s h
  simp only [multaPorRenovarTarde, Bool.false_eq_true, ite_false]
  exact Nat.min_eq_left h1

/-- A los 999 días todavía falta un poco (salario básico de 2026). -/
example : multaPorRenovarTarde 48200 999 false = 48151 := by decide

/-- La multa del profesional no tiene tope: a los cien días llega a un salario básico y sigue
creciendo. -/
theorem profesional_sin_tope (s k : Nat) : multaDelProfesional s (100 * k) = s * k := by
  unfold multaDelProfesional
  rw [show s * (100 * k) = s * k * 100 by rw [Nat.mul_comm 100 k, Nat.mul_assoc]]
  exact Nat.mul_div_cancel _ (by omega)

/-- Con el mismo atraso, el profesional nunca paga menos que quien renueva tarde. -/
theorem profesional_paga_mas (s d : Nat) (x : Bool) :
    multaPorRenovarTarde s d x ≤ multaDelProfesional s d := by
  unfold multaPorRenovarTarde multaDelProfesional
  split
  · exact Nat.zero_le _
  · refine Nat.le_trans (Nat.min_le_right _ _) ?_
    generalize s * d = m
    omega

/-- Renovar tarde cuesta lo mismo que no actualizar a los cincuenta días de retraso; antes cuesta
menos o igual. -/
theorem cincuenta_dias_igualan (s d : Nat) (h : d ≤ 50) :
    multaPorRenovarTarde s 50 false = multaPorNoActualizar s false ∧
      multaPorRenovarTarde s d false ≤ multaPorNoActualizar s false := by
  have e50 : multaPorRenovarTarde s 50 false = multaPorNoActualizar s false := by
    simp only [multaPorRenovarTarde, multaPorNoActualizar, porcentaje, Bool.false_eq_true,
      ite_false]
    omega
  refine ⟨e50, ?_⟩
  rw [← e50]
  simp only [multaPorRenovarTarde, Bool.false_eq_true, ite_false]
  have := Nat.div_le_div_right (c := 1000) (Nat.mul_le_mul_left s h)
  omega

/-! ## Cuentas de 2026 -/

/-- Con el salario básico de 2026 (US$ 482): no actualizar cuesta US$ 24,10; cada día de renovar tarde,
unos 48 centavos; cada día de retardo del profesional, US$ 4,82. -/
example : (Acuerdos.salarioBasico 2026).map (multaPorNoActualizar · false) = some 2410 ∧
    (Acuerdos.salarioBasico 2026).map (multaPorRenovarTarde · 1 false) = some 48 ∧
    (Acuerdos.salarioBasico 2026).map (multaPorRenovarTarde · 100 false) = some 4820 ∧
    (Acuerdos.salarioBasico 2026).map (multaDelProfesional · 1) = some 482 := by decide

/-- Una cédula del 1 de enero de 2016 renovada el 25 de diciembre de 2026: venció el 1 de enero, hubo
treinta días para renovar y pasaron 328 más. La multa es de US$ 158,09. -/
example : diasDeRetrasoEnRenovar ⟨2016, 1, 1⟩ ⟨2026, 12, 25⟩ = 328 ∧
    multaPorRenovarTarde 48200 328 false = 15809 ∧
    multaPorRenovarTarde 48200 328 true = 0 := by decide

/-- Redondear día por día daría otra cifra: 48 centavos por 328 días son US$ 157,44. -/
example : 328 * multaPorRenovarTarde 48200 1 false = 15744 := by decide

/-- Un parto en centro de salud que el profesional debía inscribir y se inscribe el día 13: diez días de
retardo, US$ 48,20. -/
example : multaDelProfesional 48200 (diasDeRetardo .centroDeSalud 13) = 4820 := by decide

end LeyesEcuador.IdentidadCivil
