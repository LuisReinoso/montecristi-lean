import LeyesEcuador.Basico

/-!
# Período de prueba (Código del Trabajo, Art. 15)

Autor: Daniel Sánchez

Texto sustituido por el Art. 3 de la Ley Orgánica para la Justicia Laboral,
R.O.-3S. 483, 20-IV-2015.

> En todo contrato de plazo indefinido, cuando se celebre por primera vez,
> podrá señalarse un tiempo de prueba, de duración máxima de noventa días.
> Únicamente para el caso de los contratos de servicio doméstico o trabajo
> remunerado del hogar, el período de prueba será de hasta quince días.
> No podrá establecerse más de un período de prueba entre el mismo trabajador
> y empleador, sea cual sea la modalidad de contratación.
> [...]
> El empleador no podrá mantener simultáneamente trabajadores con período a
> prueba por un número que exceda al quince por ciento del total de sus
> trabajadores. Sin embargo, los empleadores que inicien sus operaciones en el
> país, o los existentes que amplíen o diversifiquen su industria, actividad o
> negocio, no se sujetarán al porcentaje del quince por ciento durante los
> seis meses posteriores [...]
> Para el caso de ampliación o diversificación, la exoneración del porcentaje
> no se aplicará con respecto a todos los trabajadores de la empresa sino
> exclusivamente sobre el incremento en el número de trabajadores de las nuevas
> actividades comerciales o industriales.
-/

namespace LeyesEcuador.CodigoTrabajo

/-- Duración máxima del período de prueba, en días. -/
def pruebaMaxima (trabajoDelHogar : Bool) : Nat :=
  if trabajoDelHogar then 15 else 90

/-- Lo que el Art. 15 necesita saber de un período de prueba pactado. -/
structure PeriodoPrueba where
  dias : Nat
  trabajoDelHogar : Bool := false
  /-- Primer contrato de plazo indefinido entre las mismas partes. -/
  primerContrato : Bool := true
  /-- Hubo antes un período de prueba entre el mismo trabajador y empleador. -/
  pruebaPrevia : Bool := false
  deriving Repr

/-- Un período de prueba es válido si es el primero entre las partes y no
excede el máximo. -/
def pruebaValida (p : PeriodoPrueba) : Bool :=
  p.primerContrato && !p.pruebaPrevia && p.dias ≤ pruebaMaxima p.trabajoDelHogar

/-- Cupo del Art. 15: quienes están a prueba no pueden exceder el 15 % del
total de trabajadores, salvo durante los seis meses de exoneración por inicio de
operaciones. Para la ampliación o diversificación, ver `cupoPruebaEnAmpliacion`. -/
def cupoPruebaRespetado (totalTrabajadores enPrueba : Nat)
    (exonerado : Bool := false) : Bool :=
  exonerado || enPrueba * 100 ≤ 15 * totalTrabajadores

/-- Cupo durante los seis meses de una ampliación o diversificación: el 15 % sigue
rigiendo para quienes no son parte del incremento. `nuevos` y `nuevosEnPrueba` son
los trabajadores del incremento, ya incluidos en los totales. -/
def cupoPruebaEnAmpliacion (totalTrabajadores enPrueba nuevos nuevosEnPrueba : Nat) : Bool :=
  cupoPruebaRespetado (totalTrabajadores - nuevos) (enPrueba - nuevosEnPrueba)

/-- Una empresa de 100 que contrata 20 más, todos a prueba, puede tener además 15 a
prueba entre los anteriores, no 16. -/
example : cupoPruebaEnAmpliacion 120 35 20 20 = true := by decide
example : cupoPruebaEnAmpliacion 120 36 20 20 = false := by decide

/-- Consecuencia literal del cupo: un empleador sin exoneración que tiene
menos de siete trabajadores no puede tener a nadie a prueba, porque el 15 %
de seis es 0,9 personas. Es una pregunta abierta (I-08). -/
theorem sin_prueba_bajo_siete (n : Nat) (h : n < 7) :
    cupoPruebaRespetado n 1 = false := by
  simp [cupoPruebaRespetado]
  omega

/-- Art. 15: "el excedente de trabajadores del porcentaje antes indicado, pasen a
ser trabajadores permanentes, en orden de antigüedad en el ingreso a labores."
Cuántos pasan a permanentes: los que están a prueba por encima del 15 % del
total, redondeado hacia abajo (I-01). -/
def excedenteEnPrueba (totalTrabajadores enPrueba : Nat) : Nat :=
  enPrueba - totalTrabajadores * 15 / 100

/-- No hay excedente exactamente cuando se respeta el cupo. -/
theorem sin_excedente_iff_cupo (total enPrueba : Nat) :
    excedenteEnPrueba total enPrueba = 0 ↔ cupoPruebaRespetado total enPrueba = true := by
  simp only [excedenteEnPrueba, cupoPruebaRespetado, Bool.false_or, decide_eq_true_eq]
  omega

example : excedenteEnPrueba 20 5 = 2 := by decide

example : pruebaValida { dias := 90 } = true := by decide
example : pruebaValida { dias := 91 } = false := by decide
example : pruebaValida { dias := 30, trabajoDelHogar := true } = false := by decide
example : cupoPruebaRespetado 20 3 = true := by decide

end LeyesEcuador.CodigoTrabajo
