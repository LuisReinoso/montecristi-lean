import LeyesEcuador.RegimenTributario.RentaPersonas
import LeyesEcuador.CodigoTrabajo.Remuneraciones

/-!
# Deducciones con tope (LRTI, Art. 10)

Autor: Daniel Sánchez

Algunas deducciones del Art. 10 que tienen un tope o un porcentaje: intereses con partes
relacionadas, la participación de los trabajadores en las utilidades, la deducción adicional por
trabajadores con discapacidad y por nuevas plazas para mujeres, y la provisión para cuentas
incobrables.

La participación de los trabajadores es el 15 % de las utilidades líquidas del Art. 97 del Código
del Trabajo (`CodigoTrabajo.participacionTotal`). Aquí se prueba cómo entra en la base del
impuesto a la renta de una sociedad.
-/

namespace LeyesEcuador.RegimenTributario

/-! ## Art. 10, numeral 2: intereses con partes relacionadas -/

/-- Art. 10, numeral 2: "el monto total del interés neto en operaciones efectuadas con partes
relacionadas no deberá ser mayor al veinte por ciento (20%) de la utilidad antes de participación
laboral, más intereses, depreciaciones y amortizaciones correspondientes al respectivo ejercicio
fiscal". Y "Los intereses pagados o devengados respecto del exceso de las relaciones indicadas no
serán deducibles." -/
def topeInteresesRelacionadas (utilidadAntesDeParticipacion intereses depreciaciones
    amortizaciones : Nat) : Nat :=
  porcentaje 20 (utilidadAntesDeParticipacion + intereses + depreciaciones + amortizaciones)

def interesesRelacionadasDeducibles (interesNeto tope : Nat) : Nat := min interesNeto tope

/-- Lo deducible nunca pasa del tope ni de lo pagado. -/
theorem intereses_deducibles_le (i t : Nat) :
    interesesRelacionadasDeducibles i t ≤ t ∧ interesesRelacionadasDeducibles i t ≤ i :=
  ⟨Nat.min_le_right _ _, Nat.min_le_left _ _⟩

/-- Con una utilidad de US$ 400.000, intereses de US$ 100.000 y depreciaciones de US$ 50.000, el
tope es US$ 110.000. -/
example : topeInteresesRelacionadas (usd 400000) (usd 100000) (usd 50000) 0 = usd 110000 := by
  decide

/-! ## Art. 10, numeral 9: remuneraciones y participación laboral -/

/-- Art. 10, numeral 9: son deducibles "Los sueldos, salarios y remuneraciones en general; los
beneficios sociales; la participación de los trabajadores en las utilidades". La deducción por
participación es la del Art. 97 del Código del Trabajo. -/
def deduccionPorParticipacion (utilidadLiquida : Nat) : Nat :=
  CodigoTrabajo.participacionTotal utilidadLiquida

/-- Utilidad que queda para el impuesto de una sociedad, sin otras conciliaciones, después de
restar la participación de los trabajadores. -/
def utilidadTrasParticipacion (utilidadLiquida : Nat) : Nat :=
  utilidadLiquida - deduccionPorParticipacion utilidadLiquida

/-- Queda al menos el 85 % de la utilidad. -/
theorem queda_al_menos_85 (u : Nat) : porcentaje 85 u ≤ utilidadTrasParticipacion u := by
  simp only [utilidadTrasParticipacion, deduccionPorParticipacion,
    CodigoTrabajo.participacionTotal, porcentaje, Centavos]
  omega

/-- Impuesto de una sociedad con la tarifa general sobre la utilidad que deja la participación. -/
def impuestoSociedadTrasParticipacion (utilidadLiquida : Nat) : Nat :=
  porcentaje tarifaSociedades (utilidadTrasParticipacion utilidadLiquida)

/-- Trabajadores y fisco juntos no se llevan más del 36,25 % de la utilidad (15 % más el 25 % del
85 %). -/
theorem participacion_mas_impuesto (u : Nat) :
    deduccionPorParticipacion u + impuestoSociedadTrasParticipacion u ≤ porcentaje 3625 u / 100 +
      1 := by
  simp only [impuestoSociedadTrasParticipacion, utilidadTrasParticipacion,
    deduccionPorParticipacion, CodigoTrabajo.participacionTotal, porcentaje, tarifaSociedades,
    Centavos]
  omega

/-- Una utilidad de US$ 100.000: US$ 15.000 a los trabajadores y US$ 21.250 de impuesto. -/
example : deduccionPorParticipacion (usd 100000) = usd 15000 ∧
    impuestoSociedadTrasParticipacion (usd 100000) = usd 21250 := by decide

/-- Art. 10, numeral 9: las remuneraciones con aporte al IESS "por pagos a discapacitados o a
trabajadores que tengan cónyuge o hijos con discapacidad, dependientes suyos, se deducirán con el
150% adicional." Total deducible: lo pagado más el 150 %. -/
def deduccionConDiscapacidad (remuneraciones : Nat) : Nat :=
  remuneraciones + porcentaje 150 remuneraciones

example : deduccionConDiscapacidad (usd 10000) = usd 25000 := by decide

/-! ## Art. 10, numeral 9.1: nuevas plazas para mujeres -/

/-- Art. 10, numeral 9.1: deducción adicional según el tiempo de permanencia, "6 meses
consecutivos durante el respectivo ejercicio 100% adicional 7 meses consecutivos durante el
respectivo ejercicio 120% adicional 8 meses consecutivos durante el respectivo ejercicio 130%
adicional 10 meses consecutivos durante el respectivo ejercicio 140% adicional". La tabla no
tiene fila para nueve meses; se aplica la de ocho (I-308). -/
def adicionalPorPlazaDeMujer (mesesConsecutivos : Nat) : Nat :=
  if 10 ≤ mesesConsecutivos then 140
  else if 8 ≤ mesesConsecutivos then 130
  else if 7 ≤ mesesConsecutivos then 120
  else if 6 ≤ mesesConsecutivos then 100
  else 0

/-- Art. 10, numeral 9.1: "será deducible hasta un ciento cuarenta por ciento (140%) adicional". -/
theorem adicional_mujeres_le_140 (m : Nat) : adicionalPorPlazaDeMujer m ≤ 140 := by
  simp only [adicionalPorPlazaDeMujer]
  repeat' split
  all_goals omega

/-- Más meses nunca dan menos deducción. -/
theorem adicional_mujeres_monotono {m n : Nat} (h : m ≤ n) :
    adicionalPorPlazaDeMujer m ≤ adicionalPorPlazaDeMujer n := by
  simp only [adicionalPorPlazaDeMujer]
  repeat' split
  all_goals omega

/-- Art. 10, numeral 9.1: el beneficio dura 12, 24 o 36 meses según la parte de la nómina que
ocupan las nuevas plazas: "entre el 10% y el 25%", "entre el 25.01% y el 50%" o si "superan el 50%
de la nómina total". La parte se mide en centésimas de punto porcentual (2501 es 25,01 %). Por
debajo del 10 % el texto no da plazo (I-309). -/
def mesesDeBeneficioPorMujeres (centesimasDePunto : Nat) : Nat :=
  if 5000 < centesimasDePunto then 36
  else if 2501 ≤ centesimasDePunto then 24
  else if 1000 ≤ centesimasDePunto then 12
  else 0

/-- El beneficio nunca pasa de tres ejercicios fiscales. -/
theorem beneficio_mujeres_le_36 (p : Nat) : mesesDeBeneficioPorMujeres p ≤ 36 := by
  simp only [mesesDeBeneficioPorMujeres]
  repeat' split
  all_goals omega

example : mesesDeBeneficioPorMujeres 2500 = 12 := by decide
example : mesesDeBeneficioPorMujeres 5000 = 24 := by decide
example : mesesDeBeneficioPorMujeres 5001 = 36 := by decide

/-! ## Art. 10, numeral 11: cuentas incobrables -/

/-- Art. 10, numeral 11: las provisiones para créditos incobrables se deducen "a razón del 1%
anual sobre los créditos comerciales concedidos en dicho ejercicio y que se encuentren pendientes
de recaudación al cierre del mismo, sin que la provisión acumulada pueda exceder del 10% de la
cartera total." Provisión deducible del año, dada la provisión que ya se acumuló. -/
def provisionIncobrablesDeducible (creditosDelEjercicioPendientes provisionAcumulada
    carteraTotal : Nat) : Nat :=
  min (porcentaje 1 creditosDelEjercicioPendientes) (porcentaje 10 carteraTotal - provisionAcumulada)

/-- Con lo deducido, la provisión acumulada no pasa del 10 % de la cartera, si antes no pasaba. -/
theorem provision_no_pasa_del_10 (c a t : Nat) (h : a ≤ porcentaje 10 t) :
    a + provisionIncobrablesDeducible c a t ≤ porcentaje 10 t := by
  simp only [provisionIncobrablesDeducible]
  omega

example : provisionIncobrablesDeducible (usd 50000) (usd 9800) (usd 100000) = usd 200 := by
  decide

end LeyesEcuador.RegimenTributario
