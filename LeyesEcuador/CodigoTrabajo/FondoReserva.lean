import LeyesEcuador.CodigoTrabajo.Indemnizaciones

/-!
# Fondo de reserva (Código del Trabajo, Arts. 196 a 200)

Autor: Daniel Sánchez

Cuánto genera el fondo de reserva, cómo cuenta el tiempo de servicio, qué
pasa con un pago indebido y qué garantías lo protegen. Un año de servicio
tiene 365 días (I-02) y el año se cuenta completo (I-122).

El Art. 196 manda determinar la cantidad por cada año "de acuerdo con lo
dispuesto en el artículo 95", que no se formaliza aquí: la remuneración base
es dato. El Art. 201 (depósito en el IESS y pago mensual) queda fuera de este
lote.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 196: derecho al fondo de reserva -/

/-- Meses de remuneración que suma el fondo según los días de servicio.

Art. 196: "Todo trabajador que preste servicios por más de un año tiene
derecho a que el empleador le abone una suma equivalente a un mes de sueldo o
salario por cada año completo posterior al primero de sus servicios."

Leído al pie de la letra, el primer mes se genera al cumplir el segundo año
completo (I-122). -/
def mesesDeFondoDeReserva (diasDeServicio : Nat) : Nat := diasDeServicio / 365 - 1

/-- El fondo de reserva acumulado. -/
def fondoDeReserva (remuneracion : Centavos) (diasDeServicio : Nat) : Centavos :=
  mesesDeFondoDeReserva diasDeServicio * remuneracion

/-- Con dos años completos hay un mes de fondo. -/
example : mesesDeFondoDeReserva (2 * 365) = 1 := by decide

/-- Con menos de dos años completos no hay fondo, según la lectura literal. -/
theorem sin_fondo_bajo_dos_anios {d : Nat} (h : d < 2 * 365) :
    mesesDeFondoDeReserva d = 0 := by
  simp only [mesesDeFondoDeReserva]
  omega

/-- Más tiempo de servicio nunca baja el fondo. -/
theorem fondo_monotono (r : Centavos) {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    fondoDeReserva r d₁ ≤ fondoDeReserva r d₂ := by
  simp only [fondoDeReserva, mesesDeFondoDeReserva]
  exact Nat.mul_le_mul_right r (by omega)

/-- Con una remuneración de US$ 482 y cinco años completos, el fondo es de
cuatro meses: US$ 1.928. -/
example : fondoDeReserva (usd 482) (5 * 365) = usd 1928 := by decide

/-! ## Arts. 197 y 198: tiempo de servicio -/

/-- Art. 197: "Si el trabajador se separa o es separado antes de completar el
primer año de servicio, no tendrá derecho a este fondo de reserva; más, si
regresa a servir al mismo empleador, se sumará el tiempo de servicio anterior
al posterior, para el cómputo de que habla el artículo precedente."

Art. 198: "El cambio de persona del empleador no interrumpe el tiempo para el
cómputo de los años de servicio del trabajador." Con retorno al mismo
empleador o cambio de empleador, el tiempo se suma. -/
def fondoTrasUnirElTiempo (remuneracion : Centavos) (diasAntes diasDespues : Nat) :
    Centavos :=
  fondoDeReserva remuneracion (diasAntes + diasDespues)

/-- Quien se separa antes del primer año no tiene fondo. -/
theorem sin_fondo_antes_del_primer_anio (r : Centavos) {d : Nat} (h : d ≤ 365) :
    fondoDeReserva r d = 0 := by
  simp only [fondoDeReserva, mesesDeFondoDeReserva]
  have : d / 365 - 1 = 0 := by omega
  simp [this]

/-- Unir el tiempo nunca baja el fondo: el fondo del tiempo unido es al menos
la suma de los fondos de cada tramo. Los Arts. 197 y 198 protegen así al
trabajador de perder años por separarse y volver, o por un cambio de
empleador. -/
theorem unir_el_tiempo_no_baja_el_fondo (r : Centavos) (a b : Nat) :
    fondoDeReserva r a + fondoDeReserva r b ≤ fondoTrasUnirElTiempo r a b := by
  simp only [fondoDeReserva, fondoTrasUnirElTiempo, mesesDeFondoDeReserva]
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right r (by omega)

/-- Tres años de servicio, una separación y otros tres años dan más fondo
que cada tramo por separado: dos por tramo (cuatro en total) contra
cinco. -/
example : fondoDeReserva (usd 482) (3 * 365) + fondoDeReserva (usd 482) (3 * 365) <
    fondoTrasUnirElTiempo (usd 482) (3 * 365) (3 * 365) := by decide

/-- Art. 198: "el sucesor será solidariamente responsable con su antecesor por
el pago del fondo de reserva a que éste estuvo obligado para con el
trabajador por el tiempo que le sirvió." Lo que el trabajador puede exigir al
sucesor: el fondo del tiempo con el antecesor y el del tiempo con él. -/
def fondoExigibleAlSucesor (remuneracion : Centavos) (diasConElAntecesor diasConElSucesor : Nat) :
    Centavos :=
  fondoTrasUnirElTiempo remuneracion diasConElAntecesor diasConElSucesor

/-! ## Art. 199: pago indebido -/

/-- Art. 199: "El trabajador no podrá disponer del fondo de reserva sino en
los casos expresamente determinados en este Código. Toda transacción, pago o
entrega que quebrantare este precepto será nulo y no dará al empleador
derecho alguno para reclamar la devolución de lo pagado o entregado." Lo que
queda del fondo tras un pago: si no es un caso autorizado, el pago es nulo y
el fondo queda entero. -/
def fondoTrasUnPago (fondo pagado : Centavos) (casoAutorizado : Bool) : Centavos :=
  if casoAutorizado then fondo - pagado else fondo

/-- Lo que el empleador puede reclamar como devolución de lo pagado o
entregado: nada, en ningún caso. -/
def devolucionExigibleAlTrabajador (_pagado : Centavos) : Centavos := 0

/-- Un pago que no es un caso autorizado deja el fondo intacto. -/
theorem pago_indebido_no_toca_el_fondo (fondo pagado : Centavos) :
    fondoTrasUnPago fondo pagado false = fondo := by
  simp [fondoTrasUnPago]

/-- El empleador nunca recupera un pago indebido. -/
theorem pago_indebido_no_se_devuelve (pagado : Centavos) :
    devolucionExigibleAlTrabajador pagado = 0 := rfl

/-- Un empleador que entrega US$ 1.000 de un fondo de US$ 1.928 fuera de un
caso autorizado debe todavía el fondo completo. -/
example : fondoTrasUnPago (usd 1928) (usd 1000) false = usd 1928 := by decide

/-! ## Art. 200: garantías -/

/-- Art. 200: "El fondo de reserva no podrá ser embargado, cedido o
renunciado en todo o en parte, ni se admitirá compensación ni limitación
alguna, salvo los casos siguientes". Ningún acreedor embarga el fondo; los
dos casos son una retención y una compensación, que siguen abajo. -/
def fondoEmbargable (_ : Acreedor) : Bool := false

/-- Si el fondo se lee como remuneración (I-123), el Art. 200 no es menos
protector que el Art. 328 de la Constitución, que solo permite embargar la
remuneración para pagar pensiones por alimentos: el Código nunca permite
embargar lo que la Constitución no permite. El Art. 200 va más lejos y no
admite embargar el fondo ni siquiera por alimentos. -/
theorem fondo_no_menos_protegido_que_remuneracion (a : Acreedor)
    (h : fondoEmbargable a = true) : remuneracionEmbargable a = true := by
  simp [fondoEmbargable] at h

/-- Con pensión alimenticia la remuneración se embarga y el fondo no. -/
example : remuneracionEmbargable .pensionAlimenticia = true ∧
    fondoEmbargable .pensionAlimenticia = false := by decide

/-- Art. 200, numeral 1: "El empleador tendrá derecho a retener la suma
equivalente a las indemnizaciones que le deba el trabajador por abandono del
trabajo o por sentencia judicial en caso de delito del trabajador". Lo que
retiene, sin pasar del fondo. -/
def retencionDelEmpleador (fondo deudaPorAbandono deudaPorDelito : Centavos) : Centavos :=
  min fondo (deudaPorAbandono + deudaPorDelito)

/-- Art. 200, numeral 2: "El fondo de reserva será compensable, en la cuantía
que fije el reglamento respectivo, con los préstamos concedidos de
conformidad con el parágrafo segundo de este capítulo." La cuantía del
reglamento es dato; no se compensa más que el préstamo ni más que el
fondo. -/
def compensacionConPrestamo (fondo prestamoPendiente cuantiaDelReglamento : Centavos) :
    Centavos :=
  min fondo (min prestamoPendiente cuantiaDelReglamento)

/-- La retención no pasa del fondo. -/
theorem retencion_le_fondo (f a d : Centavos) : retencionDelEmpleador f a d ≤ f := by
  simp only [retencionDelEmpleador, Centavos]
  omega

/-- La retención no pasa de lo que el trabajador debe. -/
theorem retencion_le_deuda (f a d : Centavos) :
    retencionDelEmpleador f a d ≤ a + d := by
  simp only [retencionDelEmpleador, Centavos]
  omega

/-- Sin deudas, el empleador no retiene nada. -/
theorem sin_deuda_no_retiene (f : Centavos) : retencionDelEmpleador f 0 0 = 0 := by
  simp [retencionDelEmpleador]

/-- La compensación no pasa del fondo ni del préstamo ni de la cuantía del
reglamento. -/
theorem compensacion_acotada (f p c : Centavos) :
    compensacionConPrestamo f p c ≤ f ∧ compensacionConPrestamo f p c ≤ p ∧
      compensacionConPrestamo f p c ≤ c := by
  simp only [compensacionConPrestamo, Centavos]
  omega

/-- Un trabajador que abandona sin desahucio con US$ 482 de remuneración debe
US$ 241 (Art. 190); si tiene US$ 1.928 de fondo, el empleador retiene esa
suma. -/
example : retencionDelEmpleador (usd 1928)
    (indemnizacionAlEmpleadorPorFaltaDeDesahucio true true (usd 482)) 0 = usd 241 := by
  decide

end LeyesEcuador.CodigoTrabajo
