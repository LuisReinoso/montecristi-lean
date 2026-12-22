import LeyesEcuador.CodigoCivil.CivilHerencia
import LeyesEcuador.CodigoCivil.CivilAlimentos
import LeyesEcuador.CodigoCivil.Mutuo
import LeyesEcuador.Constitucion.Asamblea

/-!
# Partición, deudas hereditarias y beneficio de separación (Código Civil, Arts. 1341 a 1400)

Autor: Daniel Sánchez

> Las deudas hereditarias se dividen entre los herederos a prorrata de sus
> cuotas.

Los montos están en centavos y se redondean hacia abajo (I-01). Las cuotas van
en centésimas de la herencia. Los plazos de años y meses se cuentan en meses
completos (I-1505) y los de días excluyen el día inicial (I-1503).

Lean prueba que la división de las deudas del Art. 1370 es la misma que la del
beneficio de inventario del Art. 1270 (`respondePorDeudas`), que la rebaja de
legados del Art. 1392 usa la `rebajaAProrrata` del Art. 1219 y que los legados de
pensiones alimenticias se pagan como las mesadas anticipadas del Art. 359.
-/

namespace LeyesEcuador.CodigoCivil.Particion

open LeyesEcuador.CodigoCivil

/-! ## Arts. 1348, 1361, 1363 y 1364: partición -/

/-- Art. 1348: se podrá suspender la partición "si el juez, a petición de los
asignatarios a quienes corresponda más de la mitad de la masa partible, lo
ordenare así." Es la mayoría absoluta, medida en valor. -/
def puedenPedirSuspension (cuotaDeLosPeticionarios masaPartible : Nat) : Bool :=
  Constitucion.mayoriaAbsoluta cuotaDeLosPeticionarios masaPartible

example : puedenPedirSuspension 50 100 = false ∧ puedenPedirSuspension 51 100 = true := by decide

/-- Art. 1361: la acción de saneamiento entre partícipes "prescribe en cuatro
años, contados desde el día de la evicción." -/
def saneamientoPrescrito (mesesDesdeLaEviccion : Nat) : Bool := decide (48 ≤ mesesDesdeLaEviccion)

/-- Art. 1363: "El pago del saneamiento se divide entre los partícipes a prorrata
de sus cuotas. La porción del insolvente grava a todos a prorrata de sus cuotas,
incluso el que ha de ser indemnizado." Lo que paga un partícipe solvente, dada su
cuota y la suma de las cuotas de los solventes, en centésimas. -/
def parteDelSaneamiento (monto cuota cuotasSolventes : Nat) : Nat :=
  monto * cuota / cuotasSolventes

/-- Sin insolventes, tres partícipes iguales pagan un tercio cada uno, incluso el
que sufrió la evicción. -/
example : parteDelSaneamiento (usd 900) 1 3 = usd 300 := by decide

/-- Art. 1364: "La rescisión por causa de lesión se concede al que ha sido
perjudicado en más de la mitad de su cuota." -/
def rescindiblePorLesion (valorDeLaCuota valorRecibido : Nat) : Bool :=
  decide (valorDeLaCuota < 2 * (valorDeLaCuota - valorRecibido))

example : rescindiblePorLesion (usd 1000) (usd 500) = false := by decide
example : rescindiblePorLesion (usd 1000) (usd 499) = true := by decide

/-- Es la misma medida que la lesión grave del Art. 1257. -/
theorem lesion_como_la_del_art_1257 (c r : Nat) :
    rescindiblePorLesion c r = Herencia.lesionGrave c r := rfl

/-! ## Arts. 1370 y 1379: deudas hereditarias -/

/-- Art. 1370: "Así, el heredero del tercio no está obligado a pagar sino el
tercio de las deudas hereditarias. Pero el heredero beneficiario no está obligado
al pago de ninguna cuota de las deudas hereditarias, sino hasta el valor de lo
que hereda." -/
def cuotaDeLasDeudas (deudas centesimasDeCuota heredado : Nat) (beneficiario : Bool) : Nat :=
  let parte := deudas * centesimasDeCuota / 100
  if beneficiario then min parte heredado else parte

theorem como_el_beneficio_de_inventario (d c h : Nat) (b : Bool) :
    cuotaDeLasDeudas d c h b = Herencia.respondePorDeudas d c h b := rfl

/-- Art. 1379: los legatarios contribuyen "a prorrata de los valores de sus
respectivos legados; y la porción del legatario insolvente no gravará a los
otros." -/
def contribucionDelLegatario (faltante legado totalDeLegados : Nat) : Nat :=
  faltante * legado / totalDeLegados

/-! ## Art. 1377: legados de pensiones periódicas -/

/-- Art. 1377: "Los legados de pensiones periódicas se deben día por día desde
aquél en que se defieran, pero no podrán pedirse sino a la expiración de los
respectivos períodos, que se presumirán mensuales." Pensiones exigibles tras
`m` meses completos. -/
def pensionesExigibles (meses : Nat) (alimenticia : Bool) : Nat :=
  if alimenticia then Alimentos.mesadasExigibles meses else meses

/-- Art. 1377: "Sin embargo, si las pensiones fueren alimenticias, podrá exigirse
cada pago desde el principio del respectivo período". Se pagan como las mesadas
anticipadas del Art. 359 (I-1522): una más que las demás pensiones. -/
theorem alimenticia_una_mas (m : Nat) : pensionesExigibles m true = pensionesExigibles m false + 1 :=
  rfl

/-! ## Art. 1384: deudas sobre la cosa en usufructo -/

/-- Art. 1384, numeral 1: el propietario paga las deudas sobre la cosa,
"quedando obligado el usufructuario a satisfacerle los intereses corrientes de la
cantidad pagada, durante todo el tiempo que continuare el usufructo". Interés
simple sobre lo pagado; la tasa corriente es dato. -/
def interesesDelUsufructuario (pagado tasaCorriente anios : Nat) : Nat :=
  interesSimple pagado tasaCorriente anios

/-- Art. 1384, numeral 2: si paga el usufructuario, "a la expiración del usufructo
tendrá derecho a que el propietario le reintegre el capital, sin interés
alguno". -/
def reintegroAlUsufructuario (pagado : Nat) : Nat := pagado

/-! ## Arts. 1392, 1393 y 1400: legados, ejecución y beneficio de separación -/

/-- Art. 1392: "No habiendo en la sucesión lo bastante para el pago de todos los
legados, se rebajarán a prorrata." -/
def legadoRebajado (legado totalDeLegados disponible : Nat) : Nat :=
  Herencia.rebajaAProrrata legado totalDeLegados disponible

theorem legado_no_aumenta (l t d : Nat) : legadoRebajado l t d ≤ l := Herencia.rebaja_no_aumenta l t d

/-- Art. 1393: los herederos "no podrán ser demandados ni ejecutados dentro de
los ocho días siguientes al de la muerte de la persona a quien hayan
sucedido." -/
def puedenSerDemandados (diasDesdeLaMuerte : Nat) : Bool := decide (8 < diasDesdeLaMuerte)

example : puedenSerDemandados 8 = false ∧ puedenSerDemandados 9 = true := by decide

/-- Art. 1400: "Las enajenaciones de bienes del difunto hechas por el heredero
dentro de los seis meses subsiguientes a la apertura de la sucesión, y que no
hayan tenido por objeto el pago de créditos hereditarios o testamentarios, podrán
rescindirse". Meses completos desde la apertura. -/
def enajenacionRescindible (mesesDesdeLaApertura : Nat) (paraPagarCreditos : Bool) : Bool :=
  decide (mesesDesdeLaApertura < 6) && !paraPagarCreditos

end LeyesEcuador.CodigoCivil.Particion
