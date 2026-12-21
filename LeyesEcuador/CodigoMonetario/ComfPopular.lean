import LeyesEcuador.CodigoMonetario.ComfLimitesCredito
import LeyesEcuador.CodigoMonetario.ComfSolvencia

/-!
# Cooperativas, mutualistas y cajas (Código Orgánico Monetario y Financiero, Arts. 445, 446, 448, 453, 458, 463, 464, 465, 468 y 472)

Autor: Daniel Sánchez

Con quién puede trabajar una cooperativa cerrada, cuánto capital puede devolver a los
socios que se retiran, cuánto puede tener un socio de una mutualista, cómo se forma su
reserva, cuánto invierte en proyectos de vivienda y qué hace falta para crear una caja
central.

Los montos van en centavos y las participaciones en puntos básicos (1 % = 100). Los
auditores (Art. 455) están en `ComfPrudencia.lean`, las prohibiciones (Arts. 440 y 457)
en `ComfProhibiciones.lean` y la remoción (Art. 441) en `ComfPrivadas.lean`.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Arts. 445, 446 y 448: cooperativas de ahorro y crédito -/

/-- Clases de cooperativa de ahorro y crédito. -/
inductive ClaseDeCooperativa where
  | abierta
  /-- Art. 445: "aquellas cuyos socios tienen un vínculo común que los une como profesión, relación
  laboral, gremial o familiar". -/
  | cerrada
  deriving Repr, DecidableEq

/-- Art. 445: hacen intermediación con sus socios y, "previa autorización de la Superintendencia de
Economía Popular y Solidaria, con clientes o terceros". Las cerradas "no podrán realizar ningún tipo de
actividad de intermediación financiera con clientes o terceros". -/
def puedeIntermediarCon (c : ClaseDeCooperativa) (esSocio autorizadaParaTerceros : Bool) : Bool :=
  esSocio || (c == .abierta && autorizadaParaTerceros)

/-- Art. 445: si una cerrada trabaja con terceros, la Superintendencia "podrá disponer su conversión en
Cooperativa de Ahorro y Crédito abierta". -/
def puedeOrdenarseConversion (c : ClaseDeCooperativa) (operaConTerceros : Bool) : Bool :=
  c == .cerrada && operaConTerceros

example : puedeIntermediarCon .cerrada false true = false ∧
    puedeOrdenarseConversion .cerrada true = true := by decide

/-- Art. 446: una cooperativa, "con excepción de las que pertenezcan al segmento 1, podrá tener múltiples
actividades no financieras siempre y cuando estén vinculadas al desarrollo territorial, mantengan
contabilidades separadas para cada actividad no financiera y que se ejecuten con fondos distintos de los
depósitos de los socios". -/
def actividadNoFinancieraPermitida (segmento1 desarrolloTerritorial contabilidadSeparada
    usaDepositos : Bool) : Bool :=
  !segmento1 && desarrolloTerritorial && contabilidadSeparada && !usaDepositos

/-- Al pasar el umbral del Art. 447 la cooperativa pierde esa facultad. -/
example :
    actividadNoFinancieraPermitida (enSegmento1 umbralSegmento1 (usd 90000000)) true true false = false ∧
      actividadNoFinancieraPermitida (enSegmento1 umbralSegmento1 (usd 70000000)) true true false = true := by
  decide

/-- Forma de aumentar el capital de una cooperativa. -/
inductive FormaDeCapitalizar where
  | aporteDeNuevoSocio
  | resolucionDeLaAsamblea
  deriving Repr, DecidableEq

/-- Art. 448: "si la capitalización involucra la transferencia de ahorros o depósitos, requerirá de la
autorización escrita del socio". La resolución de la asamblea no la suple. -/
def capitalizacionPerfecta (_f : FormaDeCapitalizar) (transfiereAhorros autorizacionEscrita : Bool) :
    Bool :=
  !transfiereAhorros || autorizacionEscrita

example : capitalizacionPerfecta .resolucionDeLaAsamblea true false = false := by decide

/-! ## Art. 453: redención de certificados -/

/-- Por qué se devuelve el capital de un socio. -/
inductive MotivoDeRedencion where
  | retiro
  /-- Art. 453: la compensación "con deudas a la cooperativa será permitida solo en caso de retiro del socio,
  siempre dentro del límite del 5%". -/
  | compensacionPorRetiro
  | fallecimiento
  deriving Repr, DecidableEq

/-- Art. 453: "En caso de fallecimiento del socio, la redención del capital será total y no se computará
dentro del 5%". -/
def cuentaParaElCinco : MotivoDeRedencion → Bool
  | .fallecimiento => false
  | _ => true

/-- Suma de las redenciones del año que cuentan para el tope. -/
def redencionesComputables (rs : List (MotivoDeRedencion × Nat)) : Nat :=
  ((rs.filter (fun r => cuentaParaElCinco r.1)).map (·.2)).sum

/-- Art. 453: una cooperativa del segmento 1 no puede redimir "por sumas que excedan en su totalidad el 5% del
capital social de la cooperativa, calculado al cierre del ejercicio económico anterior". Tampoco "si de ello
resultare infracción a la normativa referente al patrimonio técnico y relación de solvencia o si la
cooperativa se encontrare sujeta a programas de supervisión intensiva". El 5 % es de todo el año (I-1458) y el
segundo límite alcanza también a los fallecimientos (I-1459). -/
def redencionesPermitidas (capitalCierreAnterior : Nat) (rs : List (MotivoDeRedencion × Nat))
    (cumpleSolvenciaDespues enSupervisionIntensiva : Bool) : Bool :=
  decide (redencionesComputables rs * 100 ≤ capitalCierreAnterior * 5) &&
    cumpleSolvenciaDespues && !enSupervisionIntensiva

/-- Capital de US$ 10 millones: caben US$ 500.000 de retiros, y aparte lo de los fallecidos. -/
example : redencionesPermitidas (usd 10000000)
    [(.retiro, usd 400000), (.compensacionPorRetiro, usd 100000), (.fallecimiento, usd 60000)] true false =
      true := by decide

example : redencionesPermitidas (usd 10000000)
    [(.retiro, usd 400000), (.compensacionPorRetiro, usd 100001)] true false = false := by decide

/-- Una devolución por fallecimiento nunca usa el cupo de los demás. -/
theorem fallecimiento_no_consume_cupo (m : Nat) (rs : List (MotivoDeRedencion × Nat)) :
    redencionesComputables ((.fallecimiento, m) :: rs) = redencionesComputables rs := by
  simp [redencionesComputables, cuentaParaElCinco]

/-! ## Art. 458: cajas y bancos comunales -/

/-- Operación de una caja o banco comunal. -/
inductive OperacionComunal where
  | recibirAhorro
  | darCredito
  deriving Repr, DecidableEq

/-- Art. 458: se forman con ahorros de sus socios, "sin que puedan captar fondos de terceros. Podrán otorgar
créditos únicamente a sus socios". -/
def operacionComunalPermitida (_o : OperacionComunal) (esSocio : Bool) : Bool := esSocio

/-- Una caja comunal trabaja solo con socios, como una cooperativa cerrada. -/
theorem caja_como_cooperativa_cerrada (o : OperacionComunal) (s a : Bool) :
    operacionComunalPermitida o s = puedeIntermediarCon .cerrada s a := by
  cases s <;> cases a <;> rfl

/-! ## Arts. 463 y 464: mutualistas -/

/-- Art. 463: los certificados dan "derecho a voz y a un voto, independientemente del número de certificados de
aportación que cada uno pague". Votos de un socio según sus certificados. -/
def votosEnMutualista (certificados : Nat) : Nat := if certificados = 0 then 0 else 1

/-- El que más tiene vota igual que el que menos. -/
theorem un_socio_un_voto {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    votosEnMutualista a = votosEnMutualista b := by
  simp [votosEnMutualista, Nat.ne_of_gt ha, Nat.ne_of_gt hb]

/-- Art. 463: "Ninguna persona natural o jurídica podrá poseer en certificados de aportación, directa o
indirectamente, más del 6% del capital de la entidad." -/
def participacionEnMutualistaValida (directaPb indirectaPb : Nat) : Bool :=
  decide (directaPb + indirectaPb ≤ 600)

/-- Con ese tope, una mutualista necesita al menos diecisiete socios para completar su capital. -/
theorem diecisiete_socios_minimo (participaciones : List Nat)
    (htope : ∀ p ∈ participaciones, p ≤ 600) (htotal : participaciones.sum = 10000) :
    17 ≤ participaciones.length := by
  have h : ∀ l : List Nat, (∀ p ∈ l, p ≤ 600) → l.sum ≤ 600 * l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro hl
      have h1 := hl a (List.mem_cons_self ..)
      have h2 := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      simp only [List.sum_cons, List.length_cons]
      omega
  have := h participaciones htope
  omega

/-- Art. 464: el patrimonio de una mutualista "no podrá ser inferior a USD 1800.000,00 un millón ochocientos mil
dólares de los Estados Unidos de América". Lo forman el capital social, la reserva legal irrepartible y otras
reservas. -/
def patrimonioDeMutualistaSuficiente (capital reservaLegal otrasReservas : Nat) : Bool :=
  decide (usd 1800000 ≤ capital + reservaLegal + otrasReservas)

example : patrimonioDeMutualistaSuficiente (usd 1000000) (usd 700000) (usd 100000) = true := by decide

/-- Art. 464: "Para formar su reserva legal irrepartible, las mutualistas destinarán, por lo menos, el 10% de sus
utilidades anuales, hasta alcanzar un monto igual al 100% del capital social." Aporte mínimo del año: si falta
menos que el 10 %, basta lo que falta, como en el Art. 168 (I-1410). -/
def aporteReservaMutualista (utilidad reserva capital : Nat) : Nat :=
  min (porcentaje 10 utilidad) (capital - reserva)

/-- La reserva nunca se obliga a pasar del capital. -/
theorem reserva_mutualista_hasta_el_capital (u : Nat) {r c : Nat} (h : r ≤ c) :
    r + aporteReservaMutualista u r c ≤ c := by
  have : aporteReservaMutualista u r c ≤ c - r := Nat.min_le_right _ _
  omega

/-- La mutualista sigue aportando cuando un banco ya completó su reserva: un banco se detiene en el 50 %. -/
example : aporteReservaMutualista (usd 100000) (usd 600000) (usd 1000000) = usd 10000 ∧
    aporteMinimoReservaLegal (usd 100000) (usd 600000) (usd 1000000) = 0 := by decide

/-- Art. 464: en las mutualistas existentes las utilidades "se distribuirán proporcionalmente entre los socios y la
reserva legal irrepartible acumulada, a prorrata de su participación en el patrimonio". Parte de los socios y
parte de la reserva, en ese orden. -/
def repartoEntreSociosYReserva (utilidad capital reserva : Nat) : List Nat :=
  repartir utilidad [capital, reserva]

/-- Art. 464: "Las mutualistas existentes incrementarán la reserva legal irrepartible con el 10% de las utilidades
anuales, en la parte correspondiente a sus socios, solo cuando la misma sea inferior al 100% de su capital social,
y hasta alcanzar ese nivel." Se calcula sobre la parte de los socios y después de sumar la parte de la reserva
(I-1460). -/
def descuentoALosSocios (parteDeSocios parteDeReserva reserva capital : Nat) : Nat :=
  aporteReservaMutualista parteDeSocios (reserva + parteDeReserva) capital

/-- Utilidad de US$ 100.000, capital de US$ 3 millones y reserva de US$ 1 millón: US$ 75.000 para los socios, de los
que US$ 7.500 van también a la reserva. -/
example : repartoEntreSociosYReserva (usd 100000) (usd 3000000) (usd 1000000) = [usd 75000, usd 25000] ∧
    descuentoALosSocios (usd 75000) (usd 25000) (usd 1000000) (usd 3000000) = usd 7500 := by decide

/-- El reparto no entrega más que la utilidad. -/
theorem reparto_mutualista_acotado (u c r : Nat) : (repartoEntreSociosYReserva u c r).sum ≤ u :=
  repartir_sum_le u [c, r]

/-! ## Art. 465: proyectos de vivienda -/

/-- Art. 465: las inversiones propias en proyectos "no podrán exceder del 100% de su patrimonio técnico. En ningún
caso un solo proyecto de inversión podrá tener el 100% del cupo asignado. El total del cupo deberá estar
distribuido en varias inversiones." -/
def inversionEnProyectosPermitida (patrimonioTecnico : Nat) (proyectos : List Nat) : Bool :=
  decide (proyectos.sum ≤ patrimonioTecnico) && proyectos.all (fun p => decide (p < patrimonioTecnico))

example : inversionEnProyectosPermitida 1000 [1000] = false ∧
    inversionEnProyectosPermitida 1000 [600, 400] = true ∧
    inversionEnProyectosPermitida 1000 [600, 401] = false := by decide

/-- Usar todo el cupo exige al menos dos proyectos. -/
theorem cupo_completo_en_varios {pt : Nat} {ps : List Nat} (hpt : 0 < pt)
    (h : inversionEnProyectosPermitida pt ps = true) (hs : ps.sum = pt) : 2 ≤ ps.length := by
  match ps with
  | [] => simp at hs; omega
  | [p] =>
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    subst hs
    simp [inversionEnProyectosPermitida] at h
  | _ :: _ :: _ => simp

/-! ## Arts. 468 y 472: cajas centrales -/

/-- Art. 468: las cajas centrales "se constituyen con, por lo menos, veinte cooperativas de ahorro y crédito o
mutualistas de ahorro y crédito para la vivienda". -/
def cajaCentralConstituible (cooperativas mutualistas : Nat) : Bool :=
  decide (20 ≤ cooperativas + mutualistas)

example : cajaCentralConstituible 17 3 = true ∧ cajaCentralConstituible 19 0 = false := by decide

/-- Art. 472: a las cajas centrales no les son aplicables "los cupos de crédito establecidos en el artículo 450, ni
los criterios de vinculación". Cupo que se aplica según el prestamista. -/
def cupoSegunPrestamista (esCajaCentral : Bool) (patrimonioTecnico totalGrupo individual : Nat) : Bool :=
  esCajaCentral || cupoCooperativaSegmento1 patrimonioTecnico totalGrupo individual

/-- Un crédito del 5 % del patrimonio técnico a una sola entidad: permitido a la caja central, no a la
cooperativa. -/
example : cupoSegunPrestamista true 1000 50 50 = true ∧ cupoSegunPrestamista false 1000 50 50 = false := by
  decide

end LeyesEcuador.CodigoMonetario
