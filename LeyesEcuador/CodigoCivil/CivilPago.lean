import LeyesEcuador.CodigoCivil.Mutuo

/-!
# Efecto de las obligaciones, pago y novación (Código Civil, Arts. 1561 a 1660)

Autor: Daniel Sánchez

> Si se deben capital e intereses, el pago se imputará primeramente a los
> intereses, salvo que el acreedor consienta expresamente que se impute al
> capital.

Los montos están en centavos y se redondean hacia abajo (I-01). Las tasas van
en centésimas de punto porcentual, como en el módulo del mutuo. Las cuotas del
Art. 1609 siguen la I-1523.

Lean prueba que la mora en dinero nunca cobra menos que el interés legal ni
cobra intereses de los intereses atrasados (Art. 1575, con el `interesSimple`
del Art. 2113), que la imputación del Art. 1611 nunca reparte más de lo pagado y
que las cuotas iguales del Art. 1609 suman la deuda.
-/

namespace LeyesEcuador.CodigoCivil.Pago

open LeyesEcuador.CodigoCivil

/-! ## Art. 1563: grado de culpa -/

/-- Para quién es útil el contrato (Art. 1563). -/
inductive Utilidad where
  /-- Art. 1563: "contratos que por su naturaleza sólo son útiles al acreedor" -/
  | soloAlAcreedor
  /-- Art. 1563: "contratos que se hacen para beneficio recíproco de las partes" -/
  | reciproca
  /-- Art. 1563: "contratos en que el deudor es el único que reporta beneficio" -/
  | soloAlDeudor
  deriving DecidableEq, Repr

/-- Grados de culpa, de la más grave a la más leve. -/
inductive Culpa where
  | lata
  | leve
  | levisima
  deriving DecidableEq, Repr

/-- Art. 1563: "El deudor no es responsable sino de la culpa lata en los contratos
que por su naturaleza sólo son útiles al acreedor; es responsable de la leve en
los contratos que se hacen para beneficio recíproco de las partes; y de la
levísima, en los contratos en que el deudor es el único que reporta beneficio."
Las estipulaciones expresas pueden cambiarlo (dato). -/
def culpaDeQueResponde : Utilidad → Culpa
  | .soloAlAcreedor => .lata
  | .reciproca => .leve
  | .soloAlDeudor => .levisima

/-! ## Arts. 1567 y 1568: mora -/

/-- Art. 1567: "El deudor está en mora". Numeral 1: no cumplió "dentro del
término estipulado"; numeral 2: dejó pasar el "cierto espacio de tiempo";
numeral 3: "cuando el deudor ha sido judicialmente reconvenido por el
acreedor." Art. 1568: "En los contratos bilaterales ninguno de los contratantes
está en mora, dejando de cumplir lo pactado, mientras el otro no lo cumple por su
parte, o no se allana a cumplirlo en la forma y tiempo debidos." -/
def enMora (vencioElTermino pasoElEspacioDeTiempo reconvenido : Bool)
    (bilateral otroCumpleOSeAllana : Bool) : Bool :=
  (vencioElTermino || pasoElEspacioDeTiempo || reconvenido) && (!bilateral || otroCumpleOSeAllana)

/-- La mora purga la mora: si el otro contratante tampoco cumple, no hay mora. -/
theorem mora_purga_la_mora (a b c : Bool) : enMora a b c true false = false := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## Art. 1570: promesa de contrato -/

/-- Art. 1570: "La promesa de celebrar un contrato no produce obligación alguna;
salvo que concurran las circunstancias siguientes". Numeral 1: "Que la promesa
conste por escrito"; numeral 2: que el contrato "no sea de los que las leyes
declaran ineficaces"; numeral 3: "Que la promesa contenga un plazo o condición
que fije la época de la celebración del contrato"; numeral 4: que solo falten "la
tradición de la cosa, o las solemnidades que las leyes prescriban." -/
def promesaObliga (porEscritoOEscrituraSiSeRequiere contratoEficaz fijaLaEpoca
    especificaElContrato : Bool) : Bool :=
  porEscritoOEscrituraSiSeRequiere && contratoEficaz && fijaLaEpoca && especificaElContrato

/-! ## Art. 1575: mora en obligaciones de dinero -/

/-- Art. 1575, numeral 1: "Se siguen debiendo los intereses convencionales, si se
ha pactado un interés superior al legal, o empiezan a deberse los intereses
legales, en el caso contrario". Tasa anual de mora; los intereses corrientes de
leyes especiales quedan fuera del modelo. -/
def tasaDeMora (convencional legal : Nat) : Nat :=
  if legal < convencional then convencional else legal

theorem mora_al_menos_legal (c l : Nat) : l ≤ tasaDeMora c l := by
  unfold tasaDeMora
  split <;> omega

/-- Art. 1575, numeral 3: "Los intereses atrasados no producen interés". La
indemnización por `anios` de mora se calcula con el interés simple del Art. 2113
sobre el capital, sin los intereses atrasados. -/
def interesesDeMora (capital _interesesAtrasados convencional legal anios : Nat) : Nat :=
  interesSimple capital (tasaDeMora convencional legal) anios

theorem atrasados_no_producen_interes (k a b c l n : Nat) :
    interesesDeMora k a c l n = interesesDeMora k b c l n := rfl

/-- US$ 10.000 al 8 % pactado con un legal del 9 %, un año de mora: US$ 900. -/
example : interesesDeMora (usd 10000) (usd 500) 800 900 1 = usd 900 := by decide

/-! ## Arts. 1586 y 1607: pagos periódicos y por partes -/

/-- Art. 1586: "En los pagos periódicos la carta de pago de tres períodos
determinados y consecutivos, hará presumir los pagos de los anteriores
períodos, siempre que hayan debido efectuarse entre los mismos acreedor y deudor." -/
def presumePagosAnteriores (periodosConsecutivosConCartaDePago : Nat)
    (mismosAcreedorYDeudor : Bool) : Bool :=
  mismosAcreedorYDeudor && decide (3 ≤ periodosConsecutivosConCartaDePago)

/-- Art. 1607: "El deudor no puede obligar al acreedor a que reciba por partes lo
que se le deba, salvo el caso de convención contraria". -/
def debeRecibir (ofrecido debido : Nat) (convencionDePagoParcial : Bool) : Bool :=
  decide (debido ≤ ofrecido) || convencionDePagoParcial

/-! ## Art. 1609: pago a plazos -/

/-- Art. 1609: "Si la obligación es de pagar a plazos, se entenderá dividido el
pago en partes iguales; a menos que en el contrato se haya determinado la parte o
cuota que haya de pagarse a cada plazo." Cuota de cada plazo menos el último, que
lleva lo que sobra (I-1523). -/
def cuota (deuda plazos : Nat) : Nat := deuda / plazos

/-- Último plazo: la cuota más los centavos que sobran. -/
def ultimaCuota (deuda plazos : Nat) : Nat := cuota deuda plazos + deuda % plazos

theorem cuotas_suman_la_deuda (d n : Nat) (h : 0 < n) :
    (n - 1) * cuota d n + ultimaCuota d n = d := by
  simp only [ultimaCuota, cuota]
  have h1 := Nat.div_add_mod d n
  have h2 : (n - 1) * (d / n) + d / n = n * (d / n) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.succ_mul]
  omega

/-- US$ 1.000 en tres plazos: 333,33, 333,33 y 333,34. -/
example : cuota (usd 1000) 3 = 33333 ∧ ultimaCuota (usd 1000) 3 = 33334 := by decide

/-! ## Arts. 1611 y 1613: imputación del pago -/

/-- Art. 1611: "Si se deben capital e intereses, el pago se imputará primeramente
a los intereses, salvo que el acreedor consienta expresamente que se impute al
capital." Devuelve lo imputado a intereses y a capital. Las reglas del organismo
regulador para ciertos segmentos quedan como dato en `alCapitalPrimero`. -/
def imputar (pago intereses capital : Nat) (alCapitalPrimero : Bool) : Nat × Nat :=
  if alCapitalPrimero then
    (min (pago - min pago capital) intereses, min pago capital)
  else
    (min pago intereses, min (pago - min pago intereses) capital)

theorem imputacion_no_excede_el_pago (p i k : Nat) (b : Bool) :
    (imputar p i k b).1 + (imputar p i k b).2 ≤ p := by
  cases b <;> simp only [imputar, Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- Mientras haya intereses, el capital no baja. -/
theorem primero_los_intereses (p i k : Nat) (h : p ≤ i) : (imputar p i k false).2 = 0 := by
  simp only [imputar, Bool.false_eq_true, ite_false]
  omega

/-- Pago de US$ 500 con US$ 200 de intereses: 200 a intereses y 300 a capital. -/
example : imputar (usd 500) (usd 200) (usd 10000) false = (usd 200, usd 300) := by decide

/-- Art. 1613: "Si ninguna de las partes ha imputado el pago, se preferirá la
deuda que al tiempo del pago estaba devengada a la que no lo estaba". -/
def prefiereDeuda (aDevengada bDevengada : Bool) : Bool := aDevengada && !bDevengada

/-! ## Art. 1628: subrogación parcial -/

/-- Art. 1628: "Si el acreedor ha sido solamente pagado en parte, podrá ejercer
sus derechos, relativamente a lo que se le quede debiendo, con preferencia al que
sólo ha pagado una parte del crédito." Reparto de lo que se obtiene de los bienes
del deudor: primero el saldo del acreedor y luego el subrogado. -/
def repartoConSubrogacionParcial (obtenido saldoDelAcreedor pagadoPorElTercero : Nat) :
    Nat × Nat :=
  (min obtenido saldoDelAcreedor, min (obtenido - min obtenido saldoDelAcreedor) pagadoPorElTercero)

example : repartoConSubrogacionParcial (usd 700) (usd 600) (usd 400) = (usd 600, usd 100) := by
  decide

/-! ## Arts. 1634 y 1635: inembargables y cesión de bienes -/

/-- Art. 1634, numeral 3: "Los libros relativos a la profesión del deudor, hasta
el valor de ochocientos dólares de los Estados Unidos de América, y a elección
del mismo deudor". El numeral 4 da el mismo tope a las máquinas e instrumentos
de enseñanza. Parte inembargable. -/
def libroOInstrumentoInembargable (valor : Nat) : Nat := min valor (usd 800)

/-- Art. 1635, numeral 3: si el deudor adquiere después otros bienes, "el
cincuenta por ciento de ellos pasará a la masa común repartible entre los
acreedores". -/
def aLaMasa (bienesNuevos : Nat) : Nat := bienesNuevos / 2

theorem el_deudor_conserva_la_mitad (b : Nat) : aLaMasa b ≤ b - aLaMasa b := by
  simp only [aLaMasa]
  omega

/-! ## Arts. 1656 y 1658: efectos de la novación -/

/-- Art. 1656: "De cualquier modo que se haga la novación, quedan por ella
extinguidos los intereses de la primera deuda, si no se expresa lo contrario." -/
def interesesQueSubsisten (interesesDeLaPrimera : Nat) (seExpresaLoContrario : Bool) : Nat :=
  if seExpresaLoContrario then interesesDeLaPrimera else 0

/-- Art. 1658: "Tampoco vale la reserva en lo que la segunda obligación tenga de
más que la primera." Monto que la prenda o hipoteca reservada sigue cubriendo. -/
def coberturaDeLaReserva (primera segunda : Nat) : Nat := min primera segunda

theorem reserva_no_crece (p s : Nat) : coberturaDeLaReserva p s ≤ p := Nat.min_le_left p s

end LeyesEcuador.CodigoCivil.Pago
