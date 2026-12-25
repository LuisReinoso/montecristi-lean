import LeyesEcuador.CodigoTributario.PlazosTributarios

/-!
# Imputación del pago y facilidades de pago (Código Tributario, Arts. 47, 48, 153, 155 y 156)

Autor: Daniel Sánchez

Un pago parcial se imputa primero a intereses, luego al tributo y al final a
multas (Art. 47); entre varias obligaciones del mismo tributo, primero a la más
antigua no prescrita (Art. 48). Las facilidades de pago dan hasta 24 meses, con
una primera cuota del 20 % (Art. 153); para impugnar su negativa se consigna el
20 % del saldo (Art. 155); y la facilidad termina si una cuota vencida no se
paga en 20 días, ampliables por otros 20 (Art. 156).

Los porcentajes se redondean hacia abajo al centavo (I-01), salvo la primera
cuota y la consignación, que son mínimos y se redondean hacia arriba (I-409).
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Art. 47: orden de imputación -/

/-- Lo que se adeuda de una obligación, en centavos. -/
structure Deuda where
  intereses : Nat
  tributo : Nat
  multas : Nat
  deriving Repr, DecidableEq

/-- Total adeudado. -/
def Deuda.total (d : Deuda) : Nat := d.intereses + d.tributo + d.multas

/-- Art. 47: "Cuando el crédito a favor del sujeto activo del tributo comprenda
también intereses y multas, los pagos parciales se imputarán en el siguiente
orden: primero a intereses; luego al tributo; y, por último a multas."

Lo que queda adeudado después de pagar `pago`. -/
def imputar (pago : Nat) (d : Deuda) : Deuda :=
  let aIntereses := min pago d.intereses
  let resto := pago - aIntereses
  let aTributo := min resto d.tributo
  let aMultas := min (resto - aTributo) d.multas
  { intereses := d.intereses - aIntereses
    tributo := d.tributo - aTributo
    multas := d.multas - aMultas }

/-- Lo pagado reduce la deuda exactamente en lo pagado, mientras no exceda el
total. -/
theorem imputar_reduce (p : Nat) (d : Deuda) (h : p ≤ d.total) :
    (imputar p d).total + p = d.total := by
  simp only [imputar, Deuda.total] at *
  omega

/-- Mientras quede tributo por pagar, las multas no se tocan. -/
theorem multas_al_final (p : Nat) (d : Deuda) (h : (imputar p d).tributo > 0) :
    (imputar p d).multas = d.multas := by
  simp only [imputar] at *
  omega

/-- Mientras queden intereses, el tributo no se toca. -/
theorem intereses_primero (p : Nat) (d : Deuda) (h : (imputar p d).intereses > 0) :
    (imputar p d).tributo = d.tributo := by
  simp only [imputar] at *
  omega

/-- Pagar todo deja la deuda en cero. -/
theorem pagar_todo (d : Deuda) : (imputar d.total d).total = 0 := by
  simp only [imputar, Deuda.total]
  omega

/-- Con US$ 300 de intereses, US$ 1.000 de tributo y US$ 200 de multas, un pago
de US$ 800 cubre los intereses y US$ 500 del tributo. -/
example : imputar (usd 800) ⟨usd 300, usd 1000, usd 200⟩ = ⟨0, usd 500, usd 200⟩ := by decide

/-! ## Art. 48: varias obligaciones -/

/-- Art. 48: "Cuando el contribuyente o responsable deba al sujeto activo
varias obligaciones de un mismo tributo, el pago se imputará primero a la
obligación más antigua que no hubiere prescrito, de acuerdo a la regla del
artículo anterior."

Las obligaciones van de la más antigua a la más reciente; las prescritas
quedan como están. -/
def imputarVarias : Nat → List (Deuda × Bool) → List (Deuda × Bool)
  | _, [] => []
  | pago, (d, prescrita) :: resto =>
    if prescrita then (d, prescrita) :: imputarVarias pago resto
    else (imputar pago d, prescrita) :: imputarVarias (pago - min pago d.total) resto

/-- Una obligación prescrita no recibe nada del pago. -/
example : imputarVarias (usd 100) [(⟨0, usd 50, 0⟩, true), (⟨0, usd 80, 0⟩, false)] =
    [(⟨0, usd 50, 0⟩, true), (⟨0, 0, 0⟩, false)] := by decide

/-- La más antigua se paga primero: US$ 100 contra dos obligaciones de US$ 80
dejan la segunda en US$ 60. -/
example : imputarVarias (usd 100) [(⟨0, usd 80, 0⟩, false), (⟨0, usd 80, 0⟩, false)] =
    [(⟨0, 0, 0⟩, false), (⟨0, usd 60, 0⟩, false)] := by decide

/-! ## Art. 153: plazos y primera cuota -/

/-- Art. 153: "concederá el plazo de hasta 24 meses para el pago de los
dividendos periódicos que señale; en todos los casos la primera cuota que se
debe pagar será igual al 20% de la obligación tributaria." -/
def mesesMaximosDeFacilidad : Nat := 24

/-- Primera cuota: el 20 % de la obligación, redondeado hacia arriba al
centavo (I-409). -/
def primeraCuota (obligacion : Nat) : Nat := (obligacion * 20 + 99) / 100

/-- Una facilidad pedida por `meses` meses con una primera cuota de `cuota` se
puede conceder. -/
def facilidadAdmisible (obligacion meses cuota : Nat) : Bool :=
  decide (meses ≤ mesesMaximosDeFacilidad) && decide (primeraCuota obligacion ≤ cuota)

/-- La primera cuota nunca es menor que el 20 % exacto. -/
theorem primera_cuota_cubre (o : Nat) : o * 20 ≤ primeraCuota o * 100 := by
  simp only [primeraCuota]
  omega

/-- Art. 153: "podrá conceder una segunda facilidad de pago sobre la misma
obligación tributaria por una sola vez". Facilidades que se pueden conceder
sobre una obligación: la primera y una segunda. -/
def facilidadesPosibles : Nat := 2

/-- Se puede conceder una facilidad más cuando ya se concedieron `n`. La segunda
solo cabe, según el Art. 153, "En caso de incumplimiento de la facilidad de pago
otorgada" y con "garantía suficiente que respalde el pago del saldo". -/
def puedeConcederseOtra (n : Nat) (incumplioLaPrimera garantiaSuficiente : Bool) : Bool :=
  decide (n < facilidadesPosibles) && (decide (n = 0) || (incumplioLaPrimera && garantiaSuficiente))

example : puedeConcederseOtra 1 true true = true := by decide

example : puedeConcederseOtra 1 true false = false := by decide

example : puedeConcederseOtra 2 true true = false := by decide

/-- Una deuda de US$ 12.345,67 exige una primera cuota de US$ 2.469,14. -/
example : primeraCuota 1234567 = 246914 := by decide

/-! ## Art. 155: consignación para impugnar la negativa -/

/-- Art. 155: "Para impugnar la negativa expresa o tácita de facilidades para
el pago, deberá consignarse el 20% del saldo de la obligación y presentar la
garantía prevista en el inciso segundo del artículo 153." -/
def consignacionParaImpugnar (saldo : Nat) : Nat := primeraCuota saldo

/-! ## Art. 156: terminación por mora -/

/-- Art. 156: "por el incumplimiento del pago de cualquiera de los dividendos
en mora, y no lo hiciere en el plazo de veinte días, contados desde la fecha de
vencimiento de la respectiva cuota, se tendrá por terminada la concesión de
facilidades".

Art. 156: "podrá ser ampliado por la Administración Tributaria hasta por
veinte días adicionales, de oficio o a solicitud del sujeto pasivo."

`ampliacion` son los días adicionales concedidos; cuentan hasta veinte. -/
def diasParaPonerseAlDia (ampliacion : Nat) : Nat := 20 + min ampliacion 20

/-- La facilidad sigue vigente si la cuota vencida se paga el día `pago`. -/
def facilidadVigente (feriados : List Fecha) (vencimientoCuota pago : Fecha) (ampliacion : Nat) :
    Bool :=
  pago.noDespues (vencimientoEnDias feriados vencimientoCuota (diasParaPonerseAlDia ampliacion))

/-- Nunca hay más de cuarenta días para ponerse al día. -/
theorem a_lo_sumo_cuarenta (a : Nat) : diasParaPonerseAlDia a ≤ 40 := by
  simp only [diasParaPonerseAlDia]
  omega

set_option maxRecDepth 4000

/-- Una cuota vencida el lunes 2 de noviembre de 2026 se puede pagar hasta el
lunes 30 (vigésimo día hábil); el 1 de diciembre la facilidad ya terminó. -/
example : facilidadVigente [] ⟨2026, 11, 2⟩ ⟨2026, 11, 30⟩ 0 = true := by decide

example : facilidadVigente [] ⟨2026, 11, 2⟩ ⟨2026, 12, 1⟩ 0 = false := by decide

end LeyesEcuador.CodigoTributario
