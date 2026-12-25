import LeyesEcuador.RegimenTributario.Iva

/-!
# Impuesto a los consumos especiales e impuesto a las botellas plásticas (LRTI, Arts. 82, 83, 85
e innumerados)

Autor: Daniel Sánchez

Tarifas del ICE para vehículos, cigarrillos, bebidas azucaradas y fundas plásticas; el descuento
por elementos de seguridad; los decretos que reducen tarifas; el plazo de declaración, y el
impuesto ambiental a las botellas plásticas no retornables.

Las tarifas específicas (dólares por unidad, por litro o por gramo) las ajusta el SRI cada año con
el índice de precios; aquí se usan las que trae el texto vigente. Los montos van en centavos.
-/

namespace LeyesEcuador.RegimenTributario

/-! ## Art. 82, Grupo II: vehículos -/

/-- Art. 82, Grupo II, tarifa ad valorem de los vehículos motorizados de hasta 3,5 toneladas,
según el precio de venta al público: "Vehículos motorizados cuyo precio de venta al público sea de
hasta USD 20.000 5% Camionetas, furgonetas, camiones, y vehículos de rescate cuyo precio de venta al
5% público sea de hasta USD 30.000"; después 10 %, 15 %, 20 %, 25 %, 30 % y "Vehículos motorizados
cuyo precio de venta al público sea superior a USD 70.000 35%". -/
def tarifaIceVehiculo (precioDeVenta : Nat) (esCamionetaOFurgoneta : Bool) : Nat :=
  if precioDeVenta ≤ usd 20000 then 5
  else if precioDeVenta ≤ usd 30000 then (if esCamionetaOFurgoneta then 5 else 10)
  else if precioDeVenta ≤ usd 40000 then 15
  else if precioDeVenta ≤ usd 50000 then 20
  else if precioDeVenta ≤ usd 60000 then 25
  else if precioDeVenta ≤ usd 70000 then 30
  else 35

/-- La tarifa va de 5 % a 35 %. -/
theorem tarifa_vehiculo_entre_5_y_35 (p : Nat) (c : Bool) :
    5 ≤ tarifaIceVehiculo p c ∧ tarifaIceVehiculo p c ≤ 35 := by
  simp only [tarifaIceVehiculo]
  constructor
  all_goals repeat' split
  all_goals simp only [usd] at *
  all_goals omega

/-- Un vehículo más caro nunca tiene una tarifa menor. -/
theorem tarifa_vehiculo_monotona (c : Bool) {p q : Nat} (h : p ≤ q) :
    tarifaIceVehiculo p c ≤ tarifaIceVehiculo q c := by
  simp only [tarifaIceVehiculo]
  repeat' split
  all_goals simp only [usd] at *
  all_goals omega

/-- Art. 76, numeral 5: "la base imponible será el precio de venta al público sugerido por el
fabricante o importador menos el IVA y el ICE." El precio de venta al público solo elige la tarifa;
el impuesto se calcula sobre la base.

Art. 82: a los vehículos con base de hasta US$ 40.000 "que cuenten con al menos tres de los
siguientes elementos de seguridad y con estándares de emisiones superiores a Euro 3 o sus
equivalentes, del valor resultante de aplicar las tarifas previstas, se descontará el 15%". -/
def iceVehiculo (precioDeVenta baseImponible : Nat) (esCamionetaOFurgoneta : Bool)
    (elementosDeSeguridad : Nat) (superaEuro3 : Bool) : Nat :=
  let ice := porcentaje (tarifaIceVehiculo precioDeVenta esCamionetaOFurgoneta) baseImponible
  if baseImponible ≤ usd 40000 && 3 ≤ elementosDeSeguridad && superaEuro3 then
    ice - porcentaje 15 ice
  else ice

/-- El descuento nunca sube el impuesto. -/
theorem descuento_no_sube (p b : Nat) (c : Bool) (n : Nat) (e : Bool) :
    iceVehiculo p b c n e ≤ porcentaje (tarifaIceVehiculo p c) b := by
  simp only [iceVehiculo]
  split <;> omega

/-- Un auto que se vende en US$ 25.000, con US$ 20.000 de base, paga US$ 2.000; con tres elementos
de seguridad y Euro 4, US$ 1.700. -/
example : iceVehiculo (usd 25000) (usd 20000) false 0 false = usd 2000 := by decide
example : iceVehiculo (usd 25000) (usd 20000) false 3 true = usd 1700 := by decide

/-- Hallazgo: la tarifa sube por saltos. Entre un auto de US$ 20.000 y uno de US$ 20.001 se duplica
por un dólar de diferencia en el precio. -/
theorem salto_en_20000 :
    tarifaIceVehiculo (usd 20000) false = 5 ∧ tarifaIceVehiculo (usd 20001) false = 10 := by decide

/-- Una camioneta de US$ 30.000 paga la mitad que un auto del mismo precio y la misma base. -/
example : iceVehiculo (usd 30000) (usd 24000) true 0 false * 2 =
    iceVehiculo (usd 30000) (usd 24000) false 0 false := by
  decide

/-! ## Art. 82, Grupos IV y V: tarifas específicas -/

/-- Art. 82, Grupo IV: cigarrillos, "US $ 0,16" por unidad (16 centavos). -/
def iceCigarrillos (unidades : Nat) : Nat := 16 * unidades

/-- Una cajetilla de veinte paga US$ 3,20. -/
example : iceCigarrillos 20 = 320 := by decide

/-- Art. 82, Grupo V: bebidas con más de 25 gramos de azúcar por litro pagan "USD $0.18 por 100
gramos". Si el envase no declara el azúcar, "el impuesto se calculará sobre una base de ciento
cincuenta (150) gramos de azúcar por litro de bebida". Las de 25 gramos o menos están en el Grupo
I, con tarifa ad valorem del 10 %, y aquí pagan cero de tarifa específica. Resultado en
centavos, redondeado hacia abajo (I-01). -/
def iceBebidaAzucarada (litros : Nat) (gramosPorLitroDeclarados : Option Nat) : Nat :=
  let gramos := gramosPorLitroDeclarados.getD 150
  if gramos ≤ 25 then 0 else litros * gramos * 18 / 100

/-- No declarar el azúcar cuesta como una bebida de 150 gramos por litro. -/
theorem sin_etiqueta_como_150 (l : Nat) : iceBebidaAzucarada l none = iceBebidaAzucarada l (some 150) :=
  rfl

/-- Diez litros con 100 g/l: 1.000 gramos, US$ 1,80. -/
example : iceBebidaAzucarada 10 (some 100) = 180 := by decide

/-- Art. 82, Grupo V: fundas plásticas, "USD $0.08 por fundas" (8 centavos), y "tendrán una rebaja
del cincuenta por ciento (50%) de la tarifa del ICE las fundas plásticas biodegradables y
compostables." -/
def iceFundas (fundas : Nat) (biodegradableCertificada : Bool) : Nat :=
  if biodegradableCertificada then 4 * fundas else 8 * fundas

theorem funda_biodegradable_mitad (n : Nat) : 2 * iceFundas n true = iceFundas n false := by
  simp [iceFundas]
  omega

/-! ## Innumerado tras el Art. 82: reducción por decreto -/

/-- `innumerado-tras-82-1`: "El Presidente de la República, mediante Decreto Ejecutivo, podrá en
cualquier momento reducir las tarifas del Impuesto a los Consumos Especiales". Un decreto solo vale
si no sube la tarifa de la ley; la tarifa aplicable es la menor. -/
def decretoIceValido (tarifaLey tarifaDecreto : Nat) : Bool := decide (tarifaDecreto ≤ tarifaLey)

def tarifaIceAplicable (tarifaLey : Nat) (decreto : Option Nat) : Nat :=
  match decreto with
  | some t => min t tarifaLey
  | none => tarifaLey

theorem decreto_no_sube (l : Nat) (d : Option Nat) : tarifaIceAplicable l d ≤ l := by
  cases d with
  | none => exact Nat.le_refl _
  | some t => exact Nat.min_le_right _ _

/-! ## Arts. 83 y 85: declaración y pago -/

/-- Art. 83: "declararán el impuesto de las operaciones que realicen mensualmente dentro del mes
siguiente de realizadas. En el caso de ventas a crédito con plazo mayor a un (1) mes, se establece
un mes adicional". El Art. 85 manda pagar en los mismos plazos. -/
def mesDeDeclaracionIce (mesDeLaOperacion mesesDePlazoConcedido : Nat) : Nat :=
  if 1 < mesesDePlazoConcedido then mesDeLaOperacion + 2 else mesDeLaOperacion + 1

/-- Art. 85: "El impuesto liquidado deberá ser pagado en los mismos plazos previstos para la
presentación de la declaración." -/
def mesDePagoIce (mesDeLaOperacion mesesDePlazoConcedido : Nat) : Nat :=
  mesDeDeclaracionIce mesDeLaOperacion mesesDePlazoConcedido

/-- Hallazgo: con un crédito de un mes exacto, el IVA puede declararse en el mes subsiguiente
(Art. 67, "un mes o más") y el ICE no (Art. 83, "mayor a un (1) mes"). -/
theorem iva_e_ice_difieren_con_un_mes (m : Nat) :
    mesDeDeclaracionIva m 1 = m + 2 ∧ mesDeDeclaracionIce m 1 = m + 1 := by
  simp [mesDeDeclaracionIva, mesDeDeclaracionIce]

/-- Con cualquier otro plazo coinciden. -/
theorem iva_e_ice_coinciden (m p : Nat) (h : p ≠ 1) :
    mesDeDeclaracionIva m p = mesDeDeclaracionIce m p := by
  simp only [mesDeDeclaracionIva, mesDeDeclaracionIce]
  split <;> split <;> omega

/-! ## Innumerados tras el Art. 89: botellas plásticas no retornables -/

/-- `innumerado-tras-89-4`: "Por cada botella plástica gravada con este impuesto, se aplicará la
tarifa de hasta dos centavos de dólar de los Estados Unidos de América del Norte (0,02 USD)". El
SRI fija la tarifa de cada caso; aquí es un dato, y una tarifa mayor no vale. -/
def tarifaBotellaValida (centavosPorBotella : Nat) : Bool := decide (centavosPorBotella ≤ 2)

/-- `innumerado-tras-89-7`: "Se encuentra exento del pago de este impuesto el embotellamiento de
productos lácteos y medicamentos en botellas de plástico no retornables." -/
inductive ContenidoBotella where
  | lacteo
  | medicamento
  | otraBebida
  deriving Repr, DecidableEq

/-- `innumerado-tras-89-8`: "el contribuyente multiplicará el número de unidades embotelladas o
importadas por la correspondiente tarifa." Con la exención del `innumerado-tras-89-7`. -/
def impuestoBotellas (contenido : ContenidoBotella) (unidades centavosPorBotella : Nat) : Nat :=
  match contenido with
  | .otraBebida => unidades * centavosPorBotella
  | _ => 0

/-- Con una tarifa válida, nunca más de dos centavos por botella. -/
theorem botellas_le_dos_centavos (c : ContenidoBotella) (u t : Nat)
    (h : tarifaBotellaValida t = true) : impuestoBotellas c u t ≤ 2 * u := by
  simp only [tarifaBotellaValida, decide_eq_true_eq] at h
  cases c <;> simp only [impuestoBotellas]
  all_goals (try exact Nat.zero_le _)
  rw [Nat.mul_comm 2 u]
  exact Nat.mul_le_mul_left u h

example : impuestoBotellas .otraBebida 10000 2 = usd 200 := by decide
example : impuestoBotellas .lacteo 10000 2 = 0 := by decide

/-- `innumerado-tras-89-8`: las operaciones se declaran "dentro del mes subsiguiente al que las
efectuó". -/
def mesDeDeclaracionBotellas (mesDeLaOperacion : Nat) : Nat := mesDeLaOperacion + 2

end LeyesEcuador.RegimenTributario
