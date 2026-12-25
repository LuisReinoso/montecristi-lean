import LeyesEcuador.CodigoTributario.PlazosTributarios

/-!
# Interés por mora, recargo y remisión (Código Tributario, Arts. 21, 22, 49.1 y 90)

Autor: Daniel Sánchez

La obligación que no se paga a tiempo causa interés desde que es exigible
(Art. 21). La tasa la fija el Banco Central del Ecuador cada trimestre, así que
el modelo la recibe como dato: una tasa anual por cada mes de mora, en
centésimas de punto porcentual (10,50 % se escribe 1050). Cuando la
administración determina la obligación, la tasa sube a 1,3 veces (Art. 21) y la
obligación lleva un recargo del 20 % (Art. 90). Quien paga todo en siete días
desde la notificación del acto determinativo obtiene la remisión del 75 % de
intereses y multas, sin recargo (Art. 49.1).

Cuando es el fisco el que debe, por un pago en exceso, el interés corre a la
misma tasa activa (Art. 22). La Ley Orgánica de Integridad Pública lo había
bajado a la mitad; la sentencia 52-25-IN/25 la dejó sin vigencia y volvió a
regir el texto anterior.

El interés es simple: cada mes se calcula sobre el capital adeudado, sin
capitalizar los intereses anteriores, y se redondea hacia abajo una sola vez
sobre el total (I-01, I-404). Cada mes de mora empieza el día equivalente al
de la exigibilidad (I-404).
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Art. 21: meses de mora -/

/-- Art. 21: "Este interés se calculará de acuerdo con las tasas de interés
aplicables a cada período trimestral que dure la mora por cada mes de retraso
sin lugar a liquidaciones diarias; la fracción de mes se liquidará como mes
completo."

Meses de mora entre la exigibilidad y el pago: cuenta cada mes iniciado. El
mes `k` empieza el día equivalente al de la exigibilidad, `k - 1` meses
después (I-404). -/
def mesesDeMora (exigibilidad pago : Fecha) : Nat :=
  let tope := (pago.anio + 1 - exigibilidad.anio) * 12
  ((List.range tope).filter fun k => (sumarMeses exigibilidad k).noDespues pago).length

/-- Pagar el 15 de mayo una obligación exigible desde el 1 de marzo son tres
meses de mora: marzo, abril y la fracción de mayo. -/
example : mesesDeMora ⟨2026, 3, 1⟩ ⟨2026, 5, 15⟩ = 3 := by decide

/-- Pagar el mismo día en que la obligación se hizo exigible ya es un mes. -/
example : mesesDeMora ⟨2026, 3, 1⟩ ⟨2026, 3, 1⟩ = 1 := by decide

/-- Pagar antes de la exigibilidad no causa mora. -/
example : mesesDeMora ⟨2026, 3, 1⟩ ⟨2026, 2, 27⟩ = 0 := by decide

/-- Pagar el 1 de mayo, día en que empieza el tercer mes, ya cuenta tres
meses. -/
example : mesesDeMora ⟨2026, 3, 1⟩ ⟨2026, 5, 1⟩ = 3 := by decide

/-! ## Art. 21: interés -/

/-- Art. 21: "La obligación tributaria que no fuera satisfecha en el tiempo
que la ley establece, causará a favor del respectivo sujeto activo y sin
necesidad de resolución administrativa alguna, el interés anual equivalente a
la tasa activa referencial para noventa días establecida por el Banco Central
del Ecuador, desde la fecha de su exigibilidad hasta la de su extinción."

`tasas` trae la tasa anual de cada mes de mora, en centésimas de punto
porcentual. Cada mes cuenta un doceavo de la tasa anual. -/
def interesDeMora (capital : Centavos) (tasas : List Nat) : Centavos :=
  capital * tasas.sum / 120000

/-- Art. 21: "En el caso de obligaciones tributarias establecidas luego del
ejercicio de las respectivas facultades de la Administración Tributaria, el
interés anual será equivalente a 1.3 veces la tasa activa referencial para
noventa días establecida por el Banco Central del Ecuador". -/
def interesTrasDeterminacion (capital : Centavos) (tasas : List Nat) : Centavos :=
  capital * 13 * tasas.sum / 1200000

/-- Sin meses de mora no hay interés. -/
theorem sin_mora_sin_interes (c : Centavos) : interesDeMora c [] = 0 := by
  simp [interesDeMora]

/-- El interés tras una determinación nunca es menor que el ordinario. -/
theorem determinacion_cuesta_mas (c : Centavos) (t : List Nat) :
    interesDeMora c t ≤ interesTrasDeterminacion c t := by
  simp only [interesDeMora, interesTrasDeterminacion]
  have h1 : c * 13 * t.sum = 13 * (c * t.sum) := by
    rw [Nat.mul_comm c 13, Nat.mul_assoc]
  have h2 : c * t.sum / 120000 = 10 * (c * t.sum) / (10 * 120000) :=
    (Nat.mul_div_mul_left _ _ (by decide)).symm
  rw [h1, h2]
  exact Nat.div_le_div_right (by omega)

/-- Más meses de mora nunca dan menos interés. -/
theorem interes_monotono (c : Centavos) (t t' : List Nat) :
    interesDeMora c t ≤ interesDeMora c (t ++ t') := by
  simp only [interesDeMora, List.sum_append]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

/-- Con la misma tasa todos los meses, el interés es capital por tasa por
meses. -/
theorem interes_tasa_constante (c r n : Nat) :
    interesDeMora c (List.replicate n r) = c * (n * r) / 120000 := by
  simp [interesDeMora, List.sum_replicate_nat]

/-- US$ 10.000 adeudados tres meses, con la tasa en 10,50 % los dos primeros
meses y en 11,40 % el tercero, causan US$ 270 de interés. -/
example : interesDeMora (usd 10000) [1050, 1050, 1140] = 27000 := by decide

/-- La misma deuda, si la determinó la administración, causa US$ 351,00. -/
example : interesTrasDeterminacion (usd 10000) [1050, 1050, 1140] = 35100 := by decide

/-! ## Art. 22: interés a cargo del fisco -/

/-- Un mes de interés a favor del contribuyente: la tasa anual, en centésimas de
punto, y si cae en la vigencia de la Ley Orgánica de Integridad Pública (del
26-VI-2025 a la publicación de la sentencia, el 3-X-2025). -/
structure MesAFavor where
  tasa : Nat
  bajoIntegridadPublica : Bool
  deriving DecidableEq, Repr

/-- Tasa por dos, para no perder el medio punto de la mitad. -/
def MesAFavor.dobleTasa (m : MesAFavor) : Nat :=
  if m.bajoIntegridadPublica then m.tasa else 2 * m.tasa

/-- Art. 22: "Los créditos contra el sujeto activo, por el pago de tributos en
exceso o indebidamente, generarán el interés equivalente a la tasa activa
referencial para noventa días establecida por el Banco Central del Ecuador,
señalado en el artículo anterior desde la fecha en que se presentó la respectiva
solicitud de devolución del pago en exceso o del reclamo por pago indebido."

La sentencia 52-25-IN/25 rige hacia el futuro: los meses en que rigió la Ley de
Integridad Pública conservan la mitad de la tasa (I-424). -/
def interesAFavorDelContribuyente (credito : Centavos) (meses : List MesAFavor) : Centavos :=
  credito * (meses.map (·.dobleTasa)).sum / 240000

/-- Fuera de esos meses el fisco paga por lo que debe lo mismo que cobra por la
mora. -/
theorem fisco_y_contribuyente_pagan_igual (c : Centavos) (tasas : List Nat) :
    interesAFavorDelContribuyente c (tasas.map (⟨·, false⟩)) = interesDeMora c tasas := by
  have h : ((tasas.map (⟨·, false⟩ : Nat → MesAFavor)).map (·.dobleTasa)).sum
      = 2 * tasas.sum := by
    induction tasas with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, MesAFavor.dobleTasa, Bool.false_eq_true,
        ite_false] at ih ⊢
      omega
  simp only [interesAFavorDelContribuyente, interesDeMora, h]
  rw [show c * (2 * tasas.sum) = 2 * (c * tasas.sum) by
    rw [Nat.mul_left_comm], show 240000 = 2 * 120000 from rfl]
  exact Nat.mul_div_mul_left _ _ (by decide)

/-- US$ 10.000 pagados en exceso, doce meses al 9 %: US$ 900 con el texto que rige
y US$ 450 si todos los meses hubieran caído en la ley declarada inconstitucional. -/
example : interesAFavorDelContribuyente (usd 10000) (List.replicate 12 ⟨900, false⟩) = usd 900 ∧
    interesAFavorDelContribuyente (usd 10000) (List.replicate 12 ⟨900, true⟩) = usd 450 := by
  decide

/-! ## Art. 90: recargo del 20 % -/

/-- Art. 90: "La obligación tributaria así determinada causará un recargo del
20% sobre el principal, el mismo que se calculará después de realizada la
imputación de los pagos previos efectuados por el contribuyente hasta antes de
la emisión del acto de determinación." -/
def recargoPorDeterminacion (principal pagosPrevios : Nat) : Nat :=
  porcentaje 20 (principal - pagosPrevios)

/-- Lo que ya se pagó antes del acto no lleva recargo. -/
theorem recargo_sin_saldo {p q : Nat} (h : p ≤ q) : recargoPorDeterminacion p q = 0 := by
  simp [recargoPorDeterminacion, porcentaje, Nat.sub_eq_zero_of_le h]

/-- Un principal de US$ 5.000 con US$ 1.000 pagados antes lleva US$ 800 de
recargo. -/
example : recargoPorDeterminacion (usd 5000) (usd 1000) = usd 800 := by decide

/-! ## Art. 49.1: remisión del 75 % -/

/-- Lo que contiene un acto determinativo. -/
structure Determinacion where
  /-- Tributo adeudado, en centavos, ya imputados los pagos previos. -/
  tributo : Nat
  /-- Intereses, en centavos, liquidados hasta el día del pago. -/
  intereses : Nat
  /-- Multas, en centavos. -/
  multas : Nat
  deriving Repr, DecidableEq

/-- Total con el recargo del Art. 90. -/
def totalConRecargo (d : Determinacion) : Nat :=
  d.tributo + recargoPorDeterminacion d.tributo 0 + d.intereses + d.multas

/-- Art. 49.1: "Los sujetos pasivos podrán acceder a una remisión del 75% de
intereses y multas, sin que se generen recargos". Lo remitido se redondea hacia
abajo (I-01). -/
def totalConRemision (d : Determinacion) : Nat :=
  d.tributo + (d.intereses + d.multas - porcentaje 75 (d.intereses + d.multas))

/-- Art. 49.1: "siempre que realice el pago de la totalidad de la obligación
determinada dentro de los siete (7) días siguientes contados a partir de la
notificación del acto determinativo." Los siete días son hábiles (Art. 12). -/
def pagoConRemision (feriados : List Fecha) (notificacion pago : Fecha) : Bool :=
  pago.noDespues (vencimientoEnDias feriados notificacion 7)

/-- Lo que paga quien cancela todo el día `pago`. Los intereses de `d` vienen ya
liquidados hasta ese día: siguen corriendo por cada mes de retraso hasta el pago
(Art. 21) y esta función no los actualiza. -/
def totalAPagar (feriados : List Fecha) (notificacion pago : Fecha) (d : Determinacion) :
    Centavos :=
  if pagoConRemision feriados notificacion pago then totalConRemision d else totalConRecargo d

/-- Con la remisión nunca se paga más que sin ella. -/
theorem remision_conviene (d : Determinacion) : totalConRemision d ≤ totalConRecargo d := by
  simp only [totalConRemision, totalConRecargo, recargoPorDeterminacion, porcentaje]
  omega

/-- La remisión no alcanza al tributo. -/
theorem remision_no_toca_tributo (d : Determinacion) : d.tributo ≤ totalConRemision d := by
  simp only [totalConRemision, porcentaje]
  omega

/-- Un acto notificado el lunes 7 de diciembre de 2026 por US$ 10.000 de
tributo, US$ 2.000 de intereses y US$ 400 de multas: pagado el miércoles 16
(séptimo día hábil) cuesta US$ 10.600; pagado el jueves 17 cuesta US$ 14.400. -/
example : totalAPagar [] ⟨2026, 12, 7⟩ ⟨2026, 12, 16⟩ ⟨usd 10000, usd 2000, usd 400⟩ = usd 10600 := by
  decide

example : totalAPagar [] ⟨2026, 12, 7⟩ ⟨2026, 12, 17⟩ ⟨usd 10000, usd 2000, usd 400⟩ = usd 14400 := by
  decide

end LeyesEcuador.CodigoTributario
