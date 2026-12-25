import LeyesEcuador.Constitucion.SeguridadSocial
import LeyesEcuador.LeySeguridadSocial.Jubilacion

/-!
# Pensiones del trabajo no remunerado del hogar (Ley de Seguridad Social, innumerados tras el Art. 219)

Autor: Daniel Sánchez

Los diecisiete artículos innumerados que siguen al Art. 219 (agregados por el
artículo 68 de la ley publicada en el R.O.-S. 483, 20-IV-2015) regulan la afiliación de quien realiza trabajo
no remunerado del hogar: la base de aportación según los ingresos de la unidad
económica familiar, las aportaciones mínimas, las pensiones de incapacidad
permanente, de jubilación, de viudedad y orfandad, y el subsidio para
funerales. Cada comentario nombra su innumerado por el identificador del
ledger, por ejemplo `innumerado-tras-219-2`.

Los porcentajes van en milésimas de la base de cálculo y se redondean hacia
abajo al centavo (I-01). El tramo de ingresos se compara con el salario básico sin
redondear. Las lecturas que el texto no fija son I-823 a I-825 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LeySeguridadSocial

open Constitucion

/-! ## Tramos de ingreso y base de aportación -/

/-- Los cuatro tramos de ingreso de la unidad económica familiar, literales a
a d de los innumerados. -/
inductive TramoDeIngreso where
  /-- Menos del 50 % del salario básico. -/
  | a
  /-- Del 50 % al 100 %. -/
  | b
  /-- Del 100 % al 150 %. -/
  | c
  /-- Del 150 % en adelante. -/
  | d
  deriving Repr, DecidableEq

/-- `innumerado-tras-219-2`, literales a a d: "Cuando la unidad económica
familiar obtenga ingresos inferiores al 50% del salario básico unificado";
"iguales o superiores al cincuenta (50%) e inferiores al cien (100%)"; "iguales
o superiores al cien (100%) e inferiores al ciento cincuenta (150%)"; "iguales
o superiores al ciento cincuenta (150%)". -/
def tramoDeIngreso (salarioBasico ingresosFamiliares : Centavos) : TramoDeIngreso :=
  if 2 * ingresosFamiliares < salarioBasico then .a
  else if ingresosFamiliares < salarioBasico then .b
  else if 2 * ingresosFamiliares < 3 * salarioBasico then .c
  else .d

/-- `innumerado-tras-219-2`: el aporte se realiza "sobre la base del
veinticinco por ciento (25%) del salario básico unificado" en el literal a, del
cincuenta en el b, del setenta y cinco en el c, y en el d "sobre la base del
cien por ciento (100%) o más del salario básico unificado". El modelo da la
base mínima de cada tramo (I-823). Porcentaje del salario básico. -/
def porcentajeDeLaBase : TramoDeIngreso → Nat
  | .a => 25
  | .b => 50
  | .c => 75
  | .d => 100

def baseDeAportacionHogar (salarioBasico ingresosFamiliares : Centavos) : Centavos :=
  porcentaje (porcentajeDeLaBase (tramoDeIngreso salarioBasico ingresosFamiliares)) salarioBasico

/-- Más ingresos familiares nunca bajan la base de aportación. -/
theorem base_hogar_monotona (s : Nat) {i₁ i₂ : Nat} (h : i₁ ≤ i₂) :
    porcentajeDeLaBase (tramoDeIngreso s i₁) ≤ porcentajeDeLaBase (tramoDeIngreso s i₂) := by
  simp only [tramoDeIngreso]
  by_cases h1 : 2 * i₁ < s <;> by_cases h2 : i₁ < s <;> by_cases h3 : 2 * i₁ < 3 * s <;>
    by_cases k1 : 2 * i₂ < s <;> by_cases k2 : i₂ < s <;> by_cases k3 : 2 * i₂ < 3 * s <;>
    simp [h1, h2, h3, k1, k2, k3, porcentajeDeLaBase] <;> omega

/-- Con un salario básico de US$ 482 e ingresos familiares de
US$ 300, el tramo es el b y la base, US$ 241. -/
example : tramoDeIngreso (usd 482) (usd 300) = .b ∧
    baseDeAportacionHogar (usd 482) (usd 300) = usd 241 := by decide

/-- El modelo constitucional (`domestico_no_aporta`) no pone a quien hace
trabajo doméstico no remunerado entre los aportantes: aporta el Estado. El
`innumerado-tras-219-2` le fija una base de aportación, y el
`innumerado-tras-219-4` dice que el Estado destinará un monto "para subsidiar el
porcentaje de aportación individual de las personas que realizan trabajo no
remunerado del hogar". La ley prevé un aporte individual subsidiado (I-824). -/
theorem hogar_aporta_aunque_la_constitucion_no_lo_nombre (s i : Nat) (hs : 4 ≤ s) :
    Aportante.asegurado ∉ aportantes .trabajoDomesticoNoRemunerado ∧
      0 < baseDeAportacionHogar s i := by
  refine ⟨by simp [aportantes], ?_⟩
  simp only [baseDeAportacionHogar, porcentaje, Centavos]
  have : 25 ≤ porcentajeDeLaBase (tramoDeIngreso s i) := by
    cases tramoDeIngreso s i <;> simp [porcentajeDeLaBase]
  have : s * 25 ≤ s * porcentajeDeLaBase (tramoDeIngreso s i) := Nat.mul_le_mul_left s this
  omega

/-- `innumerado-tras-219-1`: quien realiza trabajo del hogar no remunerado
debe "estar afiliadas, en alta y al corriente de pago de sus obligaciones con el
Sistema, al momento de producirse la contingencia." -/
def condicionesGeneralesHogar (afiliada enAlta alCorriente : Bool) : Bool :=
  afiliada && enAlta && alCorriente

/-- `innumerado-tras-219-3`: la base de cálculo "será el promedio de todas las
bases de aportación registradas desde el año 2003, actualizadas con la
inflación." La actualización por inflación es dato: la lista trae las bases ya
actualizadas. -/
def baseDeCalculoHogar (basesActualizadas : List Centavos) : Centavos :=
  basesActualizadas.sum / basesActualizadas.length

/-- Si todas las bases son iguales, la base de cálculo es esa base. -/
theorem base_de_calculo_constante (b n : Nat) (hn : 0 < n) :
    baseDeCalculoHogar (List.replicate n b) = b := by
  have hs : ∀ k : Nat, (List.replicate k b).sum = k * b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
  simp only [baseDeCalculoHogar, hs, List.length_replicate]
  exact Nat.mul_div_cancel_left b hn

/-! ## Aportaciones mínimas -/

/-- `innumerado-tras-219-5`: "Seis (6) aportaciones mensuales para las
personas que tengan entre 15 y 25 años de edad; Treinta y seis (36)
aportaciones mensuales para las personas que tengan entre 26 y 45 años de
edad." "Sesenta (60) aportaciones mensuales para las personas a partir de 46
años de edad." Menores de quince no tienen regla (I-825). -/
def aportacionesMinimasHogar (edad : Nat) : Option Nat :=
  if edad < 15 then none
  else if edad ≤ 25 then some 6
  else if edad ≤ 45 then some 36
  else some 60

/-- Cumple las aportaciones mínimas de su edad. -/
def cumpleMinimoHogar (edad aportaciones : Nat) : Bool :=
  match aportacionesMinimasHogar edad with
  | some m => m ≤ aportaciones
  | none => false

/-- `innumerado-tras-219-5`: además de "cumplir con las condiciones generales de
acceso", la persona debe haber realizado las aportaciones mínimas "en el momento
de la calificación de la incapacidad permanente". -/
def accedeAIncapacidadHogar (generales : Bool) (edad aportaciones : Nat) : Bool :=
  generales && cumpleMinimoHogar edad aportaciones

/-- `innumerado-tras-219-11`: para la viudedad y orfandad, "Seis (6)
aportaciones mensuales para las personas fallecidas que tengan entre 15 y 25
años de edad; Treinta y seis (36) aportaciones mensuales para las personas
fallecidas que tengan entre 26 y 45 años de edad." "Sesenta (60) aportaciones
mensuales para las personas fallecidas a partir de 46 años de edad." "En caso
de que la persona causante fuese pensionista de incapacidad permanente total o
absoluta o jubilación no se aplicarán las condiciones relativas a los períodos
mínimos de aportación." -/
def causaViudedadHogar (generales : Bool) (edadAlFallecer aportaciones : Nat)
    (eraPensionista : Bool) : Bool :=
  generales && (eraPensionista || cumpleMinimoHogar edadAlFallecer aportaciones)

/-- La viudedad pide las mismas aportaciones que la incapacidad permanente. -/
theorem viudedad_mismo_minimo (g : Bool) (e a : Nat) :
    causaViudedadHogar g e a false = accedeAIncapacidadHogar g e a := by
  simp [causaViudedadHogar, accedeAIncapacidadHogar]

/-- La pensión anterior del causante dispensa las aportaciones mínimas, no las
condiciones generales de acceso. -/
theorem pensionista_sin_minimo (e a : Nat) :
    causaViudedadHogar true e a true = true ∧ causaViudedadHogar false e a true = false := by
  simp [causaViudedadHogar]

example : aportacionesMinimasHogar 25 = some 6 ∧ aportacionesMinimasHogar 26 = some 36 ∧
    aportacionesMinimasHogar 46 = some 60 ∧ aportacionesMinimasHogar 14 = none := by decide

/-- Más edad nunca pide menos aportaciones (desde los quince años). -/
theorem minimo_hogar_monotono {e₁ e₂ m₁ m₂ : Nat} (h : e₁ ≤ e₂)
    (h₁ : aportacionesMinimasHogar e₁ = some m₁) (h₂ : aportacionesMinimasHogar e₂ = some m₂) :
    m₁ ≤ m₂ := by
  simp only [aportacionesMinimasHogar] at h₁ h₂
  repeat' split at h₁
  all_goals repeat' split at h₂
  all_goals simp_all
  all_goals omega

/-! ## Pensiones de incapacidad permanente y de muerte de la persona afiliada -/

/-- Porcentaje en milésimas y pensión mínima en dólares de cada tramo. -/
structure TablaDePension where
  milesimas : Nat
  minimoUsd : Nat
  deriving Repr, DecidableEq

/-- `innumerado-tras-219-6`: la pensión por incapacidad permanente total es,
en el literal a, "ochenta por ciento (80%) de la base de cálculo. En todo caso,
la pensión mínima será equivalente a setenta dólares (USD 70) dólares"; en el
b, "sesenta por ciento (60%) de la base de cálculo. En todo caso, la pensión
mínima será equivalente a ciento seis (USD 106) dólares"; en el c, "cincuenta y
cinco por ciento (55%) de la base de cálculo. En todo caso, la pensión mínima
será equivalente a ciento cuarenta y seis (USD 146) dólares"; y en el d,
"cincuenta y cinco por ciento (55%) de la base de cálculo. En todo caso, la
pensión mínima será equivalente a ciento noventa y cuatro (USD 194)
dólares". -/
def tablaIncapacidadTotal : TramoDeIngreso → TablaDePension
  | .a => ⟨800, 70⟩
  | .b => ⟨600, 106⟩
  | .c => ⟨550, 146⟩
  | .d => ⟨550, 194⟩

/-- `innumerado-tras-219-7`: la pensión por incapacidad permanente absoluta
es, en el literal a, "noventa por ciento (90%) de la base de cálculo. En todo
caso, la pensión mínima será equivalente a setenta y nueve (USD 79) dólares";
en el b, "sesenta y cinco por ciento (65%) de la base de cálculo. En todo caso,
la pensión mínima será equivalente a ciento quince (USD 115) dólares"; en el c,
"sesenta y dos punto cinco por ciento (62.5%) de la base de cálculo. En todo
caso, la pensión mínima será equivalente a ciento sesenta y cinco (USD 165)
dólares"; y en el d, la misma tasa con "la pensión mínima será equivalente a
doscientos veintiún (USD 221) dólares". -/
def tablaIncapacidadAbsoluta : TramoDeIngreso → TablaDePension
  | .a => ⟨900, 79⟩
  | .b => ⟨650, 115⟩
  | .c => ⟨625, 165⟩
  | .d => ⟨625, 221⟩

/-- `innumerado-tras-219-12`: "La pensión por muerte de la persona afiliada se
calculará a partir de los siguientes valores", que son los mismos porcentajes y
mínimos de la incapacidad permanente total. -/
def tablaMuerteDeLaAfiliada : TramoDeIngreso → TablaDePension
  | .a => ⟨800, 70⟩
  | .b => ⟨600, 106⟩
  | .c => ⟨550, 146⟩
  | .d => ⟨550, 194⟩

/-- La tabla de muerte de la persona afiliada es la de la incapacidad total. -/
theorem muerte_igual_incapacidad_total (t : TramoDeIngreso) :
    tablaMuerteDeLaAfiliada t = tablaIncapacidadTotal t := by
  cases t <;> rfl

/-- La incapacidad absoluta paga más que la total, en porcentaje y en mínimo,
en todos los tramos. -/
theorem absoluta_mayor_que_total (t : TramoDeIngreso) :
    (tablaIncapacidadTotal t).milesimas < (tablaIncapacidadAbsoluta t).milesimas ∧
      (tablaIncapacidadTotal t).minimoUsd < (tablaIncapacidadAbsoluta t).minimoUsd := by
  cases t <;> decide

/-- La pensión con su mínimo: el porcentaje de la base de cálculo, o el
mínimo del tramo si es mayor. -/
def pensionHogar (tabla : TablaDePension) (baseDeCalculo : Centavos) : Centavos :=
  max (porMil tabla.milesimas baseDeCalculo) (usd tabla.minimoUsd)

theorem pension_hogar_ge_minimo (t : TablaDePension) (b : Centavos) :
    usd t.minimoUsd ≤ pensionHogar t b := Nat.le_max_right _ _

/-- Con una base de cálculo de US$ 120 en el tramo a, el 80 % (US$ 96) supera
el mínimo de US$ 70. -/
example : pensionHogar (tablaIncapacidadTotal .a) (usd 120) = usd 96 := by decide

/-! ## Jubilación -/

/-- `innumerado-tras-219-9`: derecho a la jubilación ordinaria "cuando haya
realizado un mínimo de doscientos cuarenta (240) aportaciones mensuales y
cumplido al menos sesenta y cinco (65) años de edad." -/
def derechoJubilacionHogar (edad aportaciones : Nat) : Bool :=
  65 ≤ edad && 240 ≤ aportaciones

/-- El régimen del hogar pide cinco años más de edad que la jubilación
ordinaria general (Art. 185) y diez años menos de aportes: a los 65 años con
240 aportaciones se jubila en el hogar y no en el régimen general. -/
theorem hogar_menos_aportes_mas_edad :
    derechoJubilacionHogar 65 240 = true ∧ derechoJubilacionOrdinaria 65 240 = false ∧
      derechoJubilacionHogar 64 479 = false ∧ derechoJubilacionOrdinaria 64 360 = true := by
  decide

/-- `innumerado-tras-219-10`: en los literales a y b la pensión de jubilación
es del 90 % y del 65 % de la base de cálculo; en los literales c y d,
"sesenta y dos punto cinco por ciento (62.5%) de la base de cálculo, que se
incrementará en uno punto veinticinco (1.25%) por ciento por cada año adicional
de aportación a partir del año veinte (20) alcanzando un máximo de ochenta y
cinco (85%) por ciento de la base de cálculo". En diezmilésimas, porque 1,25 % por
año no cabe en milésimas. -/
def diezmilesimasJubilacionHogar (t : TramoDeIngreso) (aniosDeAportacion : Nat) : Nat :=
  match t with
  | .a => 9000
  | .b => 6500
  | .c | .d => min (6250 + 125 * (aniosDeAportacion - 20)) 8500

/-- Pensión de jubilación sobre la base de cálculo. Los mínimos son los de la
incapacidad absoluta; el monto se redondea hacia abajo al centavo (I-01). -/
def pensionJubilacionHogar (t : TramoDeIngreso) (aniosDeAportacion : Nat) (base : Centavos) :
    Centavos :=
  max (base * diezmilesimasJubilacionHogar t aniosDeAportacion / 10000)
    (usd (tablaIncapacidadAbsoluta t).minimoUsd)

/-- En los tramos c y d la jubilación no pasa del 85 % y lo alcanza con
treinta y ocho años de aportes. -/
theorem jubilacion_hogar_tope (t : TramoDeIngreso) (a : Nat) :
    diezmilesimasJubilacionHogar t a ≤ 9000 ∧ diezmilesimasJubilacionHogar .c 38 = 8500 := by
  cases t <;> simp only [diezmilesimasJubilacionHogar] <;> omega

/-- Más años de aportación nunca bajan la jubilación. -/
theorem jubilacion_hogar_monotona (t : TramoDeIngreso) {a₁ a₂ : Nat} (h : a₁ ≤ a₂) :
    diezmilesimasJubilacionHogar t a₁ ≤ diezmilesimasJubilacionHogar t a₂ := by
  cases t <;> simp only [diezmilesimasJubilacionHogar] <;> omega

/-- En los tramos a y b la jubilación paga lo mismo que la incapacidad
permanente absoluta, y en c y d parte de ese porcentaje. -/
theorem jubilacion_hogar_desde_absoluta (t : TramoDeIngreso) (a : Nat) (ha : a ≤ 20) :
    diezmilesimasJubilacionHogar t a = 10 * (tablaIncapacidadAbsoluta t).milesimas := by
  have : a - 20 = 0 := by omega
  cases t <;> simp [diezmilesimasJubilacionHogar, tablaIncapacidadAbsoluta, this]

example : diezmilesimasJubilacionHogar .c 20 = 6250 := by decide
example : diezmilesimasJubilacionHogar .d 24 = 6750 := by decide

/-- Con 21 años la tasa es 63,75 %: sobre US$ 1.000 son US$ 637,50. -/
example : pensionJubilacionHogar .c 21 (usd 1000) = 63750 := by decide

/-- `innumerado-tras-219-8`: quien sea declarada en incapacidad permanente y
"al mismo tiempo alcance los requisitos para acceder a la pensión de jubilación
deberá optar por una de estas pensiones." -/
def pensionPorOpcion (incapacidad jubilacion : Centavos) (eligeJubilacion : Bool) : Centavos :=
  if eligeJubilacion then jubilacion else incapacidad

/-- Las dos pensiones no se suman: la elegida no pasa de la mayor. -/
theorem opcion_no_acumula (i j : Nat) (e : Bool) :
    pensionPorOpcion i j e ≤ max i j := by
  cases e
  · exact Nat.le_max_left i j
  · exact Nat.le_max_right i j

/-! ## Viudedad, orfandad y funerales -/

/-- `innumerado-tras-219-13`: el cónyuge o la pareja "tendrá derecho a una
pensión vitalicia cuyo monto será equivalente al sesenta por ciento (60%) de
los valores establecidos en el artículo anterior según corresponda. En caso de
que existan hijos menores de 18 años o hijos con discapacidad severa,
debidamente calificada por la Autoridad Sanitaria Nacional, sin límite de edad,
se entregará el cuarenta por ciento (40%) restante de manera proporcional entre
estos." Devuelve la parte del cónyuge y la de cada hijo. -/
def viudedadYOrfandad (pensionDeMuerte : Centavos) (hijos : Nat) : Centavos × List Centavos :=
  (porcentaje 60 pensionDeMuerte,
    repartir (pensionDeMuerte - porcentaje 60 pensionDeMuerte) (List.replicate hijos 1))

/-- El cónyuge y los hijos nunca reciben más que la pensión de muerte. -/
theorem viudedad_orfandad_le (p : Centavos) (n : Nat) :
    (viudedadYOrfandad p n).1 + ((viudedadYOrfandad p n).2).sum ≤ p := by
  simp only [viudedadYOrfandad]
  have h1 := repartir_sum_le (p - porcentaje 60 p) (List.replicate n 1)
  have h2 : porcentaje 60 p ≤ p := by
    simp only [porcentaje, Centavos]
    omega
  have h3 := Nat.add_le_add_left h1 (porcentaje 60 p)
  rwa [Nat.add_sub_of_le h2] at h3

/-- Una pensión de US$ 200 con dos hijos: US$ 120 al cónyuge y US$ 40 a cada
hijo. -/
example : viudedadYOrfandad (usd 200) 2 = (usd 120, [usd 40, usd 40]) := by decide

/-- `innumerado-tras-219-14`: "En ausencia del cónyuge o de la pareja en unión
de hecho legalmente reconocida, tendrán derecho a la pensión de viudedad los
padres de la persona afiliada o pensionista fallecida, siempre que hayan vivido
a cargo del causante y no reciban ninguna otra pensión del Sistema de Seguridad
Social." -/
def padresRecibenViudedad (hayConyuge vivianACargo recibenOtraPension : Bool) : Bool :=
  !hayConyuge && vivianACargo && !recibenOtraPension

/-- `innumerado-tras-219-15`: el cónyuge o la pareja pierde la viudedad cuando
"contrajera nuevo matrimonio o iniciare una nueva unión libre"; la orfandad se
pierde "a los dieciocho años salvo en caso de los hijos con discapacidad severa
debidamente calificada por la Autoridad Sanitaria Nacional"; y los padres la
pierden "cuando reciban una pensión contributiva del Sistema de Seguridad
Social." -/
inductive BeneficiarioHogar where
  | conyuge (nuevaUnion : Bool)
  | hijo (edad : Nat) (discapacidadSevera : Bool)
  | padre (recibePensionContributiva : Bool)
  deriving Repr, DecidableEq

def conservaLaPension : BeneficiarioHogar → Bool
  | .conyuge nuevaUnion => !nuevaUnion
  | .hijo edad discapacidadSevera => edad < 18 || discapacidadSevera
  | .padre recibePension => !recibePension

/-- La orfandad coincide con quién recibe el 40 % del `innumerado-tras-219-13`:
hijos menores de dieciocho o con discapacidad severa. -/
example : conservaLaPension (.hijo 17 false) = true ∧ conservaLaPension (.hijo 18 false) = false ∧
    conservaLaPension (.hijo 30 true) = true := by decide

/-- `innumerado-tras-219-16`: el subsidio para funerales procede "siempre que
la persona causante hubiere realizado seis (6) aportaciones mensuales durante
los doce (12) meses anteriores a su fallecimiento", sea pensionista o no. `innumerado-tras-219-17`:
"tendrá derecho, por una sola vez, al monto equivalente a cuatro (4) salarios
básicos unificados." -/
def subsidioFuneralesHogar (salarioBasico : Centavos)
    (aportacionesEnLosUltimos12Meses : Nat) : Centavos :=
  if 6 ≤ aportacionesEnLosUltimos12Meses then 4 * salarioBasico else 0

/-- Para quien no era pensionista, el requisito es el mismo del subsidio para funerales
general (Art. 197). -/
theorem funerales_mismo_requisito (s : Nat) {a : Nat} (ha : a ≤ 12) :
    0 < subsidioFuneralesHogar s a ↔ 0 < s ∧ causaSubsidioFunerales false a = true := by
  have : min a 12 = a := Nat.min_eq_left ha
  simp only [subsidioFuneralesHogar, causaSubsidioFunerales, this, Centavos]
  by_cases h6 : 6 ≤ a <;> simp [h6] <;> omega

/-- El Art. 197 no pide aportes al pensionista; este artículo sí. -/
example : causaSubsidioFunerales true 0 = true ∧ subsidioFuneralesHogar (usd 482) 0 = 0 := by decide

/-- Con un salario básico de US$ 482, el subsidio es de US$ 1.928. -/
example : subsidioFuneralesHogar (usd 482) 6 = usd 1928 := by decide

end LeyesEcuador.LeySeguridadSocial
