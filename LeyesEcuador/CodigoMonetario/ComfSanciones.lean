import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.FinanzasPublicas
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Liquidez, encaje, tasas e infracciones (Código Orgánico Monetario y Financiero, Arts. 111, 112, 113, 123, 130, 240, 260 a 265, 263.1, 272 y 275)

Autor: Daniel Sánchez

Las multas del Banco Central por los sistemas de pago y por deficiencias de
liquidez, la tasa máxima como parámetro, la prohibición del anatocismo, el
encaje, la escala de infracciones leves, graves y muy graves con sus multas, el
concurso de infracciones, los términos del procedimiento sancionador y las
multas fijas por divulgar información reservada y por actividad financiera no
autorizada.

Los montos van en centavos de dólar como `Nat`. El salario básico unificado es
un dato (`Acuerdos.salarioBasico`). Las tasas van en puntos básicos.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Gravedad de las infracciones (Arts. 260 a 263) -/

/-- Art. 260: "Las infracciones se califican como muy graves, graves y
leves." -/
inductive Gravedad where
  | leve
  | grave
  | muyGrave
  deriving Repr, DecidableEq

/-- Orden de gravedad: leve 0, grave 1, muy grave 2. -/
def Gravedad.rango : Gravedad → Nat
  | .leve => 0
  | .grave => 1
  | .muyGrave => 2

/-- Art. 262, numeral 12, y Art. 261, numeral 19: reiterar la misma infracción "en
el plazo de un año" sube un grado. Art. 261,
numeral 19: "La comisión reiterada de la misma infracción grave en el plazo de
un año." Art. 262, numeral 12: "El cometimiento reiterado de la misma infracción
leve en el plazo de un año". -/
def agravar : Gravedad → Gravedad
  | .leve => .grave
  | .grave => .muyGrave
  | .muyGrave => .muyGrave

/-- Gravedad de una infracción que se repite: sube un grado si la anterior es
la misma infracción y de menos de doce meses. -/
def gravedadConAntecedente (g : Gravedad) (mesesDesdeLaAnterior : Option Nat) : Gravedad :=
  match mesesDesdeLaAnterior with
  | some m => if m < 12 then agravar g else g
  | none => g

/-- Art. 262, numeral 11: "No pagar la multa impuesta por infracción leve" es una
infracción grave. Art. 261, numeral 18: "No pagar la multa impuesta por infracción
grave" es muy grave. Es una infracción aparte: no cambia el grado de otra. -/
def gravedadPorNoPagarLaMulta : Gravedad → Option Gravedad
  | .leve => some .grave
  | .grave => some .muyGrave
  | .muyGrave => none

/-- Agravar nunca baja la gravedad. -/
theorem agravar_no_baja (g : Gravedad) : g.rango ≤ (agravar g).rango := by
  cases g <;> decide

/-- Una leve repetida a los seis meses se sanciona como grave; a los trece,
sigue siendo leve. -/
example : gravedadConAntecedente .leve (some 6) = .grave := by decide
example : gravedadConAntecedente .leve (some 13) = .leve := by decide

/-! ## Art. 264: multas de las superintendencias -/

/-- Art. 264: "Por infracciones muy graves, una multa de hasta 0,01% de los
activos de la entidad infractora"; "Por infracciones graves, multas de hasta
0,005% de los activos de la entidad infractora"; "Por infracciones leves,
multas de hasta 0,001% de los activos de la entidad infractora". En
cienmilésimas de los activos: 10, 5 y 1. -/
def techoMulta264 (g : Gravedad) (activos : Nat) : Nat :=
  match g with
  | .muyGrave => activos * 10 / 100000
  | .grave => activos * 5 / 100000
  | .leve => activos / 100000

/-- Art. 264: "En ningún caso una sanción pecuniaria para una entidad
financiera infractora pública, privada o popular y solidaria perteneciente al
segmento 1 podrá ser inferior a treinta salarios básicos unificados."
"Respecto de los otros segmentos de las entidades del sector financiero popular
y solidario, la sanción pecuniaria no podrá ser inferior a un salario básico
unificado." -/
def pisoMulta264 (segmentoMayor : Bool) (salarioBasico : Nat) : Nat :=
  if segmentoMayor then 30 * salarioBasico else salarioBasico

/-- Una multa del Art. 264 es válida si no baja del piso ni pasa del techo. Si
el techo queda bajo el piso, rige el piso (I-1414). -/
def multa264Valida (g : Gravedad) (activos : Nat) (segmentoMayor : Bool)
    (salarioBasico multa : Nat) : Bool :=
  decide (pisoMulta264 segmentoMayor salarioBasico ≤ multa) &&
    decide (multa ≤ max (pisoMulta264 segmentoMayor salarioBasico) (techoMulta264 g activos))

/-- El techo crece con la gravedad. -/
theorem techo_creciente (a : Nat) :
    techoMulta264 .leve a ≤ techoMulta264 .grave a ∧
      techoMulta264 .grave a ≤ techoMulta264 .muyGrave a := by
  simp only [techoMulta264]
  constructor
  · exact Nat.div_le_div_right (by omega)
  · exact Nat.div_le_div_right (by omega)

/-- El piso siempre es una multa válida. -/
theorem piso_siempre_valido (g : Gravedad) (a : Nat) (s : Bool) (sbu : Nat) :
    multa264Valida g a s sbu (pisoMulta264 s sbu) = true := by
  simp [multa264Valida, Nat.le_max_left]

/-- Un banco con activos de US$ 5.000 millones: la multa por infracción muy
grave llega hasta US$ 500.000; la leve, hasta US$ 50.000. -/
example : techoMulta264 .muyGrave (usd 5000000000) = usd 500000 := by decide
example : techoMulta264 .leve (usd 5000000000) = usd 50000 := by decide

/-- Con el salario básico de 2026, el piso para un banco es US$ 14.460. -/
example : (Acuerdos.salarioBasico 2026).map (pisoMulta264 true) = some (usd 14460) := by decide

/-- Art. 264, numeral 2: para infracciones graves, "la suspensión de los
administradores hasta por noventa (90) días". -/
def suspensionValida (dias : Nat) : Bool := decide (dias ≤ 90)

/-! ## Art. 265: concurso de infracciones -/

/-- Art. 265: "Si un mismo hecho fuere constitutivo de dos o más infracciones
administrativas, se tomará en consideración la más grave. Si las dos
infracciones son igualmente graves, se tomará en consideración la que conlleve
una sanción de mayor valor pecuniario." De dos, la que se sanciona. -/
def masGrave (a b : Gravedad × Nat) : Gravedad × Nat :=
  if a.1.rango < b.1.rango then b
  else if b.1.rango < a.1.rango then a
  else if a.2 < b.2 then b else a

/-- La infracción que se sanciona es al menos tan grave como cada una. -/
theorem mas_grave_domina (a b : Gravedad × Nat) :
    a.1.rango ≤ (masGrave a b).1.rango ∧ b.1.rango ≤ (masGrave a b).1.rango := by
  unfold masGrave
  split <;> (try split) <;> (try split) <;> omega

/-- Una muy grave de multa baja prevalece sobre una grave de multa alta. -/
example : masGrave (.grave, 1000) (.muyGrave, 10) = (.muyGrave, 10) := by decide
example : masGrave (.grave, 1000) (.grave, 10) = (.grave, 1000) := by decide

/-! ## Art. 263.1: términos del procedimiento sancionador -/

/-- Art. 263.1: notificación "en el término de hasta diez (10) días desde su
identificación"; prueba en "el término de diez (10) días", prorrogable "por el
término de cinco (5) días adicionales"; valoración "dentro del término de veinte
(20) días", ampliable "por el término quince (15) días adicionales";
resolución "en el término de diez (10) días"; notificación de la resolución "en
el término de tres (3) días desde la fecha de su expedición". Días hábiles
máximos de todo el procedimiento, con o sin las prórrogas. -/
def terminoMaximoProcedimiento (prorrogaPrueba ampliacionValoracion : Bool) : Nat :=
  10 + (10 + if prorrogaPrueba then 5 else 0) + (20 + if ampliacionValoracion then 15 else 0) +
    10 + 3

/-- Sin prórrogas, 53 días hábiles; con las dos, 73. -/
theorem procedimiento_53_a_73 :
    terminoMaximoProcedimiento false false = 53 ∧ terminoMaximoProcedimiento true true = 73 := by
  decide

/-! ## Arts. 111 a 113: sistemas de pago -/

/-- Art. 111: "Las infracciones contenidas en los numerales 1, 2 y 3 serán
consideradas graves. Las infracciones de los numerales 4, 5, 6, 7, 8 y 9 serán
consideradas como muy graves." -/
def gravedadArt111 (numeral : Nat) : Option Gravedad :=
  if 1 ≤ numeral ∧ numeral ≤ 3 then some .grave
  else if 4 ≤ numeral ∧ numeral ≤ 9 then some .muyGrave
  else none

/-- Art. 112, numeral 1: "una multa de hasta trescientos salarios básicos
unificados"; numeral 2: "una multa no menor de trescientos salarios básicos
unificados, ni más de mil salarios básicos unificados". -/
def multa112Valida (g : Gravedad) (salarioBasico multa : Nat) : Bool :=
  match g with
  | .grave => decide (multa ≤ 300 * salarioBasico)
  | .muyGrave => decide (300 * salarioBasico ≤ multa) && decide (multa ≤ 1000 * salarioBasico)
  | .leve => false

/-- Las dos escalas del Art. 112 solo se tocan en 300 salarios. -/
theorem escalas_112_contiguas {s m : Nat} (hg : multa112Valida .grave s m = true)
    (hm : multa112Valida .muyGrave s m = true) : m = 300 * s := by
  simp only [multa112Valida, Bool.and_eq_true, decide_eq_true_eq] at hg hm
  omega

/-- Art. 113: el Banco Central sanciona la operación sin autorización "con una
multa de hasta USD 800.000,00 (ochocientos mil dólares de los Estados Unidos de
América), monto que será actualizado por la Junta". Tope de la ley. -/
def techoMulta113 : Nat := usd 800000

/-! ## Arts. 123 y 130: deficiencias de liquidez y tasa máxima -/

/-- Art. 130: la Junta "establecerá el sistema de tasas de interés para las
operaciones activas y pasivas del sistema financiero nacional". La tasa máxima
de cada segmento es un parámetro que fija la Junta. -/
def tasaDentroDelMaximo (tasaMaximaPb tasaPb : Nat) : Bool := decide (tasaPb ≤ tasaMaximaPb)

/-- Art. 130: "Se prohíbe el anatocismo." Es la prohibición del Art. 308 de la
Constitución, no otra. -/
def cobroDeInteresesPermitido (hayAnatocismo : Bool) : Bool :=
  Constitucion.cobroPermitido hayAnatocismo

theorem anatocismo_como_constitucion (a : Bool) :
    cobroDeInteresesPermitido a = Constitucion.cobroPermitido a := rfl

theorem anatocismo_prohibido_comf : cobroDeInteresesPermitido true = false := rfl

/-- Art. 123: si la proporción de liquidez doméstica o las reservas de liquidez
acusan deficiencia, "el Banco Central del Ecuador aplicará una multa equivalente
a la tasa máxima legal de interés vigente a la fecha del incumplimiento,
calculada sobre el monto de la deficiencia". La tasa se aplica entera, sin
prorratear por días (I-1415). -/
def multaDeficienciaLiquidez (tasaMaximaPb deficiencia : Nat) : Nat :=
  deficiencia * tasaMaximaPb / 10000

/-- Sin deficiencia no hay multa, y la multa crece con la deficiencia. -/
theorem multa_liquidez_monotona (t : Nat) {d d' : Nat} (h : d ≤ d') :
    multaDeficienciaLiquidez t 0 = 0 ∧ multaDeficienciaLiquidez t d ≤ multaDeficienciaLiquidez t d' := by
  simp only [multaDeficienciaLiquidez, Nat.zero_mul, Nat.zero_div, true_and]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right t h)

/-- Una deficiencia de US$ 1 millón con tasa máxima del 9,33 %: multa de
US$ 93.300. -/
example : multaDeficienciaLiquidez 933 (usd 1000000) = usd 93300 := by decide

/-- Art. 123: "La reincidencia en el incumplimiento de las disposiciones
señaladas en los incisos precedentes, en un año calendario, se castigará como
sanción grave de acuerdo con el artículo 264 numeral 2." -/
def gravedadReincidenciaLiquidez (incumplimientosEnElAnio : Nat) : Option Gravedad :=
  if 2 ≤ incumplimientosEnElAnio then some .grave else none

/-! ## Art. 240: encaje -/

/-- Art. 240: "La falta de cumplimiento de la entidad financiera en cubrir
oportunamente el encaje solicitado, constituye infracción muy grave". -/
def gravedadFaltaDeEncaje : Gravedad := .muyGrave

/-- Art. 261, numeral 24: "Falta de cumplimiento al nivel de encaje sobre
depósitos o captaciones". La lista de infracciones muy graves coincide con el
Art. 240. -/
def gravedadNumeral24 : Gravedad := .muyGrave

theorem encaje_240_igual_261 : gravedadFaltaDeEncaje = gravedadNumeral24 := rfl

/-- Art. 240: el encaje se mantiene sobre los depósitos y captaciones. Encaje
requerido con el porcentaje que fija la Junta (Art. 241), en puntos básicos.
Art. 240: "Se exceptúa de esta obligación a las sociedades especializadas en depósitos
y pagos electrónicos". -/
def encajeRequerido (esSociedadDePagosElectronicos : Bool) (porcentajePb depositos : Nat) : Nat :=
  if esSociedadDePagosElectronicos then 0 else depositos * porcentajePb / 10000

/-- El encaje cubierto alcanza el requerido. -/
def encajeCubierto (esSociedadDePagosElectronicos : Bool)
    (porcentajePb depositos encajeEnBCE : Nat) : Bool :=
  decide (encajeRequerido esSociedadDePagosElectronicos porcentajePb depositos ≤ encajeEnBCE)

/-! ## Arts. 272 y 275: multas fijas -/

/-- Art. 272: quienes divulguen información sometida a sigilo o reserva "serán
sancionadas con una multa de treinta y cinco salarios básicos unificados". -/
def multaDivulgacion (salarioBasico : Nat) : Nat := 35 * salarioBasico

/-- En 2026, US$ 16.870. -/
example : (Acuerdos.salarioBasico 2026).map multaDivulgacion = some (usd 16870) := by decide

/-- Art. 275: la actividad financiera no autorizada se sanciona "con una multa
entre quinientos y dos mil quinientos salarios básicos unificados". -/
def multa275Valida (salarioBasico multa : Nat) : Bool :=
  decide (500 * salarioBasico ≤ multa) && decide (multa ≤ 2500 * salarioBasico)

/-- La multa mínima del Art. 275 supera la máxima de una infracción grave de
los sistemas de pago (Art. 112). -/
theorem actividad_no_autorizada_sobre_grave_112 {s m m' : Nat} (hs : 0 < s)
    (h275 : multa275Valida s m = true) (h112 : multa112Valida .grave s m' = true) : m' < m := by
  simp only [multa275Valida, multa112Valida, Bool.and_eq_true, decide_eq_true_eq] at h275 h112
  omega

end LeyesEcuador.CodigoMonetario
