import LeyesEcuador.RegimenTributario.RentaPersonas
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Impuesto a la renta de sociedades, dividendos y no residentes (LRTI, Arts. 11, 37 a 39.3)

Autor: Daniel Sánchez

La tarifa de sociedades (25 %) con su recargo de tres puntos, la estabilidad tributaria, las
rebajas por inversiones nuevas y para micro y pequeñas empresas, el impuesto único a la utilidad
en la venta de acciones, los ingresos de no residentes, el impuesto a los dividendos y la
compensación de pérdidas.

Las tarifas son puntos porcentuales (`Nat`). La fracción básica desgravada y el salario básico
de cada año entran como parámetro (`RentaPersonas`, `Acuerdos.salarioBasico`).

El Art. 37 todavía habla de "obtener el descuento de los 10 puntos porcentuales" por reinversión
de utilidades, pero ya no trae la regla de ese descuento: el inciso quedó sin objeto.
-/

namespace LeyesEcuador.RegimenTributario

/-! ## Art. 37: tarifa de sociedades y recargo de tres puntos -/

/-- Art. 37: la tarifa es "la correspondiente a sociedades más tres (3) puntos porcentuales"
cuando la sociedad incumplió el deber de informar su composición societaria o hay un paraíso
fiscal en la cadena de propiedad. -/
def tarifaConRecargo : Nat := tarifaSociedades + 3

/-- Art. 37: "La adición de tres (3) puntos porcentuales aplicará a toda la base imponible de la
sociedad, cuando el porcentaje de participación" de quienes incurren en la causal "sea igual o
superior al 50% del capital social". "Cuando la mencionada participación sea inferior al 50%, la
tarifa correspondiente a sociedades más tres (3) puntos porcentuales aplicará sobre la
proporción de la base imponible que corresponda a dicha participación". La participación va en
puntos porcentuales del capital (I-313). -/
def impuestoSociedad (participacionEnCausal base : Nat) : Nat :=
  if 50 ≤ participacionEnCausal then porcentaje tarifaConRecargo base
  else
    let conRecargo := base * participacionEnCausal / 100
    porcentaje tarifaConRecargo conRecargo + porcentaje tarifaSociedades (base - conRecargo)

/-- Sin causal, la sociedad paga el 25 %. -/
theorem sin_causal_paga_25 (base : Nat) :
    impuestoSociedad 0 base = porcentaje tarifaSociedades base := by
  simp [impuestoSociedad, porcentaje]

/-- Hallazgo: el recargo salta al cruzar el 50 %. Con una base de US$ 1.000.000, una
participación de 49 % paga US$ 264.700 y una de 50 % paga US$ 280.000. -/
theorem salto_en_50_por_ciento :
    impuestoSociedad 49 (usd 1000000) = usd 264700 ∧
      impuestoSociedad 50 (usd 1000000) = usd 280000 := by
  decide

/-- Art. 37: "Cuando una sociedad otorgue a sus socios, accionistas, participes o beneficiarios,
préstamos de dinero, o a alguna de sus partes relacionadas préstamos no comerciales, esta
operación se considerará como pago de dividendos anticipados" y "la sociedad deberá efectuar la
retención correspondiente a la tarifa prevista para sociedades sobre el monto de la operación." -/
def retencionPrestamoASocio (monto : Nat) : Nat := porcentaje tarifaSociedades monto

/-- Art. 37: "Tal retención será declarada y pagada al mes siguiente de efectuada". -/
def mesDePagoRetencionPrestamo (mesDelPrestamo : Nat) : Nat := mesDelPrestamo % 12 + 1

example : retencionPrestamoASocio (usd 40000) = usd 10000 := by decide
example : mesDePagoRetencionPrestamo 12 = 1 := by decide

/-! ## Art. 37, innumerado 1: estabilidad tributaria -/

/-- Art. `innumerado-tras-37-1`: "Todos los contribuyentes podrán acogerse al sistema de
estabilidad tributaria" "respecto al régimen general de impuesto a la renta por 5 años a cambio
del incremento de la tarifa que le corresponda en dos puntos porcentuales (2%) durante la
vigencia de esta figura." -/
def tarifaConEstabilidad (tarifa : Nat) : Nat := tarifa + 2

def aniosDeEstabilidad : Nat := 5

/-- Art. `innumerado-tras-37-1`: quien renuncia "no tendrán derecho a la devolución de lo pagado
hasta por el ejercicio fiscal en el que ejerzan dicha renuncia." El recargo pagado hasta entonces
no se devuelve. -/
def devolucionPorRenuncia (_recargoPagado : Nat) : Nat := 0

/-- Una sociedad con estabilidad paga 27 %. -/
example : tarifaConEstabilidad tarifaSociedades = 27 := by decide

/-! ## Art. 37, innumerado 2: impuesto único a la venta de acciones -/

/-- Art. `innumerado-tras-37-2`: las utilidades "provenientes de la enajenación directa o
indirecta de acciones, participaciones, otros derechos representativos de capital" "estarán
sujetas, al momento de la enajenación, a un impuesto a la renta único con tarifa del 10%." Y "No
se entenderá producida enajenación directa o indirecta alguna" en una reestructuración, fusión o
escisión "siempre que los beneficiarios efectivos de las acciones, participaciones o derechos
representativos de capital, sean los mismos en la misma proporción antes y después de esos
procesos." -/
def impuestoUnicoAcciones (reestructuracionConMismosBeneficiarios : Bool) (utilidad : Nat) : Nat :=
  if reestructuracionConMismosBeneficiarios then 0 else porcentaje 10 utilidad

example : impuestoUnicoAcciones false (usd 200000) = usd 20000 := by decide
example : impuestoUnicoAcciones true (usd 200000) = 0 := by decide

/-! ## Art. 37.1: reinversión en proyectos sociales -/

/-- Art. 37.1: quienes reinviertan utilidades en proyectos acreditados "tendrán una reducción
porcentual del diez por ciento (10%) en programas o proyectos calificados como prioritarios" "y,
del ocho por ciento (8%) en el resto de programas y proyectos". -/
def reduccionPorReinversion (prioritario : Bool) : Nat := if prioritario then 10 else 8

/-- Lectura descartada (I-310): la reducción se resta en puntos de la tarifa. -/
def tarifaReinversionEnPuntos (tarifa : Nat) (prioritario : Bool) : Nat :=
  tarifa - reduccionPorReinversion prioritario

/-- Lectura adoptada (I-310): la reducción es un porcentaje de la tarifa, en décimas de punto. -/
def tarifaReinversionProporcionalDecimas (tarifa : Nat) (prioritario : Bool) : Nat :=
  tarifa * 10 - tarifa * 10 * reduccionPorReinversion prioritario / 100

/-- Art. 37.1: la tarifa de quien reinvierte, en décimas de punto. El artículo dice "reducción
porcentual", y el Art. 37.2, cuando resta puntos, dice "reducción de tres puntos porcentuales
(3%)": la reducción del Art. 37.1 es un porcentaje de la tarifa (I-310). -/
abbrev tarifaReinversionDecimas : Nat → Bool → Nat := tarifaReinversionProporcionalDecimas

/-- Una sociedad con tarifa de 25 % que reinvierte en un proyecto prioritario paga 22,5 %; en
otro proyecto, 23 %. -/
example : tarifaReinversionDecimas tarifaSociedades true = 225 ∧
    tarifaReinversionDecimas tarifaSociedades false = 230 := by decide

/-- Las dos lecturas dan tarifas distintas: 15 % frente a 22,5 % en un proyecto prioritario. -/
theorem lecturas_de_37_1_difieren :
    tarifaReinversionEnPuntos tarifaSociedades true = 15 ∧
      tarifaReinversionProporcionalDecimas tarifaSociedades true = 225 := by
  decide

/-! ## Arts. 37.2 y 37.3: inversiones nuevas -/

/-- Art. 37.2: las inversiones nuevas "gozarán de una reducción de tres puntos porcentuales (3%)
sobre la tarifa del impuesto a la renta aplicable, hasta por quince (15) años". "El plazo de la
reducción se contará desde el primer ejercicio fiscal en que se generaren utilidades atribuibles
a la nueva inversión." Y "la reducción acumulada durante el periodo de la inversión no excederá
en ningún caso el monto de la inversión, o el plazo de 15 años lo que suceda primero."

`ejercicio` cuenta desde 0, el primer ejercicio con utilidades de la inversión. La base es la
de los ingresos atribuibles a la inversión nueva (numeral 1). -/
def reduccionNuevaInversion (ejercicio acumuladaPrevia inversion base : Nat) : Nat :=
  if ejercicio < 15 then min (porcentaje 3 base) (inversion - acumuladaPrevia) else 0

/-- La reducción acumulada nunca pasa del monto de la inversión. -/
theorem nueva_inversion_no_pasa_del_monto (e a i b : Nat) (h : a ≤ i) :
    a + reduccionNuevaInversion e a i b ≤ i := by
  simp only [reduccionNuevaInversion]
  split <;> omega

/-- Desde el ejercicio 15 (el decimosexto) ya no hay reducción. -/
theorem nueva_inversion_vence (e a i b : Nat) (h : 15 ≤ e) :
    reduccionNuevaInversion e a i b = 0 := by
  simp only [reduccionNuevaInversion]
  split <;> omega

/-- Art. 37.3: con contrato de inversión, "una reducción especial de hasta cinco puntos
porcentuales (5%) sobre la tarifa de impuesto a la renta aplicable". La reducción acumulada "no
excederá en ningún caso el monto de la inversión, o el plazo del beneficio estipulado en el
contrato de inversión". Los puntos y el plazo los fija el contrato. -/
def reduccionContratoInversion (puntosDelContrato plazoDelContrato ejercicio acumuladaPrevia
    inversion base : Nat) : Nat :=
  if ejercicio < plazoDelContrato then
    min (porcentaje (min puntosDelContrato 5) base) (inversion - acumuladaPrevia)
  else 0

/-- La reducción del contrato nunca pasa de cinco puntos de la base. -/
theorem contrato_hasta_cinco_puntos (p pl e a i b : Nat) :
    reduccionContratoInversion p pl e a i b ≤ porcentaje 5 b := by
  simp only [reduccionContratoInversion, porcentaje, Centavos]
  split
  · have h1 : b * min p 5 ≤ b * 5 := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    have h2 : b * min p 5 / 100 ≤ b * 5 / 100 := Nat.div_le_div_right h1
    omega
  · omega

/-! ## Art. 37.3, innumerado 2: micro y pequeñas empresas y exportadores habituales -/

/-- Art. `innumerado-tras-37.3-2`: "Las sociedades que tengan la condición de micro y pequeñas
empresas, así como aquellas que tengan condiciones de exportadores habituales, tendrá una rebaja
de tres (3) puntos porcentuales en la tarifa de impuesto a la renta." "Para exportadores
habituales, esta tarifa se aplicará siempre que en el correspondiente ejercicio fiscal se
mantenga o incremente el empleo." -/
def rebajaMicroOExportador (microOPequena exportadorHabitual : Bool)
    (empleoAnterior empleoActual : Nat) : Nat :=
  if microOPequena || (exportadorHabitual && decide (empleoAnterior ≤ empleoActual)) then 3
  else 0

/-- Una pequeña empresa paga 22 %. -/
example : tarifaSociedades - rebajaMicroOExportador true false 0 0 = 22 := by decide

/-- Un exportador habitual que reduce empleo pierde la rebaja. -/
example : rebajaMicroOExportador false true 120 110 = 0 := by decide

/-! ## Art. 39: ingresos de no residentes -/

/-- Art. 39: los ingresos de no residentes sin establecimiento permanente "pagarán la tarifa
general prevista para sociedades sobre dicho ingreso gravable." Si el perceptor está en un
paraíso fiscal "se les aplicará una retención en la fuente equivalente a la máxima tarifa
prevista para personas naturales." -/
def tarifaNoResidente (enParaisoFiscal : Bool) : Nat :=
  if enParaisoFiscal then tarifasPersonas.foldl max 0 else tarifaSociedades

theorem no_residente_paraiso_37 : tarifaNoResidente true = 37 := by decide
theorem no_residente_general_25 : tarifaNoResidente false = 25 := by decide

/-- Art. 39, numerales 1 y 2: hay enajenación indirecta cuando concurren que el valor de la
sociedad ecuatoriana represente "el 20% o más del valor real" de la sociedad no residente y que
las enajenaciones sumen "un monto acumulado superior a trescientas fracciones básicas
desgravadas". "Este monto se ampliará a mil fracciones básicas desgravadas" "cuando dicha
transacción no supere el 10% del total del capital accionario." Los numerales "no aplicará si
existe un beneficiario efectivo que sea residente fiscal del Ecuador" o si la sociedad enajenada
está en un paraíso fiscal (I-312). -/
def enajenacionIndirecta (pctValorEnEcuador pctCapitalEnajenado montoAcumulado fraccionBasica : Nat)
    (beneficiarioEnEcuador enParaisoFiscal : Bool) : Bool :=
  beneficiarioEnEcuador || enParaisoFiscal ||
    (decide (20 ≤ pctValorEnEcuador) &&
      decide ((if pctCapitalEnajenado ≤ 10 then 1000 else 300) * fraccionBasica < montoAcumulado))

/-- Con la fracción básica de 2026 (US$ 12.208), trescientas fracciones son US$ 3.662.400. Una
venta de US$ 4.000.000 del 30 % del capital es enajenación indirecta; la misma venta del 10 % no
lo es. -/
example :
    enajenacionIndirecta 25 30 (usd 4000000) (fraccionBasicaDesgravada tablaPersonas2026)
      false false = true ∧
    enajenacionIndirecta 25 10 (usd 4000000) (fraccionBasicaDesgravada tablaPersonas2026)
      false false = false := by
  decide

/-! ## Art. 39.2: dividendos -/

/-- Quién recibe el dividendo. -/
inductive PerceptorDividendo where
  | sociedadResidente
  | personaResidente
  | noResidente
  deriving DecidableEq, Repr

/-- Art. 39.2: los dividendos están sujetos "al impuesto a la renta único del 12% sobre el
importe del monto distribuido", excepto "la distribución que se haga a una sociedad residente en
el Ecuador" (numeral 1). Numeral 4: "En caso de que la distribución de dividendos sea realizada a
no residentes, se aplicará una tarifa del 10%; sin embargo, si el beneficiario efectivo de la
sociedad que distribuye el dividendo es residente fiscal en el Ecuador, la tarifa será del 12%."
Con un paraíso fiscal en la cadena y beneficiario efectivo en el Ecuador "se aplicará una tarifa
del 14%". Numeral 5: si la sociedad incumple el deber de informar, se retiene "sobre los
dividendos que correspondan a dicho incumplimiento, con la tarifa del 14%." -/
def tarifaDividendo (p : PerceptorDividendo) (beneficiarioEnEcuador paraisoEnCadena
    incumpleInformar : Bool) : Nat :=
  if incumpleInformar then 14
  else
    match p with
    | .sociedadResidente => 0
    | .personaResidente => 12
    | .noResidente =>
      if beneficiarioEnEcuador && paraisoEnCadena then 14
      else if beneficiarioEnEcuador then 12
      else 10

/-- Ninguna tarifa de dividendos pasa del 14 %. -/
theorem tarifa_dividendo_le_14 (p : PerceptorDividendo) (b q i : Bool) :
    tarifaDividendo p b q i ≤ 14 := by
  cases p <;> cases b <;> cases q <;> cases i <;> decide

/-- Hallazgo: un perceptor no residente sin beneficiario efectivo en el Ecuador paga 10 %, menos
que una persona residente (12 %). -/
theorem no_residente_paga_menos :
    tarifaDividendo .noResidente false false false < tarifaDividendo .personaResidente false false false := by
  decide

/-- Art. 39.2, numeral 7: "Cuando el perceptor sea una persona natural residente en el Ecuador,
este tendrá derecho a una franja exenta de tres salarios unificados del trabajador en general,
respecto de cada sociedad que distribuya el dividendo, y dentro de un mismo periodo fiscal." -/
def franjaExentaDividendos (salarioBasicoDelAnio : Nat) : Nat := 3 * salarioBasicoDelAnio

/-- Impuesto sobre el dividendo de una sociedad en el año. Art. 39.2, numeral 2: la retención es "del
100% del impuesto causado". -/
def impuestoDividendo (p : PerceptorDividendo) (b q i : Bool) (salarioBasicoDelAnio monto : Nat) :
    Nat :=
  let gravado := if p = .personaResidente then monto - franjaExentaDividendos salarioBasicoDelAnio
    else monto
  porcentaje (tarifaDividendo p b q i) gravado

/-- En 2026 la franja exenta es US$ 1.446 por sociedad. -/
theorem franja_2026 : (Acuerdos.salarioBasico 2026).map franjaExentaDividendos = some (usd 1446) := by
  decide

/-- Un dividendo de US$ 10.000 a una persona residente paga US$ 1.026,48 en 2026. -/
example : impuestoDividendo .personaResidente false false false (usd 482) (usd 10000) = 102648 := by
  decide

/-- Art. 39.2, numeral 6: los préstamos a socios se consideran dividendos anticipados y la
sociedad retiene "adicionalmente" la tarifa de sociedades. Es la misma retención del Art. 37. -/
theorem prestamo_es_retencion_del_37 (m : Nat) :
    retencionPrestamoASocio m = porcentaje 25 m := rfl

/-- Art. 39.2, numeral 8: por los dividendos del exterior "se compensará como crédito tributario
el valor pagado en el exterior relativo a dichos dividendos, hasta el límite equivalente al
impuesto a la renta causado en el Ecuador." -/
def creditoPorDividendoExterior (pagadoEnExterior causadoEnEcuador : Nat) : Nat :=
  min pagadoEnExterior causadoEnEcuador

theorem credito_exterior_le (p c : Nat) : creditoPorDividendoExterior p c ≤ c :=
  Nat.min_le_right _ _

/-! ## Art. 39.3: espectáculos -/

/-- Art. 39.3: los pagos al exterior por espectáculos artísticos y culturales "estarán sujetos a
una retención en la fuente del Impuesto a la Renta del 15%. Si el perceptor es residente en
paraísos fiscales" "se aplicará la retención en la fuente con la tarifa general prevista para
sociedades." -/
def retencionEspectaculos (enParaisoFiscal : Bool) (pago : Nat) : Nat :=
  porcentaje (if enParaisoFiscal then tarifaSociedades else 15) pago

example : retencionEspectaculos false (usd 50000) = usd 7500 := by decide
example : retencionEspectaculos true (usd 50000) = usd 12500 := by decide

/-! ## Art. 11: pérdidas -/

/-- Art. 11: las pérdidas se compensan "con las utilidades gravables que obtuvieren dentro de
los cinco períodos impositivos siguientes, sin que se exceda en cada período del 25% de las
utilidades obtenidas." `periodo` cuenta desde 1, el período siguiente al de la pérdida (I-313). -/
def compensacionPerdida (periodo perdidaPendiente utilidad : Nat) : Nat :=
  if 1 ≤ periodo ∧ periodo ≤ 5 then min perdidaPendiente (porcentaje 25 utilidad) else 0

theorem compensacion_le_25 (n p u : Nat) :
    compensacionPerdida n p u ≤ porcentaje 25 u := by
  simp only [compensacionPerdida]
  split
  · exact Nat.min_le_right _ _
  · exact Nat.zero_le _

/-- Pérdida compensada en los períodos siguientes, con las utilidades de cada uno. -/
def perdidaCompensada (perdida : Nat) (utilidades : List Nat) : Nat :=
  go 1 perdida utilidades
where
  go (periodo pendiente : Nat) : List Nat → Nat
    | [] => 0
    | u :: us =>
      let c := compensacionPerdida periodo pendiente u
      c + go (periodo + 1) (pendiente - c) us

/-- Una pérdida de US$ 200.000 con utilidades de US$ 100.000 por año solo se compensa en
US$ 125.000: el resto se pierde, y el sexto año ya no cuenta. -/
example : perdidaCompensada (usd 200000) (List.replicate 6 (usd 100000)) = usd 125000 := by
  decide

/-- Art. 11: "En caso de liquidación de la sociedad o terminación de sus actividades en el país,
el saldo de la pérdida acumulada durante los últimos cinco ejercicios será deducible en su
totalidad". -/
def deduccionPerdidaEnLiquidacion (saldoUltimosCincoEjercicios : Nat) : Nat :=
  saldoUltimosCincoEjercicios

/-- Art. 11: "No se aceptará la deducción de pérdidas por enajenación" de activos o acciones
"cuando la transacción tenga lugar entre partes relacionadas" o con el socio, su cónyuge o "sus
parientes dentro del cuarto grado de consanguinidad o segundo de afinidad". `socioOConyuge`: la otra
parte es el socio, su cónyuge o el cónyuge del contribuyente. -/
def perdidaPorEnajenacionDeducible (partesRelacionadas socioOConyuge : Bool)
    (gradoConsanguinidad gradoAfinidad : Option Nat) : Bool :=
  !partesRelacionadas && !socioOConyuge &&
    (match gradoConsanguinidad with | some g => decide (4 < g) | none => true) &&
    (match gradoAfinidad with | some g => decide (2 < g) | none => true)

example : perdidaPorEnajenacionDeducible false false (some 4) none = false := by decide
example : perdidaPorEnajenacionDeducible false true none none = false := by decide
example : perdidaPorEnajenacionDeducible false false (some 5) none = true := by decide

end LeyesEcuador.RegimenTributario
