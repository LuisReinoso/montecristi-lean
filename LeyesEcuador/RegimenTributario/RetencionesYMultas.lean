import LeyesEcuador.RegimenTributario.RentaSociedades

/-!
# Declaración, retenciones en la fuente, comprobantes y multas (LRTI)

Autor: Daniel Sánchez

Las reglas con números que rodean la declaración y el pago: el crédito por retenciones y por
impuestos pagados en el exterior, el tope de los porcentajes de retención, la bancarización de
pagos de más de US$ 500, las declaraciones sustitutivas y las multas de los Arts. 50, 100, 103,
105, 106 y 111 con sus innumerados.

Las multas expresadas en remuneraciones básicas unificadas reciben el salario básico del año
como parámetro (`Acuerdos.salarioBasico`). Los porcentajes que fija el SRI por resolución
también son parámetros.
-/

namespace LeyesEcuador.RegimenTributario

/-! ## Art. 40: declaración anticipada -/

/-- Art. 40: "En el caso de la terminación de las actividades antes de la finalización del
ejercicio impositivo, el contribuyente presentará su declaración anticipada del impuesto a la
renta." Y "Esta norma podrá aplicarse también para la persona natural que deba ausentarse del
país por un período que exceda a la finalización del ejercicio fiscal." -/
def debeDeclararAnticipadamente (terminaActividades : Bool) (mesDeTerminacion : Nat) : Bool :=
  terminaActividades && decide (mesDeTerminacion < 12)

def puedeDeclararAnticipadamente (terminaActividades ausenteAlCierre : Bool)
    (mesDeTerminacion : Nat) : Bool :=
  debeDeclararAnticipadamente terminaActividades mesDeTerminacion || ausenteAlCierre

/-! ## Arts. 45 y 97, innumerado 1: porcentajes de retención -/

/-- Art. 45: "El Servicio de Rentas Internas señalará periódicamente los porcentajes de retención,
que no podrán ser superiores al 10% del pago o crédito realizado." -/
def porcentajeRetencionPermitido (p : Nat) : Bool := decide (p ≤ 10)

/-- Art. 45: "Los intereses y comisiones que se causen en las operaciones de crédito entre las
instituciones del sistema financiero, están sujetos a la retención en la fuente del uno por ciento
(1%)." -/
def retencionInterbancaria (intereses : Nat) : Nat := porcentaje 1 intereses

/-- Art. 45: "Las sociedades consideradas como Grandes Contribuyentes por la Administración
Tributaria no serán sujetas de retención en la fuente del impuesto a la renta por ningún agente de
retención", salvo los cuatro casos de contratos con el Estado, los gobiernos autónomos y la
seguridad social. -/
def sujetoARetencion (granContribuyente contratoConElSectorPublico : Bool) : Bool :=
  !granContribuyente || contratoConElSectorPublico

/-- Art. 45: "Las sociedades Grandes Contribuyentes deberán efectuar una autorretención del
Impuesto a la Renta de forma mensual sobre el total de sus ingresos gravados obtenidos dentro de
dicho mes, excluyendo aquellos que ya fueron sujetos de retención". Si no puede diferenciar los
gravados de los exentos, la base es "la totalidad del ingreso percibido mensualmente". -/
def autorretencionGranContribuyente (porcentajeSri : Nat) (puedeDiferenciar : Bool)
    (gravados yaRetenidos totales : Nat) : Nat :=
  porcentaje porcentajeSri (if puedeDiferenciar then gravados - yaRetenidos else totales)

/-- Art. `innumerado-tras-97-1`: la comercialización de minerales está sujeta "a una retención en
la fuente de impuesto a la renta de hasta un máximo de 10% del monto bruto de cada transacción".
"La retención prevista en este artículo no le será aplicable a las sociedades consideradas como
Grandes Contribuyentes." -/
def retencionMinerales (granContribuyente : Bool) (porcentajeSri montoBruto : Nat) : Nat :=
  if granContribuyente then 0 else porcentaje (min porcentajeSri 10) montoBruto

/-- Ninguna de las dos retenciones del SRI pasa del 10 % del pago. -/
theorem retencion_minerales_le_10 (g : Bool) (p m : Nat) :
    retencionMinerales g p m ≤ porcentaje 10 m := by
  simp only [retencionMinerales, porcentaje, Centavos]
  split
  · omega
  · have h1 : m * min p 10 ≤ m * 10 := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    exact Nat.div_le_div_right h1

/-! ## Arts. 46, 47 y 49: crédito tributario -/

/-- Art. 46: "Los valores retenidos de acuerdo con los artículos anteriores constituirán crédito
tributario" y el contribuyente "podrá disminuirlo del total del impuesto causado en su
declaración anual." -/
def impuestoAPagarTrasRetenciones (causado retenciones : Nat) : Nat := causado - retenciones

/-- Art. 47: "En el caso de que las retenciones en la fuente del impuesto a la renta sean mayores
al impuesto causado o no exista impuesto causado", hay un saldo a favor. -/
def saldoAFavor (causado retenciones : Nat) : Nat := retenciones - causado

/-- El saldo a pagar y el saldo a favor nunca son positivos a la vez. -/
theorem pagar_o_saldo (c r : Nat) :
    impuestoAPagarTrasRetenciones c r = 0 ∨ saldoAFavor c r = 0 := by
  simp only [impuestoAPagarTrasRetenciones, saldoAFavor]
  omega

/-- Art. 47: el saldo puede usarse "como crédito tributario sin intereses en el impuesto a la renta
que cause en los ejercicios impositivos posteriores y hasta dentro de 3 años contados desde la
fecha de la declaración". Los años se cuentan en meses (I-302). -/
def saldoAFavorUsable (mesesDesdeLaDeclaracion : Nat) : Bool := decide (mesesDesdeLaDeclaracion ≤ 36)

/-- Art. 47: si la verificación determina un crédito menor, el contribuyente paga lo usado "con
los intereses correspondientes más un recargo del 100% del impuesto con el que se pretendió
perjudicar al Estado." -/
def reintegroCreditoIndebido (usadoIndebidamente intereses : Nat) : Nat :=
  usadoIndebidamente + intereses + usadoIndebidamente

/-- Art. 49: el impuesto pagado en el extranjero es crédito tributario "hasta la cuota que
corresponda al impuesto atribuible a dichos ingresos en el Ecuador." -/
def creditoImpuestoExterior (pagadoEnExterior atribuibleEnEcuador : Nat) : Nat :=
  min pagadoEnExterior atribuibleEnEcuador

/-- El crédito del Art. 49 es el mismo tope que el de los dividendos del exterior (Art. 39.2,
numeral 8). -/
theorem exterior_igual_dividendos (p a : Nat) :
    creditoImpuestoExterior p a = creditoPorDividendoExterior p a := rfl

/-! ## Art. 50: obligaciones de los agentes de retención -/

/-- Art. 50: el agente entrega el comprobante "dentro del término no mayor de cinco días de
recibido el comprobante de venta". Es término: cuenta días hábiles. -/
def comprobanteDeRetencionATiempo (diasHabilesDesdeLaFactura : Nat) : Bool :=
  decide (diasHabilesDesdeLaFactura ≤ 5)

/-- Art. 50, numeral 1: "De no efectuarse la retención o de hacerla en forma parcial, el agente
de retención será sancionado con multa equivalente al valor total de las retenciones que
debiendo hacérselas no se efectuaron, más el valor que correspondería a los intereses de mora." -/
def multaPorNoRetener (debida efectuada interesesDeMora : Nat) : Nat :=
  if efectuada < debida then debida - efectuada + interesesDeMora else 0

/-- Art. 50, numeral 3: "La falta de entrega del comprobante de retención al contribuyente será
sancionada con una multa equivalente al cinco por ciento (5%) del monto de la retención." -/
def multaPorNoEntregarComprobante (retencion : Nat) : Nat := porcentaje 5 retencion

/-- Quien retuvo US$ 900 de US$ 1.000 paga una multa de US$ 100 más intereses. -/
example : multaPorNoRetener (usd 1000) (usd 900) 0 = usd 100 := by decide

/-! ## Art. 48, innumerado 1: retención de dividendos -/

/-- Art. `innumerado-tras-48-1`: "Cuando el beneficiario efectivo sea residente fiscal en el
Ecuador; y la sociedad que distribuye los dividendos o utilidades incumpla el deber de informar
sobre su composición societaria prevista en el reglamento se procederá a la retención del
impuesto a la renta sobre dichos dividendos". La tarifa es la del Art. 39.2, numeral 5. -/
theorem retencion_por_incumplir_informar (p : PerceptorDividendo) (q : Bool) :
    tarifaDividendo p true q true = 14 := by
  cases p <;> rfl

/-! ## Art. 100: multa por declaración tardía -/

/-- Art. 100: quien no presenta a tiempo paga "una multa equivalente al 3% por cada mes o
fracción de mes de retraso en la presentación de la declaración, la cual se calculará sobre el
impuesto causado según la respectiva declaración, multa que no excederá del 100% de dicho
impuesto." En el IVA, la base es "el valor a pagar después de deducir el valor del crédito
tributario". "Cuando en la declaración no se determine Impuesto al Valor Agregado o Impuesto a la
renta a cargo del sujeto pasivo, la sanción por cada mes o fracción de mes de retraso será
equivalente al 0.1% de las ventas o de los ingresos brutos" "sin exceder el 5% de dichas ventas o
ingresos." Los montos en milésimas de porcentaje se calculan sobre mil. -/
def multaPorDeclaracionTardia (mesesOFraccion impuesto ventasOIngresos : Nat) : Nat :=
  if impuesto = 0 then min (ventasOIngresos * mesesOFraccion / 1000) (porcentaje 5 ventasOIngresos)
  else min (porcentaje (3 * mesesOFraccion) impuesto) impuesto

/-- Art. 100: "Si el sujeto pasivo no cumpliere con su obligación de determinar, liquidar y pagar
las multas en referencia, el Servicio de Rentas Internas las cobrará aumentadas en un 20%." -/
def multaCobradaPorElSri (multa : Nat) : Nat := multa + porcentaje 20 multa

/-- La multa con impuesto llega a su tope en el mes 34. -/
theorem tope_al_mes_34 (imp : Nat) (h : 0 < imp) (n : Nat) (hn : 34 ≤ n) :
    multaPorDeclaracionTardia n imp 0 = imp := by
  have hne : imp ≠ 0 := Nat.pos_iff_ne_zero.mp h
  simp only [multaPorDeclaracionTardia, hne, ↓reduceIte, porcentaje]
  have : imp * 100 ≤ imp * (3 * n) := Nat.mul_le_mul_left _ (by omega)
  have : imp ≤ imp * (3 * n) / 100 := (Nat.le_div_iff_mul_le (by decide)).mpr this
  omega

/-- Hallazgo: con US$ 1.000.000 de ventas y diez meses de retraso, quien declara un dólar de
impuesto paga 30 centavos de multa, y quien declara cero paga US$ 10.000. -/
theorem impuesto_minimo_multa_minima :
    multaPorDeclaracionTardia 10 (usd 1) (usd 1000000) = 30 ∧
      multaPorDeclaracionTardia 10 0 (usd 1000000) = usd 10000 := by
  decide

/-! ## Art. 105: multa por falta de declaración -/

/-- Art. 105: si en la determinación se comprueba que no se declaró, la multa es "equivalente al
5% mensual, que se calculará sobre el monto de los impuestos causados correspondientes al o a los
períodos intervenidos". El artículo no fija tope. -/
def multaPorFaltaDeDeclaracion (meses causado : Nat) : Nat := porcentaje (5 * meses) causado

/-- Hallazgo: desde el mes 21 la multa del Art. 105 pasa del impuesto, que es el tope de la
multa del Art. 100. -/
theorem falta_de_declaracion_sin_tope (n : Nat) :
    multaPorDeclaracionTardia n (usd 1000) 0 ≤ usd 1000 ∧
      multaPorFaltaDeDeclaracion 21 (usd 1000) = usd 1050 := by
  refine ⟨?_, by decide⟩
  simp only [multaPorDeclaracionTardia, usd]
  exact Nat.min_le_right _ _

/-! ## Art. 105, innumerado 1: activos en el exterior -/

/-- Art. `innumerado-tras-105-1`: la falta de reporte de activos en el exterior se sanciona "con
una multa equivalente al cero punto cinco por ciento (0.5%) del valor total de los activos del
exterior no reportados". "La multa así establecida no podrá superar el valor de dos mil setenta y
cinco salarios básicos unificados." Si la declaración se presenta tarde "y hasta antes de que la
infracción sea notificada", "la sanción prevista en el párrafo anterior se reducirá a la mitad".
Los montos van en milésimas sobre mil. -/
def multaActivosExterior (salarioBasicoDelAnio activosNoReportados : Nat)
    (extemporaneaAntesDeNotificar : Bool) : Nat :=
  let plena := min (activosNoReportados * 5 / 1000) (2075 * salarioBasicoDelAnio)
  if extemporaneaAntesDeNotificar then plena / 2 else plena

/-- En 2026 el tope es US$ 1.000.150 y se alcanza con US$ 200.030.000 de activos. -/
example : multaActivosExterior (usd 482) (usd 300000000) false = usd 1000150 := by decide
example : multaActivosExterior (usd 482) (usd 1000000) true = usd 2500 := by decide

/-! ## Arts. 103, 106 y 111: comprobantes, información y funcionarios -/

/-- Art. 103: "Para que el costo o gasto por cada caso entendido superior a los quinientos
dólares de los Estados Unidos de América (USD $ 500,00) sea deducible para el cálculo del Impuesto
a la Renta y el crédito tributario para el Impuesto al Valor Agregado sea aplicable, se requiere
la utilización de cualquiera de los medios de pago antes referidos". Un pago de US$ 500 exactos
no lo requiere. -/
def gastoDeducibleSegunMedioDePago (monto : Nat) (porSistemaFinanciero : Bool) : Bool :=
  decide (monto ≤ usd 500) || porSistemaFinanciero

example : gastoDeducibleSegunMedioDePago (usd 500) false = true := by decide
example : gastoDeducibleSegunMedioDePago (usd 500 + 1) false = false := by decide

/-- Art. `innumerado-tras-103-1`: quienes no entreguen comprobantes de venta "serán sancionadas
con una multa de 1 a 30 remuneraciones básicas unificadas del trabajador en general." -/
def multaComprobantesEnRango (salarioBasicoDelAnio multa : Nat) : Bool :=
  decide (salarioBasicoDelAnio ≤ multa) && decide (multa ≤ 30 * salarioBasicoDelAnio)

/-- Art. 106: quien no entregue la información requerida será sancionado "con una multa de hasta
10 remuneraciones básicas unificadas del trabajador en general". Las instituciones financieras,
"con una multa de 100 hasta 500 remuneraciones básicas unificadas del trabajador en general por
cada requerimiento." -/
def multaInformacionEnRango (institucionFinanciera : Bool) (salarioBasicoDelAnio multa : Nat) :
    Bool :=
  if institucionFinanciera then
    decide (100 * salarioBasicoDelAnio ≤ multa) && decide (multa ≤ 500 * salarioBasicoDelAnio)
  else decide (multa ≤ 10 * salarioBasicoDelAnio)

/-- Art. 106: "La Administración Tributaria concederá al menos 10 días hábiles para la entrega de
la información solicitada." -/
def plazoInformacionValido (diasHabiles : Nat) : Bool := decide (10 ≤ diasHabiles)

/-- Art. 111: los funcionarios del SRI que no observan la ley son sancionados "con multa de 23,68
USD a 473,68 USD, y al doble de estas sanciones en caso de reincidencia". -/
def multaFuncionarioEnRango (reincidencia : Bool) (multa : Nat) : Bool :=
  let k := if reincidencia then 2 else 1
  decide (k * 2368 ≤ multa) && decide (multa ≤ k * 47368)

/-! ## Art. 101: correcciones y sustitutivas -/

/-- Art. 101: "Se admitirán correcciones a las declaraciones tributarias luego de presentadas,
sólo en el caso de que tales correcciones impliquen un mayor valor a pagar por concepto de
impuesto, anticipos o retención y que se realicen antes de que se hubiese iniciado la
determinación correspondiente." Los errores que no cambian el impuesto o favorecen al
contribuyente se enmiendan, "siempre que con anterioridad no se hubiere establecido y notificado el
error por la administración", con una sustitutiva "dentro del año siguiente a la presentación de la
declaración"; si lo pide la administración, "hasta dentro de los seis años siguientes". Los años
van en meses (I-302). -/
def correccionAdmitida (mayorValorAPagar determinacionIniciada pedidaPorElSri errorYaNotificado : Bool)
    (mesesDesdeLaDeclaracion : Nat) : Bool :=
  if mayorValorAPagar then !determinacionIniciada
  else if pedidaPorElSri then decide (mesesDesdeLaDeclaracion ≤ 72)
  else !errorYaNotificado && decide (mesesDesdeLaDeclaracion ≤ 12)

example : correccionAdmitida false false false false 13 = false := by decide
example : correccionAdmitida false false false true 6 = false := by decide
example : correccionAdmitida false false true false 60 = true := by decide

/-! ## Art. 113: recaudación no consignada -/

/-- Art. 113: si la institución financiera no consigna a tiempo, pagará "intereses liquidados
diariamente a la tasa de mora que rija para efectos tributarios". Si el valor que informa es
inferior al pagado por el contribuyente, los intereses "se liquidarán al doble de la tasa prevista
en este artículo." -/
def tasaPorNoConsignar (tasaDeMora : Nat) (informoMenos : Bool) : Nat :=
  if informoMenos then 2 * tasaDeMora else tasaDeMora

end LeyesEcuador.RegimenTributario
