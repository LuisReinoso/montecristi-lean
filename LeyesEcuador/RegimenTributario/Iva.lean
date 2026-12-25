import LeyesEcuador.Constitucion.AdultosMayores
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Impuesto al valor agregado (LRTI, Arts. 58, 65 a 69, 74 e innumerados)

Autor: Daniel Sánchez

Tarifas del IVA, base imponible, uso del crédito tributario, plazos de declaración, liquidación y
pago, y la devolución a personas con discapacidad y a personas adultas mayores.

La tarifa general que rige en un momento dado la fija el Presidente por decreto dentro del rango
del Art. 65; aquí es un parámetro. Los porcentajes se redondean hacia abajo al centavo (I-01).
El salario básico unificado sale de `Acuerdos/SalarioBasico.lean`.
-/

namespace LeyesEcuador.RegimenTributario

open Constitucion Acuerdos

/-! ## Art. 65 e innumerados: tarifas -/

/-- Art. 65: "La tarifa del impuesto al valor agregado es del 13%." -/
def tarifaIvaDeLaLey : Nat := 13

/-- Art. 65: "En ningún caso la tarifa podrá ser inferior al 13% ni mayor al 15%, salvo las
excepciones previstas en esta ley." Si una tarifa general fijada por decreto está en el rango. -/
def tarifaGeneralPermitida (t : Nat) : Bool := decide (13 ≤ t) && decide (t ≤ 15)

/-- La tarifa que fija la ley está dentro del rango que el Presidente puede usar. -/
theorem tarifa_de_la_ley_permitida : tarifaGeneralPermitida tarifaIvaDeLaLey = true := by
  decide

example : tarifaGeneralPermitida 15 = true := by decide
example : tarifaGeneralPermitida 12 = false := by decide
example : tarifaGeneralPermitida 16 = false := by decide

/-- Clase de operación para escoger la tarifa. -/
inductive OperacionIva where
  /-- Bienes y servicios con la tarifa general. -/
  | general
  /-- Bienes y servicios con tarifa cero (Arts. 55 y 56). -/
  | tarifaCero
  /-- Transferencias locales de materiales de construcción. -/
  | materialesDeConstruccion
  /-- Servicios turísticos en feriados y fines de semana contiguos. -/
  | turismoEnFeriado
  deriving Repr, DecidableEq

/-- `innumerado-tras-55-1`: "La tarifa del Impuesto al Valor Agregado será del 5% en las
transferencias locales de materiales de construcción." -/
def tarifaMaterialesDeConstruccion : Nat := 5

/-- `innumerado-tras-65-1`: "podrá reducir al 8% la tarifa general del Impuesto al Valor
Agregado para la prestación de los servicios definidos como actividades turísticas". La rebaja
solo rige si hay decreto para esas fechas. -/
def tarifaTurismoEnFeriado : Nat := 8

/-- `innumerado-tras-65-1`: la rebaja cubre los feriados "y los días sábado y domingo que los
preceden o siguen, sin superar en cada año 12 días en total." El tope volvió con la sentencia
94-25-IN/26, que quitó la reforma de 2025 que lo había eliminado. -/
def diasMaximosDeTurismoPorAnio : Nat := 12

/-- Si la rebaja turística rige en una fecha: hay decreto para ella y, contándola, el año no pasa de
12 días rebajados. -/
def rebajaTuristicaRige (hayDecreto : Bool) (diasRebajadosEnElAnio : Nat) : Bool :=
  hayDecreto && decide (diasRebajadosEnElAnio ≤ diasMaximosDeTurismoPorAnio)

/-- Tarifa que corresponde a una operación, dada la tarifa general vigente y si la rebaja turística
rige en la fecha (`rebajaTuristicaRige`). -/
def tarifaIva (general : Nat) (rebajaTuristica : Bool) : OperacionIva → Nat
  | .general => general
  | .tarifaCero => 0
  | .materialesDeConstruccion => tarifaMaterialesDeConstruccion
  | .turismoEnFeriado => if rebajaTuristica then tarifaTurismoEnFeriado else general

/-- Las dos tarifas reducidas son las "excepciones previstas en esta ley": quedan por debajo del
mínimo de la tarifa general. -/
theorem reducidas_bajo_el_minimo :
    tarifaMaterialesDeConstruccion < 13 ∧ tarifaTurismoEnFeriado < 13 := by decide

/-- Ninguna operación paga más que la tarifa general. -/
theorem tarifa_le_general (g : Nat) (d : Bool) (o : OperacionIva) (h : 13 ≤ g) :
    tarifaIva g d o ≤ g := by
  cases o <;> simp only [tarifaIva, tarifaMaterialesDeConstruccion, tarifaTurismoEnFeriado]
  all_goals (try split) <;> omega

/-- Sin decreto, el turismo en feriado paga la tarifa general. -/
theorem turismo_sin_decreto (g : Nat) : tarifaIva g false .turismoEnFeriado = g := rfl

/-- Pasados los 12 días del año, el turismo paga la tarifa general aunque haya decreto. -/
theorem turismo_pasado_el_tope (g : Nat) (decreto : Bool) {dias : Nat} (h : 12 < dias) :
    tarifaIva g (rebajaTuristicaRige decreto dias) .turismoEnFeriado = g := by
  have h' : ¬ dias ≤ 12 := by omega
  simp [tarifaIva, rebajaTuristicaRige, diasMaximosDeTurismoPorAnio, h']

/-- El día 12 paga 8 %; el 13, la tarifa general de 15 %. -/
example : tarifaIva 15 (rebajaTuristicaRige true 12) .turismoEnFeriado = 8 := by decide
example : tarifaIva 15 (rebajaTuristicaRige true 13) .turismoEnFeriado = 15 := by decide

/-- IVA de una operación: la tarifa aplicada a la base imponible. -/
def ivaCausado (tarifa : Nat) (base : Centavos) : Centavos := porcentaje tarifa base

/-- Con una tarifa permitida, el IVA nunca pasa del 15 % de la base. -/
theorem iva_le_quince (t : Nat) (base : Nat) (h : tarifaGeneralPermitida t = true) :
    ivaCausado t base ≤ porcentaje 15 base := by
  simp only [tarifaGeneralPermitida, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [ivaCausado, porcentaje]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left base h.2)

/-- Una venta de US$ 100 con la tarifa de 15 % paga US$ 15; materiales de construcción, US$ 5. -/
example : ivaCausado (tarifaIva 15 false .general) (usd 100) = usd 15 := by decide
example : ivaCausado (tarifaIva 15 false .materialesDeConstruccion) (usd 100) = usd 5 := by
  decide
example : ivaCausado (tarifaIva 15 true .turismoEnFeriado) (usd 100) = usd 8 := by decide

/-! ## Art. 58: base imponible -/

/-- Lo que consta en la factura de una venta. -/
structure VentaIva where
  /-- Precio de venta, con impuestos, tasas y gastos imputables. -/
  precio : Nat
  /-- Descuentos y bonificaciones normales que constan en la factura. -/
  descuentos : Nat
  /-- Valor de bienes y envases devueltos. -/
  devoluciones : Nat
  /-- Intereses y primas de seguros en ventas a plazos. -/
  interesesYSeguros : Nat
  deriving Repr

/-- Art. 58: "Del precio así establecido sólo podrán deducirse los valores correspondientes a:"
descuentos y bonificaciones, bienes y envases devueltos, e intereses y primas de seguros en las
ventas a plazos. -/
def baseImponibleIva (v : VentaIva) : Nat :=
  v.precio - v.descuentos - v.devoluciones - v.interesesYSeguros

/-- La base nunca supera el precio. -/
theorem base_le_precio (v : VentaIva) : baseImponibleIva v ≤ v.precio := by
  simp only [baseImponibleIva]
  omega

example : baseImponibleIva ⟨usd 1000, usd 50, 0, usd 30⟩ = usd 920 := by decide

/-! ## Art. 66: uso del crédito tributario -/

/-- Ventas de un mes, separadas como pide el numeral 2 del Art. 66. -/
structure VentasDelMes where
  /-- Ventas con tarifa distinta de cero. -/
  gravadas : Nat
  /-- Exportaciones. -/
  exportaciones : Nat
  /-- Paquetes de turismo receptivo a no residentes. -/
  turismoReceptivo : Nat
  /-- Ventas con tarifa cero a exportadores. -/
  tarifaCeroAExportadores : Nat
  /-- Otras ventas con tarifa cero. -/
  otrasTarifaCero : Nat
  deriving Repr

/-- Ventas que dan derecho a crédito. -/
def ventasConCredito (v : VentasDelMes) : Nat :=
  v.gravadas + v.exportaciones + v.turismoReceptivo + v.tarifaCeroAExportadores

/-- Total de las ventas. -/
def ventasTotales (v : VentasDelMes) : Nat := ventasConCredito v + v.otrasTarifaCero

/-- Art. 66, numeral 2: "La proporción del IVA pagado en compras de bienes o servicios
susceptibles de ser utilizado mensualmente como crédito tributario se establecerá relacionando
las ventas gravadas con la tarifa vigente de IVA distinta de cero por ciento (0%), más las
exportaciones". El numeral 1 da el cien por ciento cuando no hay otras ventas con tarifa cero, y
el numeral 3 nada cuando todo es tarifa cero; la proporción da ambos casos. No se modela la
contabilidad separada del último inciso del numeral 2. -/
def creditoTributarioIva (ivaPagado : Nat) (v : VentasDelMes) : Nat :=
  if ventasTotales v = 0 then 0 else ivaPagado * ventasConCredito v / ventasTotales v

/-- El crédito nunca pasa del IVA pagado. -/
theorem credito_le_pagado (p : Nat) (v : VentasDelMes) : creditoTributarioIva p v ≤ p := by
  simp only [creditoTributarioIva]
  split
  · exact Nat.zero_le _
  · rename_i h
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right p (by simp only [ventasTotales]; omega)

/-- Art. 66, numeral 1: sin ventas con tarifa cero fuera de las que dan crédito, se usa el cien
por ciento. -/
theorem credito_total (p : Nat) (v : VentasDelMes) (h0 : v.otrasTarifaCero = 0)
    (hv : 0 < ventasConCredito v) : creditoTributarioIva p v = p := by
  have hne : ventasConCredito v ≠ 0 := by omega
  simp only [creditoTributarioIva, ventasTotales, h0, Nat.add_zero, hne, ↓reduceIte]
  exact Nat.mul_div_cancel _ hv

/-- Art. 66, numeral 3, literal a: quien vende solo con tarifa cero (a otros que no son
exportadores) no tiene crédito. -/
theorem sin_credito_si_todo_es_tarifa_cero (p : Nat) (v : VentasDelMes)
    (h : ventasConCredito v = 0) : creditoTributarioIva p v = 0 := by
  simp [creditoTributarioIva, h]

/-- La mitad de las ventas gravadas: la mitad del crédito. -/
example : creditoTributarioIva (usd 300) ⟨usd 500, 0, 0, 0, usd 500⟩ = usd 150 := by decide

/-- Art. 66: "que podrá ser usado hasta en cinco (5) años contados desde la fecha de
exigibilidad de la declaración." Meses calendario desde la exigibilidad (I-302). -/
def creditoIvaUsable (mesesDesdeExigibilidad : Nat) : Bool := decide (mesesDesdeExigibilidad ≤ 60)

example : creditoIvaUsable 60 = true := by decide
example : creditoIvaUsable 61 = false := by decide

/-! ## Arts. 67 a 69: declaración, liquidación y pago -/

/-- Periodicidad de la declaración del IVA. -/
inductive PeriodicidadIva where
  | mensual
  | semestral
  deriving Repr, DecidableEq

/-- Art. 67: "Los sujetos pasivos que exclusivamente transfieran bienes o presten servicios
gravados con tarifa cero o no gravados, así como aquellos que estén sujetos a la retención total
del IVA causado, presentarán una declaración semestral de dichas transferencias, a menos que sea
agente de retención de IVA." -/
def periodicidadIva (soloTarifaCeroONoGravados retencionTotal agenteDeRetencion : Bool) :
    PeriodicidadIva :=
  if (soloTarifaCeroONoGravados || retencionTotal) && !agenteDeRetencion then .semestral
  else .mensual

/-- Un agente de retención declara cada mes. -/
theorem agente_declara_mensual (a b : Bool) : periodicidadIva a b true = .mensual := by
  simp [periodicidadIva]

/-- Art. 67: "declararán el impuesto de las operaciones que realicen mensualmente dentro del mes
siguiente de realizadas, salvo de aquellas por las que hayan concedido plazo de un mes o más para
el pago en cuyo caso podrán presentar la declaración en el mes subsiguiente de realizadas". Mes
en que vence la declaración, con los meses numerados en forma continua. -/
def mesDeDeclaracionIva (mesDeLaOperacion mesesDePlazoConcedido : Nat) : Nat :=
  if 1 ≤ mesesDePlazoConcedido then mesDeLaOperacion + 2 else mesDeLaOperacion + 1

/-- Con o sin plazo, la declaración vence uno o dos meses después de la operación. -/
theorem declaracion_en_uno_o_dos_meses (m p : Nat) :
    m + 1 ≤ mesDeDeclaracionIva m p ∧ mesDeDeclaracionIva m p ≤ m + 2 := by
  simp only [mesDeDeclaracionIva]
  split <;> omega

/-- Resultado de una declaración mensual. -/
structure LiquidacionIva where
  /-- Valor a pagar. -/
  aPagar : Nat
  /-- Saldo a favor, que pasa como crédito al mes siguiente. -/
  saldoAFavor : Nat
  deriving Repr, DecidableEq

/-- Art. 68: "Del impuesto liquidado se deducirá el valor del crédito tributario de que trata el
artículo 66 de esta Ley." Art. 69: "Si la declaración arrojare saldo a favor del sujeto pasivo,
dicho saldo será considerado crédito tributario, que se hará efectivo en la declaración del mes
siguiente." Y los valores "se afectarán con las retenciones practicadas al sujeto pasivo y el
crédito tributario del mes anterior si lo hubiere." -/
def liquidarIva (ivaCausadoDelMes creditoDelMes retenciones creditoDelMesAnterior : Nat) :
    LiquidacionIva :=
  let deducciones := creditoDelMes + retenciones + creditoDelMesAnterior
  { aPagar := ivaCausadoDelMes - deducciones, saldoAFavor := deducciones - ivaCausadoDelMes }

/-- No se paga y se tiene saldo a favor a la vez. -/
theorem pago_o_saldo (c k r a : Nat) :
    (liquidarIva c k r a).aPagar = 0 ∨ (liquidarIva c k r a).saldoAFavor = 0 := by
  simp only [liquidarIva]
  omega

/-- Lo pagado más las deducciones es el IVA causado más el saldo que pasa al mes siguiente: no
se pierde ni se crea un centavo. -/
theorem liquidacion_cuadra (c k r a : Nat) :
    (liquidarIva c k r a).aPagar + (k + r + a) = c + (liquidarIva c k r a).saldoAFavor := by
  simp only [liquidarIva]
  omega

example : liquidarIva (usd 150) (usd 100) (usd 20) 0 = ⟨usd 30, 0⟩ := by decide
example : liquidarIva (usd 150) (usd 200) 0 0 = ⟨0, usd 50⟩ := by decide

/-- Art. 69: el crédito originado por retenciones se puede pedir en devolución "hasta dentro de
cinco años contados desde la fecha de pago." Meses calendario desde el pago (I-302). -/
def devolucionDeRetencionesEnPlazo (mesesDesdeElPago : Nat) : Bool :=
  decide (mesesDesdeElPago ≤ 60)

/-! ## Art. 74 e innumerado: devolución a personas con discapacidad y adultas mayores -/

/-- Art. 74: "La base imponible máxima de consumo mensual a la que se aplicará el valor a
devolver podrá ser de hasta dos salarios básicos unificados del trabajador, vigentes al 1 de enero
del año en que se efectuó la adquisición". El `innumerado-tras-74-1` repite el mismo tope para
las personas adultas mayores. -/
def baseMaximaDeDevolucion (salarioBasicoDelAnio : Centavos) : Centavos :=
  2 * salarioBasicoDelAnio

/-- IVA que se devuelve en un mes: lo pagado, sin pasar de la tarifa aplicada al tope de consumo.
Para los bienes de los numerales 1 a 8 del Art. 74 de la Ley Orgánica de Discapacidades no hay
tope (`sinLimite`). -/
def devolucionIvaMensual (ivaPagado : Centavos) (tarifa : Nat) (salarioBasicoDelAnio : Centavos)
    (sinLimite : Bool) : Centavos :=
  if sinLimite then ivaPagado
  else min ivaPagado (ivaCausado tarifa (baseMaximaDeDevolucion salarioBasicoDelAnio))

/-- Nunca se devuelve más de lo pagado. -/
theorem devolucion_le_pagado (p : Nat) (t s : Nat) (b : Bool) :
    devolucionIvaMensual p t s b ≤ p := by
  simp only [devolucionIvaMensual]
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

/-- Con el salario básico de 2026 (US$ 482) el tope de consumo es US$ 964. -/
theorem tope_de_consumo_2026 : (salarioBasico 2026).map baseMaximaDeDevolucion = some (usd 964) := by
  decide

/-- Con la tarifa de 15 %, en 2026 se devuelven a lo sumo US$ 144,60 al mes. -/
example : devolucionIvaMensual (usd 200) 15 (usd 482) false = 14460 := by decide

example : devolucionIvaMensual (usd 50) 15 (usd 482) false = usd 50 := by decide

/-- `innumerado-tras-74-1`: "Las personas adultas mayores tendrán derecho a la devolución del IVA
pagado en la adquisición de bienes y servicios de primera necesidad de uso o consumo personal".
La ley no fija la edad; se toma la del Art. 36 de la Constitución (I-304). -/
def derechoADevolucionPorEdad (edad : Nat) : Bool := esAdultoMayor edad

theorem devolucion_desde_65 : derechoADevolucionPorEdad 65 = true := by decide
theorem sin_devolucion_a_los_64 : derechoADevolucionPorEdad 64 = false := by decide

/-- Art. 74: "se cobrará una multa del 100% adicional sobre dichos valores". Quien recibió una
devolución indebida por consumos que no son de primera necesidad reintegra lo recibido y paga la
multa: el doble en total. El `innumerado-tras-74-1` dispone lo mismo. -/
def reintegroConMulta (devueltoIndebidamente : Centavos) : Centavos :=
  devueltoIndebidamente + porcentaje 100 devueltoIndebidamente

theorem reintegro_es_el_doble (x : Nat) : reintegroConMulta x = 2 * x := by
  have h : x * 100 / 100 = x := Nat.mul_div_cancel x (by decide)
  unfold reintegroConMulta porcentaje
  rw [h, Nat.two_mul]

/-- Art. 74: "en un tiempo no mayor a noventa (90) días de presentada su solicitud". Vencido el
término, "se reconocerán los respectivos intereses legales". El modelo recibe los días ya
contados (I-303). -/
def devolucionConIntereses (diasDesdeLaSolicitud : Nat) : Bool := decide (90 < diasDesdeLaSolicitud)

example : devolucionConIntereses 90 = false := by decide
example : devolucionConIntereses 91 = true := by decide

end LeyesEcuador.RegimenTributario
