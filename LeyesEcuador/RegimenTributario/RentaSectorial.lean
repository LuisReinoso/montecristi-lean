import LeyesEcuador.RegimenTributario.Rimpe
import LeyesEcuador.RegimenTributario.RentaSociedades

/-!
# Contabilidad, utilidades en ventas, impuestos únicos y bases presuntas (LRTI, Arts. 19 a 35.7)

Autor: Daniel Sánchez

Quién lleva contabilidad, cómo se calcula la utilidad en la venta de activos y acciones, los
impuestos únicos del banano y de las actividades agropecuarias, las bases presuntas de la
construcción, la urbanización, el transporte internacional y los seguros, y el impuesto a los
operadores de pronósticos deportivos.

Las tarifas con centésimas (1,25 %, 1,4 %) van en centésimas de punto porcentual.
-/

namespace LeyesEcuador.RegimenTributario

/-! ## Art. 19: contabilidad -/

/-- Art. 19: "Todas las sociedades están obligadas a llevar contabilidad". "También lo estarán las
personas naturales y sucesiones indivisas cuyos ingresos brutos del ejercicio fiscal inmediato
anterior, sean mayores a trescientos mil" dólares, o cuyo capital o gastos superen los límites
del reglamento. -/
def topeContabilidad : Nat := usd 300000

def obligadoAContabilidad (sociedad : Bool) (ingresosBrutosAnteriores : Nat)
    (superaLimitesDelReglamento : Bool) : Bool :=
  sociedad || decide (topeContabilidad < ingresosBrutosAnteriores) || superaLimitesDelReglamento

/-- El tope de la contabilidad es el mismo del RIMPE (Art. 97.3). -/
theorem tope_contabilidad_igual_rimpe : topeContabilidad = topeRimpe := rfl

/-! ## Art. 26 e innumerado: utilidad en ventas -/

/-- Art. 26: "La utilidad o pérdida en la transferencia de activos sujetos a depreciación se
establecerá restando del precio de venta del bien el costo reajustado del mismo, una vez deducido
de tal costo la depreciación acumulada." La utilidad en predios rústicos resta "el costo del
mismo, incluyendo mejoras". Devuelve la utilidad; la pérdida es la resta inversa. -/
def utilidadActivoDepreciable (precio costoReajustado depreciacionAcumulada : Nat) : Nat :=
  precio - (costoReajustado - depreciacionAcumulada)

def utilidadPredioRustico (precio costo mejoras : Nat) : Nat := precio - (costo + mejoras)

/-- Una máquina de US$ 10.000 depreciada en US$ 8.000 y vendida en US$ 3.000 deja una utilidad
de US$ 1.000. -/
example : utilidadActivoDepreciable (usd 3000) (usd 10000) (usd 8000) = usd 1000 := by decide

/-- Art. `innumerado-tras-26-1`: "El ingreso gravable corresponderá al valor real de la
enajenación. El costo deducible será el valor nominal, el valor de adquisición, o el valor
patrimonial proporcional de las acciones". "También serán deducibles los gastos directamente
relacionados con la enajenación". -/
def utilidadEnAcciones (valorReal costo gastos : Nat) : Nat := valorReal - costo - gastos

/-- Con el impuesto único del 10 % (innumerado tras el Art. 37), vender en US$ 500.000 acciones
que costaron US$ 300.000, con US$ 10.000 de gastos, paga US$ 19.000. -/
example :
    impuestoUnicoAcciones false (utilidadEnAcciones (usd 500000) (usd 300000) (usd 10000)) =
      usd 19000 := by
  decide

/-! ## Art. 27: banano -/

/-- Art. 27, numeral 1: en la venta local la tarifa "será de hasta el dos por ciento (2%) del
valor de facturación de las ventas brutas". Por decreto puede fijarse "dentro de un rango de
entre el uno coma veinte y cinco por ciento (1,25%) y el dos por ciento (2%)". "Esta tarifa podrá
ser reducida hasta el uno por ciento (1%) para el segmento de microproductores y actores de la
economía popular y solidaria cuyos montos de ingresos brutos anuales no superen el doble del monto
de ingresos establecido para la obligación de llevar contabilidad", o para quien tenga el
certificado de buenas prácticas agrícolas. En centésimas de punto. -/
def tarifaBananoLocalPermitida (tarifa ingresosBrutos : Nat)
    (esMicroproductorOEPS certificadoBuenasPracticas : Bool) : Bool :=
  let minimo :=
    if (esMicroproductorOEPS && decide (ingresosBrutos ≤ 2 * topeContabilidad)) ||
        certificadoBuenasPracticas then 100
    else 125
  decide (minimo ≤ tarifa) && decide (tarifa ≤ 200)

/-- Un microproductor puede pagar 1 % solo si factura hasta US$ 600.000; quien no lo es, ni
con ventas menores. -/
example : tarifaBananoLocalPermitida 100 (usd 600000) true false = true ∧
    tarifaBananoLocalPermitida 100 (usd 600000 + 1) true false = false ∧
    tarifaBananoLocalPermitida 100 (usd 100000) false false = false := by
  decide

/-- Art. 27, numeral 2: en la exportación "la tarifa aplicada será del tres por ciento tres por
ciento (3%) del valor de facturación de exportación (FOB), restando el Precio Mínimo de
Sustentación" "o el precio de compra pagado por el exportador al productor si este fuese mayor".
"En exportaciones con precios CIF, se restará también el costo del flete y del seguro". -/
def impuestoBananoExportacion (valorFacturado fleteYSeguro precioMinimo precioDeCompra : Nat) : Nat :=
  porcentaje 3 (valorFacturado - fleteYSeguro - max precioMinimo precioDeCompra)

/-- Pagar más al productor baja el impuesto del exportador. -/
theorem pagar_mas_al_productor_baja_el_impuesto (v f m c₁ c₂ : Nat) (h : c₁ ≤ c₂) :
    impuestoBananoExportacion v f m c₂ ≤ impuestoBananoExportacion v f m c₁ := by
  simp only [impuestoBananoExportacion, porcentaje, Centavos]
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_right
  have : max m c₁ ≤ max m c₂ := by simp only [Nat.max_def]; split <;> split <;> omega
  omega

/-! ## Art. 27.1: actividades agropecuarias -/

/-- Art. 27.1: "Los ingresos provenientes de actividades agropecuarias en la etapa de producción
y/o comercialización local o que se exporten, podrán acogerse a un impuesto a la renta único
conforme las siguientes tablas". Producción y comercialización local, con tarifa marginal en
centésimas de punto. -/
def impuestoAgropecuarioLocal (i : Nat) : Nat :=
  if i ≤ usd 20000 then 0
  else if i ≤ usd 300000 then (i - usd 20000) * 100 / 10000
  else if i ≤ usd 1000000 then usd 2800 + (i - usd 300000) * 140 / 10000
  else if i ≤ usd 5000000 then usd 12600 + (i - usd 1000000) * 160 / 10000
  else usd 76600 + (i - usd 5000000) * 180 / 10000

/-- Art. 27.1: tabla de exportación. -/
def impuestoAgropecuarioExportacion (i : Nat) : Nat :=
  if i ≤ usd 300000 then i * 130 / 10000
  else if i ≤ usd 1000000 then usd 3900 + (i - usd 300000) * 160 / 10000
  else if i ≤ usd 5000000 then usd 15100 + (i - usd 1000000) * 180 / 10000
  else usd 87100 + (i - usd 5000000) * 200 / 10000

/-- Las dos tablas empalman: el impuesto a la fracción básica de cada tramo es lo que deja el
anterior. -/
theorem tablas_agropecuarias_empalman :
    impuestoAgropecuarioLocal (usd 300000) = usd 2800 ∧
      impuestoAgropecuarioLocal (usd 1000000) = usd 12600 ∧
      impuestoAgropecuarioLocal (usd 5000000) = usd 76600 ∧
      impuestoAgropecuarioExportacion (usd 300000) = usd 3900 ∧
      impuestoAgropecuarioExportacion (usd 1000000) = usd 15100 ∧
      impuestoAgropecuarioExportacion (usd 5000000) = usd 87100 := by
  decide

/-- Exportar nunca paga menos que vender en el mercado local por los mismos ingresos: la tabla
local exonera los primeros US$ 20.000 y sus tarifas son menores. -/
theorem exportar_paga_al_menos_lo_local (i : Nat) :
    impuestoAgropecuarioLocal i ≤ impuestoAgropecuarioExportacion i := by
  unfold impuestoAgropecuarioLocal impuestoAgropecuarioExportacion
  repeat' split
  all_goals simp only [usd] at *
  all_goals omega

/-- Art. 27.1: "El impuesto resultante de la aplicación de las tablas precedentes, para establecer
el impuesto único a pagar, no será inferior al retenido en la fuente." -/
def impuestoAgropecuarioAPagar (exporta : Bool) (ingresos retenido : Nat) : Nat :=
  max retenido
    (if exporta then impuestoAgropecuarioExportacion ingresos else impuestoAgropecuarioLocal ingresos)

/-! ## Arts. 28, 29, 31, 32 y 34: bases presuntas -/

/-- Art. 28: sin contabilidad o con una que no se ajusta, en contratos de construcción "se
presumirá que la base imponible es igual al 15% del total del contrato." -/
def basePresuntaConstruccion (totalDelContrato : Nat) : Nat := porcentaje 15 totalDelContrato

/-- Art. 29: en urbanización y lotización sin contabilidad "se presumirá que la base imponible es
el 30% del monto de ventas efectuadas en el ejercicio." -/
def basePresuntaUrbanizacion (ventas : Nat) : Nat := porcentaje 30 ventas

/-- Art. 29: el impuesto municipal a la utilidad y plusvalía es crédito tributario, pero "no será
mayor, bajo ningún concepto, al impuesto establecido por esta Ley." -/
def creditoPorPlusvalia (pagadoAlMunicipio impuestoLrti : Nat) : Nat :=
  min pagadoAlMunicipio impuestoLrti

/-- Art. 31: para el transporte internacional "Se considerará como base imponible el 2% de estos
ingresos." -/
def baseTransporteInternacional (ingresosBrutos : Nat) : Nat := porcentaje 2 ingresosBrutos

/-- Art. 32: el impuesto por seguros contratados en el exterior se liquida "sobre una base
imponible equivalente a la cuarta parte del importe de la prima pagada"; con un paraíso fiscal,
"la retención en la fuente se efectuará sobre el total del importe de la prima pagada." -/
def baseSegurosExterior (enParaisoFiscal : Bool) (prima : Nat) : Nat :=
  if enParaisoFiscal then prima else prima / 4

/-- Con la tarifa de sociedades, un seguro en el exterior paga 6,25 % de la prima, y 25 % si la
aseguradora está en un paraíso fiscal. -/
example : porcentaje tarifaSociedades (baseSegurosExterior false (usd 10000)) = usd 625 ∧
    porcentaje tarifaSociedades (baseSegurosExterior true (usd 10000)) = usd 2500 := by
  decide

/-- La base presunta de la construcción (15 %) es la mitad de la de urbanización (30 %). -/
theorem construccion_mitad_de_urbanizacion (v : Nat) :
    basePresuntaConstruccion v ≤ basePresuntaUrbanizacion v := by
  simp only [basePresuntaConstruccion, basePresuntaUrbanizacion, porcentaje, Centavos]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by decide))

/-- Art. 34: "El impuesto resultante de la aplicación de la determinación presuntiva no será
inferior al retenido en la fuente." -/
def impuestoPresuntivo (calculado retenido : Nat) : Nat := max calculado retenido

/-! ## Arts. 35.5 y 35.7: operadores de pronósticos deportivos -/

/-- Art. 35.5: "La base imponible estará constituida por el total de los ingresos generados,
incluyendo comisiones, menos el total de los premios pagados en ese mismo periodo, siempre que se
haya practicado la retención al momento del pago del premio". Art. 35.7: "La tarifa del Impuesto a
la Renta Único a los Operadores de Pronósticos Deportivos será del 15%." -/
def impuestoOperadorPronosticos (ingresos premios : Nat) (retuvoEnLosPremios : Bool) : Nat :=
  porcentaje 15 (if retuvoEnLosPremios then ingresos - premios else ingresos)

/-- El operador y el ganador pagan la misma tarifa del 15 % (Art. 36, literal c). -/
theorem operador_y_ganador_misma_tarifa (p : Nat) :
    impuestoOperadorPronosticos p 0 false = impuestoPremioPronosticos p := rfl

end LeyesEcuador.RegimenTributario
