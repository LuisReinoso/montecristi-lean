import LeyesEcuador.RegimenTributario.RentaPersonas
import LeyesEcuador.RegimenTributario.Iva

/-!
# Pagos al exterior, renta CFC, IVA e ICE (LRTI, Arts. 13, 51.5, 55, 56, 59, 72, 76, 77 e innumerados tras los Arts. 66 y 74)

Autor: Daniel Sánchez

Los porcentajes de los pagos al exterior que se deducen sin retención, la
renta de una compañía foránea controlada, los umbrales de tarifa cero del IVA
en envíos postales, cuotas gremiales y alojamiento a turistas, la base del IVA
en importaciones, la devolución del IVA a exportadores y a productoras
audiovisuales, la base imponible del ICE y sus exenciones con umbral.

Los porcentajes se redondean hacia abajo al centavo (I-01). Los umbrales con
"no exceda" o "hasta" incluyen el valor del umbral y se comparan sin
redondear. Los días de plazo son hábiles (Código Tributario, Art. 12,
numeral 2) y llegan ya contados (I-303).
-/

namespace LeyesEcuador.RegimenTributario

/-! ## Art. 13: pagos al exterior deducibles sin retención -/

/-- Art. 13, numeral 4: se deducen sin retención "Las comisiones por
exportaciones que consten en el respectivo contrato y las pagadas para la
promoción del turismo receptivo, sin que excedan del dos por ciento (2%) del
valor de las exportaciones." -/
def comisionDentroDelDosPorCiento (comisiones exportaciones : Centavos) : Bool :=
  decide (100 * comisiones ≤ 2 * exportaciones)

/-- Con US$ 500.000 exportados, hasta US$ 10.000 de comisiones. -/
example : comisionDentroDelDosPorCiento (usd 10000) (usd 500000) = true ∧
    comisionDentroDelDosPorCiento (usd 10000 + 1) (usd 500000) = false := by decide

/-- Art. 13, numeral 6: se deduce sin retención "El 75% de las primas de cesión
o reaseguros contratados con sociedades que no tengan establecimiento
permanente o representación en Ecuador, cuando no superen el porcentaje
señalado por la autoridad reguladora de seguros" y "El 50%" cuando lo superen.
Si la aseguradora está en un paraíso fiscal, "se retendrá en la fuente sobre
el 100% de las primas". Porcentaje de las primas sin retención. -/
def porcentajePrimasSinRetencion (superaElPorcentajeRegulado enParaisoFiscal : Bool) : Nat :=
  if enParaisoFiscal then 0 else if superaElPorcentajeRegulado then 50 else 75

/-- La parte de las primas que se paga sin retención. -/
def primasSinRetencion (primas : Centavos) (supera enParaiso : Bool) : Centavos :=
  porcentaje (porcentajePrimasSinRetencion supera enParaiso) primas

example : primasSinRetencion (usd 1000) false false = usd 750 ∧
    primasSinRetencion (usd 1000) true false = usd 500 ∧
    primasSinRetencion (usd 1000) false true = 0 := by decide

/-- Art. 13, numerales 7 y 8: "Los pagos efectuados por las agencias
internacionales de prensa registradas en la Secretaría de Comunicación del
Estado en el noventa por ciento (90%)" y "El 90% del valor de los contratos de
fletamento de naves para empresas de transporte aéreo o marítimo
internacional". La parte sin retención. -/
def parteSinRetencionPrensaOFletamento (pago : Centavos) : Centavos := porcentaje 90 pago

example : parteSinRetencionPrensaOFletamento (usd 20000) = usd 18000 := by decide

/-! ## Art. 51.5: renta de la compañía foránea controlada -/

/-- Art. 51.5, literal c): la base imponible de la CFC es ingreso gravado del
contribuyente "en la proporción que le corresponda de acuerdo con su
participación efectiva en la CFC". La participación va en centésimas de punto
(10.000 es el 100 %), con redondeo hacia abajo (I-313). -/
def ingresoGravadoPorCFC (baseDeLaCFC : Centavos) (participacionCentesimas : Nat) : Centavos :=
  baseDeLaCFC * participacionCentesimas / 10000

/-- Con el 60 % de una CFC que gana US$ 100.000, se gravan US$ 60.000. -/
example : ingresoGravadoPorCFC (usd 100000) 6000 = usd 60000 := by decide

/-- Art. 51.5, literal c): la pérdida "únicamente podrá disminuirse de la base
imponible positiva declarada en ejercicios fiscales posteriores correspondiente
a la misma Compañía Foránea Controlada que la generó." Se identifica a cada CFC
por un número. -/
def perdidaCFCCompensable (cfcDeLaPerdida cfcDeLaBase ejercicioDeLaPerdida ejercicioDeLaBase : Nat) :
    Bool :=
  decide (cfcDeLaPerdida = cfcDeLaBase ∧ ejercicioDeLaPerdida < ejercicioDeLaBase)

example : perdidaCFCCompensable 1 1 2025 2026 = true ∧ perdidaCFCCompensable 1 2 2025 2026 = false ∧
    perdidaCFCCompensable 1 1 2026 2026 = false := by decide

/-! ## Arts. 55 y 56: umbrales de tarifa cero del IVA -/

/-- Art. 55, numeral 15: tienen tarifa cero los envíos de tráfico postal y
correos rápidos "siempre que el Valor en Aduana del envío sea menor o igual al
equivalente al 5% de la fracción básica desgravada del impuesto a la renta de
personas naturales". El peso y el uso del destinatario se reciben como datos. -/
def envioPostalTarifaCero (valorEnAduana fraccionBasica : Centavos)
    (pesoPermitido usoPersonalSinFinesComerciales : Bool) : Bool :=
  decide (100 * valorEnAduana ≤ 5 * fraccionBasica) && pesoPermitido &&
    usoPersonalSinFinesComerciales

/-- Con la fracción básica de 2026 (US$ 12.208), el envío puede valer hasta
US$ 610,40. -/
example : envioPostalTarifaCero 61040 (fraccionBasicaDesgravada tablaPersonas2026) true true = true ∧
    envioPostalTarifaCero 61041 (fraccionBasicaDesgravada tablaPersonas2026) true true = false := by
  decide

/-- Art. 56, numeral 23: tienen tarifa cero los servicios de cámaras de la
producción, sindicatos y similares "que cobren a sus miembros cánones,
alícuotas o cuotas que no excedan de 1.500 dólares de los Estados Unidos de
América en el año." Por encima, el servicio está gravado; la tarifa aplicable
queda fuera del modelo (I-315). -/
def cuotaGremialTarifaCero (cuotasDelAnio : Centavos) : Bool := decide (cuotasDelAnio ≤ usd 1500)

example : cuotaGremialTarifaCero (usd 1500) = true ∧ cuotaGremialTarifaCero (usd 1500 + 1) = false := by
  decide

/-- Art. 56, numeral 28: tiene tarifa cero el alojamiento a turistas
extranjeros. Es turista extranjero quien entra legalmente, "permanezca en el
país por menos de 90 días y no cuente con residencia temporal o permanente en
el país." Días calendario de permanencia (I-316). -/
def turistaExtranjero (ingresoLegal tieneResidencia : Bool) (diasDePermanencia : Nat) : Bool :=
  ingresoLegal && !tieneResidencia && decide (diasDePermanencia < 90)

example : turistaExtranjero true false 89 = true ∧ turistaExtranjero true false 90 = false ∧
    turistaExtranjero true true 10 = false := by decide

/-! ## Art. 59: base imponible del IVA en importaciones -/

/-- Art. 59: "La base imponible, en las importaciones, es el resultado de sumar
al Valor en Aduana los impuestos, aranceles, tasas, derechos, recargos y otros
gastos que figuren en la declaración de importación." -/
def baseIvaImportacion (valorEnAduana : Centavos) (rubrosDeLaDeclaracion : List Centavos) :
    Centavos :=
  valorEnAduana + rubrosDeLaDeclaracion.sum

/-- La base nunca es menor que el valor en aduana. -/
theorem base_importacion_ge_valor (v : Nat) (r : List Nat) : v ≤ baseIvaImportacion v r :=
  Nat.le_add_right v r.sum

/-- US$ 10.000 en aduana, US$ 1.000 de aranceles y US$ 50 de tasas: base de
US$ 11.050. -/
example : baseIvaImportacion (usd 10000) [usd 1000, usd 50] = usd 11050 := by decide

/-! ## Innumerado tras el Art. 66: IVA de materiales de construcción como gasto -/

/-- Art. `innumerado-tras-66-1`: el IVA no compensado de los materiales de
construcción con tarifa del 5 % se puede registrar "como gasto deducible
únicamente en la declaración de Impuesto a la Renta correspondiente al
ejercicio económico en el que se generaron los respectivos pagos del IVA." -/
def ivaComoGastoDeducible (ejercicioDelPago ejercicioDeLaDeclaracion : Nat) : Bool :=
  decide (ejercicioDelPago = ejercicioDeLaDeclaracion)

example : ivaComoGastoDeducible 2026 2026 = true ∧ ivaComoGastoDeducible 2026 2027 = false := by
  decide

/-! ## Art. 72: devolución del IVA a exportadores -/

/-- Art. 72: el IVA pagado por exportadores les es reintegrado "en un tiempo
no mayor a noventa (90) días". "Se reconocerán intereses si vencido el término
antes indicado no se hubiese reembolsado el IVA reclamado." Es la misma regla
que el Art. 74 (I-303). -/
def devolucionExportadorConIntereses (diasDesdeLaSolicitud : Nat) : Bool :=
  devolucionConIntereses diasDesdeLaSolicitud

theorem exportador_como_discapacidad (d : Nat) :
    devolucionExportadorConIntereses d = devolucionConIntereses d := rfl

/-- Art. 72: "De detectarse falsedad en la información, el responsable será
sancionado con una multa equivalente al doble del valor con el que se pretendió
perjudicar al fisco." -/
def multaPorFalsedadEnExportacion (valorPretendido : Centavos) : Centavos := 2 * valorPretendido

/-- La multa es igual a lo que reintegra con multa quien recibió una devolución
indebida del Art. 74. -/
theorem multa_exportador_igual_art74 (x : Nat) :
    multaPorFalsedadEnExportacion x = reintegroConMulta x := (reintegro_es_el_doble x).symm

/-- Art. 72: el reintegro "no es aplicable a la actividad petrolera" ni a otra
actividad de recursos no renovables, "excepto en exportaciones mineras, en las
que será aplicable el reintegro del IVA pagado por los periodos correspondientes
al 1 de enero de 2018 en adelante". -/
inductive ActividadExportadora where
  | petrolera
  | otraNoRenovable
  | minera
  | otra
  deriving DecidableEq, Repr

/-- El exportador tiene derecho al reintegro del IVA del año dado. -/
def reintegroAlExportador (a : ActividadExportadora) (anioDelIva : Nat) : Bool :=
  match a with
  | .petrolera => false
  | .otraNoRenovable => false
  | .minera => decide (2018 ≤ anioDelIva)
  | .otra => true

example : reintegroAlExportador .minera 2018 = true ∧ reintegroAlExportador .minera 2017 = false ∧
    reintegroAlExportador .petrolera 2026 = false := by decide

/-! ## Innumerado tras el Art. 74: producción audiovisual -/

/-- Art. `innumerado-tras-74-2`: las productoras audiovisuales que ruedan en el
Ecuador "tienen derecho a que el 50% del impuesto al valor agregado, pagado en
gastos de desarrollo, pre-producción y post producción" les sea reintegrado.
"No están abarcadas en este incentivo, las sociedades que se dediquen a las
actividades de programación y transmisión aún cuando tengan a su cargo
actividades de producción." -/
def devolucionIvaAudiovisual (ivaPagado : Centavos) (programaOTransmite : Bool) : Centavos :=
  if programaOTransmite then 0 else porcentaje 50 ivaPagado

example : devolucionIvaAudiovisual (usd 3000) false = usd 1500 ∧
    devolucionIvaAudiovisual (usd 3000) true = 0 := by decide

/-! ## Art. 76: base imponible del ICE -/

/-- Art. 76, numeral 2: "El precio de venta del fabricante menos el IVA y el
ICE más un treinta por ciento (30%) de margen mínimo de comercialización". El
numeral 3 suma el mismo margen al precio ex aduana. -/
def precioConMargenMinimo (precioSinImpuestos : Centavos) : Centavos :=
  precioSinImpuestos + porcentaje 30 precioSinImpuestos

/-- Art. 76: la base calculada con el precio de venta al público sugerido "no
será inferior al resultado de incrementar al precio de venta del fabricante,
menos el IVA y el ICE o al precio ex aduana, más un treinta por ciento (30%) de
margen mínimo de comercialización". -/
def baseIceConPVP (pvpSinImpuestos precioDelFabricanteSinImpuestos : Centavos) : Centavos :=
  max pvpSinImpuestos (precioConMargenMinimo precioDelFabricanteSinImpuestos)

theorem base_pvp_no_baja_del_margen (p f : Nat) : precioConMargenMinimo f ≤ baseIceConPVP p f :=
  Nat.le_max_right _ _

/-- Un PVP sugerido de US$ 100 para un producto que el fabricante vende en
US$ 90 no basta: la base es US$ 117. -/
example : baseIceConPVP (usd 100) (usd 90) = usd 117 := by decide

/-- Art. 76, numeral 11: para el alcohol "la base imponible corresponderá al
total de litros vendidos o importados, multiplicado por su grado alcohólico".
Los litros en mililitros y el grado en centésimas; el resultado en mililitros
de alcohol puro, redondeado hacia abajo. -/
def baseIceAlcohol (mililitros gradoCentesimas : Nat) : Nat := mililitros * gradoCentesimas / 10000

example : baseIceAlcohol 1000000 4000 = 400000 := by decide

/-- Art. 76, numeral 12, literal b: la tarifa ad valorem de las bebidas
alcohólicas se aplica cuando el precio "supere el valor de cuatro coma setenta y
dos dólares de los Estados Unidos de América (USD$4,72) por litro de bebida
alcohólica", "sobre el excedente que resulte del precio de venta del fabricante
o ex aduana, menos el valor antes referido por litro". Para micro y pequeñas
empresas y la economía popular y solidaria que usen alcoholes nacionales, solo
"siempre que su precio de venta del fabricante o ex aduana supere dos veces el
límite señalado en este artículo". El umbral lo ajusta el SRI cada año; es un
parámetro. Base ad valorem por litro. -/
def baseAdValoremPorLitro (precioPorLitro umbral : Centavos) (pequenaConAlcoholNacional : Bool) :
    Centavos :=
  if pequenaConAlcoholNacional && decide (precioPorLitro ≤ 2 * umbral) then 0
  else precioPorLitro - umbral

/-- Con el umbral de US$ 4,72: una bebida de US$ 10 por litro tributa sobre
US$ 5,28; si la hace una pequeña empresa con alcohol nacional, sobre nada hasta
US$ 9,44. -/
example : baseAdValoremPorLitro 1000 472 false = 528 ∧ baseAdValoremPorLitro 900 472 true = 0 ∧
    baseAdValoremPorLitro 1000 472 true = 528 := by decide

/-! ## Art. 77: exenciones del ICE con umbral -/

/-- Art. 77, numeral 1: la exención del alcohol y las bebidas de productos
agropecuarios nacionales no se aplica a las que "contengan menos del setenta
por ciento ( 70%) de ingredientes nacionales". -/
def alcoholNacionalExento (cupoObtenido : Bool) (ingredientesNacionalesPorciento : Nat) : Bool :=
  cupoObtenido && decide (70 ≤ ingredientesNacionalesPorciento)

/-- Art. 77, numeral 8: los deportistas que importen armas deportivas exentas
"no podrán venderlas o enajenarlas durante cinco (5) años". Meses desde la
importación o adquisición (I-302). -/
def armaDeportivaEnajenable (mesesDesdeLaAdquisicion : Nat) (autorizada : Bool) : Bool :=
  autorizada || decide (60 ≤ mesesDesdeLaAdquisicion)

/-- Art. 77, numeral 11: están exentas las camionetas y otros vehículos "cuya
base imponible, según lo previsto en el artículo 76 de esta Ley, sea de hasta
treinta mil dólares de los Estados Unidos de América (USD $30.000,00)" de
adquirentes inscritos en programas de transporte comunitario y rural. "Esta
exoneración aplicará a razón de un vehículo por sujeto pasivo". -/
def vehiculoRuralExento (baseImponible : Centavos) (inscrito : Bool) (vehiculosYaExonerados : Nat) :
    Bool :=
  decide (baseImponible ≤ usd 30000) && inscrito && decide (vehiculosYaExonerados = 0)

example : vehiculoRuralExento (usd 30000) true 0 = true ∧
    vehiculoRuralExento (usd 30000) true 1 = false ∧
    vehiculoRuralExento (usd 30000 + 1) true 0 = false := by decide

/-- Art. 77, numeral 12: están exentas las fundas plásticas que "contengan como
mínimo la adición del cincuenta por ciento (50%) de materia prima reciclada post
consumo". Y el numeral 14: "Jugos con contenido natural mayor al 50%." Los dos
porcentajes en enteros. -/
def fundaRecicladaExenta (recicladoPorciento : Nat) (certificada : Bool) : Bool :=
  decide (50 ≤ recicladoPorciento) && certificada

/-- Art. 77, numeral 14: el jugo está exento con más del 50 % de contenido
natural; con el 50 % exacto, no. -/
def jugoExento (contenidoNaturalPorciento : Nat) : Bool := decide (50 < contenidoNaturalPorciento)

/-- La funda con 50 % reciclado está exenta; el jugo con 50 % natural, no. -/
example : fundaRecicladaExenta 50 true = true ∧ jugoExento 50 = false ∧ jugoExento 51 = true := by
  decide

end LeyesEcuador.RegimenTributario
