import LeyesEcuador.RegimenTributario.RentaPersonas
import LeyesEcuador.Constitucion.AdultosMayores
import LeyesEcuador.CodigoTrabajo.Indemnizaciones

/-!
# Exenciones del impuesto a la renta (LRTI, Art. 9)

Autor: Daniel Sánchez

Requisitos y montos de las exenciones que se pueden calcular: fondos inmobiliarios, décimos,
indemnizaciones laborales, personas adultas mayores y con discapacidad, venta ocasional de
inmuebles y depósitos a plazo. La indemnización exenta se calcula con el Código del Trabajo.

El Art. 9 numera sus exenciones con "(...) (1)", "(...) (2)" y "(...) (3)" entre los numerales
11 y 12; aquí se nombran así.
-/

namespace LeyesEcuador.RegimenTributario

open Constitucion

/-! ## Art. 9, numeral 1: fondos y fideicomisos inmobiliarios -/

/-- Datos de una sociedad, fondo o fideicomiso cuya única actividad es invertir en inmuebles. -/
structure VehiculoInmobiliario where
  /-- Los inmuebles no se transfirieron y los títulos están en el catastro y en bolsa. -/
  inscritoYSinTransferir : Bool
  /-- Beneficiarios, sin contar las partes relacionadas. -/
  beneficiarios : Nat
  /-- La mayor participación de un beneficiario, en puntos porcentuales. -/
  mayorParticipacion : Nat
  /-- Distribuyó todos los dividendos del ejercicio. -/
  distribuyoTodo : Bool
  deriving Repr

/-- Art. 9, numeral 1, literal b: "tengan como mínimo cincuenta (50) beneficiarios de derechos
representativos de capital, de los cuales ninguno sea titular de forma directa o indirecta del
cuarenta y nueve por ciento (49%) o más del patrimonio." Con los literales a y c. -/
def inmobiliarioExento (v : VehiculoInmobiliario) : Bool :=
  v.inscritoYSinTransferir && decide (50 ≤ v.beneficiarios) && decide (v.mayorParticipacion < 49) &&
    v.distribuyoTodo

/-- Con cincuenta beneficiarios nadie llega a tener el 49 %: el literal b se cumple con reparto
parejo. -/
example : inmobiliarioExento ⟨true, 50, 2, true⟩ = true := by decide
example : inmobiliarioExento ⟨true, 49, 2, true⟩ = false := by decide
example : inmobiliarioExento ⟨true, 80, 49, true⟩ = false := by decide

/-! ## Art. 9, "(...) (1)" y "(...) (3)": décimos e indemnizaciones -/

/-- Art. 9, "(...) (1)": "Las Décima Tercera y Décima Cuarta Remuneraciones" están exentas. Lo
que entra a la base es el ingreso sin ellas. -/
def ingresoGravadoSinDecimos (ingresoTotal decimoTercero decimoCuarto : Nat) : Nat :=
  ingresoTotal - decimoTercero - decimoCuarto

/-- Art. 9, "(...) (3)": están exentos los valores por "bonificación de desahucio e
indemnización por despido intempestivo, en la parte que no exceda a lo determinado por el Código
de Trabajo." Y "Toda bonificación e indemnización que sobrepase los valores determinados en el
Código del Trabajo, aunque esté prevista en los contratos colectivos causará el impuesto a la
renta." Parte exenta de lo recibido. -/
def indemnizacionExenta (recibido legal : Nat) : Nat := min recibido legal

/-- Parte gravada de lo recibido. -/
def indemnizacionGravada (recibido legal : Nat) : Nat := recibido - legal

/-- Lo exento y lo gravado suman lo recibido. -/
theorem indemnizacion_se_reparte (r l : Nat) :
    indemnizacionExenta r l + indemnizacionGravada r l = r := by
  simp only [indemnizacionExenta, indemnizacionGravada]
  omega

/-- Lo legal es la liquidación del Art. 188 del Código del Trabajo: indemnización más
bonificación por desahucio (`CodigoTrabajo.liquidacionDespido`). -/
def exencionPorDespido (recibido remuneracion diasServicio : Nat) : Nat :=
  indemnizacionExenta recibido (CodigoTrabajo.liquidacionDespido remuneracion diasServicio)

/-- Quien recibe exactamente lo que manda el Código del Trabajo no paga nada por ello. -/
theorem liquidacion_legal_exenta (r d : Nat) :
    exencionPorDespido (CodigoTrabajo.liquidacionDespido r d) r d =
      CodigoTrabajo.liquidacionDespido r d := by
  simp [exencionPorDespido, indemnizacionExenta]

/-- Una mejora por acuerdo (Art. 188 del Código del Trabajo) tributa en lo que excede la ley: la
exención se queda en lo legal. -/
theorem mejora_tributa (l a : Nat) (h : l ≤ a) :
    indemnizacionExenta (CodigoTrabajo.indemnizacionFinal l a false) l = l := by
  rw [CodigoTrabajo.acuerdo_mejor_se_respeta h]
  simp [indemnizacionExenta, h]

/-- El ejemplo del Código del Trabajo: salario de US$ 482, cuatro años y veinte días. Si el
empleador paga US$ 3.500, quedan gravados US$ 601,40. -/
example : indemnizacionGravada (usd 3500) (CodigoTrabajo.liquidacionDespido (usd 482) (4 * 365 + 20)) =
    60140 := by decide

/-! ## Art. 9, numeral 12: personas adultas mayores y con discapacidad -/

/-- Art. 9, numeral 12: "Están exentos los ingresos percibidos por personas mayores de sesenta y
cinco años de edad, en un monto equivalente a una fracción básica gravada con tarifa cero de
impuesto a la renta". "Los obtenidos por personas con discapacidad, debidamente calificadas por
el organismo competente, hasta por un monto equivalente al doble de la fracción básica". Y "Las
exoneraciones previstas en este numeral no podrán aplicarse simultáneamente; en esos casos se
podrá aplicar la exención más beneficiosa para el contribuyente." La edad se lee como en el
Art. 36 de la Constitución (I-307). -/
def exencionNumeral12 (fraccionBasica edad : Nat) (conDiscapacidad : Bool) : Nat :=
  max (if esAdultoMayor edad then fraccionBasica else 0)
    (if conDiscapacidad then 2 * fraccionBasica else 0)

/-- Nunca pasa del doble de la fracción básica: las dos exenciones no se suman. -/
theorem exencion12_le_doble (f e : Nat) (d : Bool) : exencionNumeral12 f e d ≤ 2 * f := by
  simp only [exencionNumeral12]
  split <;> split <;> omega

/-- Una persona adulta mayor con discapacidad recibe la exención por discapacidad. -/
theorem adulto_mayor_con_discapacidad (f e : Nat) (h : esAdultoMayor e = true) :
    exencionNumeral12 f e true = 2 * f := by
  simp only [exencionNumeral12, h, ↓reduceIte]
  omega

/-- Con la fracción básica de 2026: US$ 12.208 desde los 65 años, US$ 24.416 con discapacidad. -/
example : exencionNumeral12 (fraccionBasicaDesgravada tablaPersonas2026) 65 false = usd 12208 := by
  decide
example : exencionNumeral12 (fraccionBasicaDesgravada tablaPersonas2026) 64 false = 0 := by decide
example : exencionNumeral12 (fraccionBasicaDesgravada tablaPersonas2026) 70 true = usd 24416 := by
  decide

/-! ## Art. 9, numerales 14 y 15.1: inmuebles y depósitos a plazo -/

/-- Art. 9, numeral 14: la enajenación ocasional de inmuebles está exenta y "Esta disposición
será aplicable hasta por dos (2) enajenaciones por año." Si la venta número `n` del año
(contando desde 1) está exenta. -/
def enajenacionOcasionalExenta (ordinalEnElAnio : Nat) (esDelGiroOrdinario : Bool) : Bool :=
  !esDelGiroOrdinario && decide (1 ≤ ordinalEnElAnio) && decide (ordinalEnElAnio ≤ 2)

example : enajenacionOcasionalExenta 2 false = true := by decide
example : enajenacionOcasionalExenta 3 false = false := by decide

/-- Art. 9, numeral 15.1: "los depósitos a plazo fijo e inversiones en renta fija deberán
emitirse a un plazo de 180 días calendario o más, y permanecer en posesión del tenedor que se
beneficia de la exoneración por lo menos 180 días de manera continua." Tampoco aplica si el
perceptor es deudor de la institución (salvo por tarjetas de crédito), institución financiera o
parte relacionada. -/
def rendimientoPlazoFijoExento (diasDelPlazo diasDeTenencia : Nat)
    (deudorPorOtraCosaQueTarjeta institucionFinancieraORelacionada : Bool) : Bool :=
  decide (180 ≤ diasDelPlazo) && decide (180 ≤ diasDeTenencia) && !deudorPorOtraCosaQueTarjeta &&
    !institucionFinancieraORelacionada

example : rendimientoPlazoFijoExento 180 180 false false = true := by decide
example : rendimientoPlazoFijoExento 179 365 false false = false := by decide
example : rendimientoPlazoFijoExento 360 360 true false = false := by decide

end LeyesEcuador.RegimenTributario
