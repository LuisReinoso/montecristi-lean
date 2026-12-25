import LeyesEcuador.RegimenTributario.RentaSociedades
import LeyesEcuador.RegimenTributario.RentaSectorial

/-!
# Residencia fiscal, paraísos fiscales, partes relacionadas y beneficios (LRTI)

Autor: Daniel Sánchez

Cuándo una persona es residente fiscal, la residencia fiscal temporal, cuándo una jurisdicción
es paraíso fiscal y una sociedad del exterior es controlada (CFC), las partes relacionadas por
parentesco, la imputación de ingresos entre cónyuges, la amortización de intangibles, las
deducciones de la herencia, las exoneraciones por zonas francas e inversiones nuevas y las
rebajas por donaciones.

Las tasas efectivas van en centésimas de punto porcentual para comparar con el 60 %.
-/

namespace LeyesEcuador.RegimenTributario

/-! ## Art. 4.1: residencia fiscal de personas naturales -/

/-- Art. 4.1, literal a): es residente quien permanece en el país "ciento ochenta y tres (183)
días calendario o más, consecutivos o no, en el mismo período fiscal". Literal c): o si el
núcleo de sus intereses está en el Ecuador. Literal d): o si "No haya permanecido en ningún otro
país o jurisdicción más de ciento ochenta y tres (183) días calendario, consecutivos o no, en el
ejercicio impositivo." El literal b) (183 días en doce meses de dos períodos) admite prueba en
contrario y no se modela. -/
def residenteFiscal (diasEnEcuador maxDiasEnOtroPais : Nat) (nucleoEnEcuador : Bool) : Bool :=
  decide (183 ≤ diasEnEcuador) || nucleoEnEcuador || decide (maxDiasEnOtroPais ≤ 183)

/-- Hallazgo: tal como está el literal d), quien no pasó más de 183 días en ningún otro país es
residente aunque no haya pisado el Ecuador. -/
theorem nomada_es_residente : residenteFiscal 0 120 false = true := by decide

/-- Art. 4.1, literal c): el núcleo está en el Ecuador si de aquí obtuvo "el mayor valor de
ingresos con respecto a cualquier otro país" o si "el mayor valor de sus activos esté en el
Ecuador". Se presume con activos en el Ecuador "por un valor mayor a un millón de dólares" y un
vínculo previo (residencia, nacionalidad o representación). -/
def nucleoEnEcuador (ingresosEcuador maxIngresosOtroPais activosEcuador maxActivosOtroPais : Nat)
    (vinculoPrevio : Bool) : Bool :=
  decide (maxIngresosOtroPais < ingresosEcuador) || decide (maxActivosOtroPais < activosEcuador) ||
    (vinculoPrevio && decide (usd 1000000 < activosEcuador))

/-- Art. 4.1, literal b): quien acredita residencia en un paraíso fiscal "mantendrá la calidad de
residente fiscal en Ecuador hasta los cuatro períodos fiscales siguientes a la fecha en que dejó
de cumplir las condiciones", salvo prueba de 183 días allá. -/
def sigueResidentePorParaiso (periodosDesdeQueDejo : Nat) (probo183DiasYNucleo : Bool) : Bool :=
  !probo183DiasYNucleo && decide (periodosDesdeQueDejo ≤ 4)

/-- Art. 4.1, literal c): si lo pagado en el exterior "sea inferior a la tarifa que le hubiere
correspondido pagar en Ecuador de conformidad con la tabla que consta en la presente ley, la
persona natural deberá pagar la diferencia en Ecuador". -/
def diferenciaAPagarEnEcuador (impuestoSegunTabla pagadoAfuera : Nat) : Nat :=
  impuestoSegunTabla - pagadoAfuera

/-! ## Art. 4.1, innumerado: residencia fiscal temporal -/

/-- Art. `innumerado-tras-4.1-1`: la residencia fiscal temporal "tendrá una duración de 5 años".
"La condición para acceder a este régimen es realizar una inversión en inmuebles o en actividades
productivas en el Ecuador de mínimo USD 150.000 o contar con ingresos mensuales probados que no
sean de fuente ecuatoriana de mínimo USD 2.510." "Las condiciones deberán cumplirse en un plazo
comprendido entre el primer día y el día 120". -/
def accedeResidenciaTemporal (nuncaFueResidente : Bool) (inversion ingresosMensualesExterior
    diaDesdeElIngreso : Nat) : Bool :=
  nuncaFueResidente && decide (1 ≤ diaDesdeElIngreso) && decide (diaDesdeElIngreso ≤ 120) &&
    (decide (usd 150000 ≤ inversion) || decide (usd 2510 ≤ ingresosMensualesExterior))

def aniosResidenciaTemporal : Nat := 5

/-- Art. `innumerado-tras-4.1-1`: "pagarán el impuesto a la renta únicamente sobre los ingresos de
fuente ecuatoriana." -/
def baseResidenteTemporal (ingresosEcuador _ingresosExterior : Nat) : Nat := ingresosEcuador

example : accedeResidenciaTemporal true 0 (usd 2510) 30 = true := by decide
example : accedeResidenciaTemporal true (usd 149999) 0 30 = false := by decide

/-! ## Art. 4, innumerado: paraísos fiscales -/

/-- Art. `innumerado-tras-4-1`: "Se considerarán como paraísos fiscales aquellos regímenes o
jurisdicciones en los que se cumplan al menos dos de las siguientes condiciones". La primera es
"Tener una tasa efectiva de impuesto sobre la renta o impuestos de naturaleza idéntica o análoga
inferior a un sesenta por ciento (60%) a la que corresponda en el Ecuador o que dicha tarifa sea
desconocida." `none` es tasa desconocida. -/
def tasaBaja (tasaEfectiva : Option Nat) (tasaEcuador : Nat) : Bool :=
  match tasaEfectiva with
  | none => true
  | some t => decide (t * 100 < 60 * tasaEcuador)

def esParaisoFiscal (tasaEfectiva : Option Nat) (tasaEcuador : Nat)
    (sinActividadSustancial sinIntercambioDeInformacion : Bool) : Bool :=
  let n := (if tasaBaja tasaEfectiva tasaEcuador then 1 else 0) +
    (if sinActividadSustancial then 1 else 0) + (if sinIntercambioDeInformacion then 1 else 0)
  decide (2 ≤ n)

/-- Con la tarifa de sociedades (25 %, 2500 centésimas), una tasa efectiva de 14,99 % es baja y
una de 15 % no. -/
example : tasaBaja (some 1499) 2500 = true ∧ tasaBaja (some 1500) 2500 = false := by decide

/-- Una tasa baja sola no basta. -/
example : esParaisoFiscal (some 0) 2500 false false = false := by decide

/-! ## Art. 51.1: compañía foránea controlada -/

/-- Art. 51.1: es CFC la sociedad sin residencia fiscal en el Ecuador que tenga un beneficiario
final residente con "una participación efectiva igual o mayor al 25% del capital" (sumando las
de partes relacionadas) y "una tasa efectiva de impuesto sobre la renta o impuestos de naturaleza
idéntica o análoga que sea inferior a un sesenta por ciento (60%) a la que corresponda en el
Ecuador, o que dicha tasa sea desconocida." -/
def esCompaniaForaneaControlada (residenteEnEcuador : Bool) (participacionesRelacionadas : List Nat)
    (tasaEfectiva : Option Nat) (tasaEcuador : Nat) : Bool :=
  !residenteEnEcuador && decide (25 ≤ participacionesRelacionadas.sum) &&
    tasaBaja tasaEfectiva tasaEcuador

/-- El umbral de tasa de la CFC es la primera condición de paraíso fiscal: una CFC cumple ya una
de las dos condiciones que hacen falta. -/
theorem cfc_tiene_tasa_baja (r : Bool) (ps : List Nat) (t : Option Nat) (e : Nat)
    (h : esCompaniaForaneaControlada r ps t e = true) : tasaBaja t e = true := by
  simp only [esCompaniaForaneaControlada, Bool.and_eq_true] at h
  exact h.2

/-- Dos socios relacionados con 15 % y 10 % suman el 25 %. -/
example : esCompaniaForaneaControlada false [15, 10] none 2500 = true := by decide

/-! ## Art. 4.3, innumerado: partes relacionadas -/

/-- Art. `innumerado-tras-4.3-1`, numeral 8: son partes relacionadas "Una sociedad respecto de
los cónyuges, parientes hasta el cuarto grado de consanguinidad o segundo de afinidad de los
directivos; administradores; o comisarios de la sociedad." También "a sujetos pasivos que
realicen transacciones con sociedades domiciliadas, constituidas o ubicadas en una jurisdicción
fiscal de menor imposición, o en Paraísos Fiscales." -/
def relacionadaPorParentesco (conyuge : Bool) (gradoConsanguinidad gradoAfinidad : Option Nat) :
    Bool :=
  conyuge || (match gradoConsanguinidad with | some g => decide (g ≤ 4) | none => false) ||
    (match gradoAfinidad with | some g => decide (g ≤ 2) | none => false)

/-- El hermano de un directivo (segundo grado) es parte relacionada. -/
example : relacionadaPorParentesco false (some 2) none = true := by decide

/-! ## Art. 5: ingresos de los cónyuges -/

/-- Art. 5: "Los ingresos de la sociedad conyugal serán imputados a cada uno de los cónyuges en
partes iguales, excepto los provenientes del trabajo en relación de dependencia o como resultado
de su actividad profesional, arte u oficio, que serán atribuidos al cónyuge que los perciba." Y: "las rentas originadas en las actividades empresariales
serán atribuibles al cónyuge que ejerza la administración empresarial, si el otro obtiene rentas
provenientes del trabajo, profesión u oficio o de otra fuente." `atribuidoAlConyuge` reúne lo que va
entero a ese cónyuge: su trabajo, esas rentas empresariales y las de sus bienes propios por
convenio. `ingresosConyugales` no lo incluye. -/
def ingresoImputado (ingresosConyugales atribuidoAlConyuge : Nat) : Nat :=
  ingresosConyugales / 2 + atribuidoAlConyuge

/-- Los dos cónyuges no reciben más que el total. -/
theorem imputacion_no_duplica (c t₁ t₂ : Nat) :
    ingresoImputado c t₁ + ingresoImputado c t₂ ≤ c + t₁ + t₂ := by
  simp only [ingresoImputado]
  omega

/-! ## Art. 12: amortización de intangibles -/

/-- Art. 12: la amortización de intangibles "se efectuará dentro de los plazos previstos en el
respectivo contrato o en un plazo de veinte (20) años". Cuota anual en línea recta. -/
def amortizacionAnualIntangible (costo : Nat) (aniosDelContrato : Option Nat) : Nat :=
  costo / (aniosDelContrato.getD 20)

example : amortizacionAnualIntangible (usd 100000) none = usd 5000 := by decide

/-! ## Art. 36, innumerado: deducciones de la herencia -/

/-- Art. `innumerado-tras-36-1`: a la herencia "se aplicarán únicamente las siguientes
deducciones": los gastos de la última enfermedad y funerales no cubiertos por seguros, "Las deudas
hereditarias inclusive los impuestos" y "Los derechos de albacea que hubieren entrado en funciones
con tenencia de bienes." -/
def baseHerencia (valorBienes gastosNoCubiertos deudas derechosAlbacea : Nat) : Nat :=
  valorBienes - gastosNoCubiertos - deudas - derechosAlbacea

/-- Un sobrino que hereda US$ 200.000 con US$ 40.000 de deudas paga US$ 3.926 más el 10 % de lo
que pasa de US$ 157.053 (I-306). -/
example : impuestoHerencia2026 .otro (baseHerencia (usd 200000) 0 (usd 40000) 0) =
    usd 3926 + porcentaje 10 (usd 160000 - usd 157053) := by
  decide

/-! ## Art. 9, innumerados: zonas francas e inversiones nuevas -/

/-- Art. `innumerado-tras-9-1`: los usuarios de zonas francas "gozarán de una tarifa del cero por
ciento (0%) de Impuesto a la Renta por los cinco (5) primeros años de declaratoria desde el primer
año en que se generen ingresos. Posteriormente, los usuarios operadores y los usuarios gozarán de
una tarifa fija del quince por ciento (15%)". `anio` cuenta desde 0. -/
def tarifaZonaFranca (anio : Nat) : Nat := if anio < 5 then 0 else 15

/-- Art. `innumerado-tras-9-2`: las inversiones en energías renovables, gas natural o hidrógeno
verde "tendrán derecho a la exoneración del impuesto a la renta por 10 años". Art.
`innumerado-tras-9-3`: las de turismo, "por 7 años", si son "de al menos USD 100.000,00" y "al
menos el 10% de los mismos deberán destinarse al turismo rural". En las dos, "La exoneración de
Impuesto a la Renta acumulada no excederá en ningún caso el monto total de la inversión." -/
def exoneracionInversion (anios anio acumuladaPrevia inversion impuesto : Nat) : Nat :=
  if anio < anios then min impuesto (inversion - acumuladaPrevia) else 0

def requisitosTurismo (inversion rural : Nat) : Bool :=
  decide (usd 100000 ≤ inversion) && decide (inversion ≤ 10 * rural)

theorem exoneracion_no_pasa_de_la_inversion (n e a i t : Nat) (h : a ≤ i) :
    a + exoneracionInversion n e a i t ≤ i := by
  simp only [exoneracionInversion]
  split <;> omega

example : requisitosTurismo (usd 100000) (usd 10000) = true ∧
    requisitosTurismo (usd 100000) (usd 9999) = false := by
  decide

/-! ## Art. 10, innumerados: rebajas por donaciones -/

/-- Art. `innumerado-tras-10-3`: las donaciones a la Policía Nacional y Fuerzas Armadas dan "una
rebaja del impuesto a la renta causado del periodo fiscal equivalente al valor de la donación,
con un límite del 30% del impuesto causado, sin derecho a devolución." Art.
`innumerado-tras-10-4`: las donaciones de vivienda de interés social dan "una rebaja equivalente
al cien por ciento (100%) del valor de lo donado, con un límite máximo del treinta por ciento
(30%) del impuesto a la renta causado". -/
def rebajaPorDonacion (donado causado : Nat) : Nat := min donado (porcentaje 30 causado)

/-- Hallazgo: cada rebaja tiene su tope de 30 %, pero la ley no fija un tope conjunto. Con las
dos, un contribuyente puede rebajar el 60 % de su impuesto. -/
theorem dos_rebajas_suman_60 :
    rebajaPorDonacion (usd 50000) (usd 100000) + rebajaPorDonacion (usd 50000) (usd 100000) =
      porcentaje 60 (usd 100000) := by
  decide

end LeyesEcuador.RegimenTributario
