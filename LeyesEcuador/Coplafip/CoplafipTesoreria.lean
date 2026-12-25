import LeyesEcuador.Constitucion.FinanzasPublicas

/-!
# Contabilidad y tesorería (COPLAFIP, Arts. 152 a 156, 159, 163 a 165, 167 a 171 y 174)

Autor: Daniel Sánchez

Cuándo se registra y cuándo se atrasa un pago, los límites de las Notas del
Tesoro, qué dinero vuelve a la Cuenta Única y qué información financiera puede
quedar reservada.
-/

namespace LeyesEcuador.Coplafip

open Constitucion

/-! ## Arts. 152 a 154: registro contable -/

/-- Art. 152: si no llega la información, el ente rector "suspenderá la asignación de recursos y/o
transferencias desde el Presupuesto General del Estado, luego de 60 días de finalizado el mes del
cual no se ha enviado la información." -/
def debeSuspenderTransferencias (envioLaInformacion : Bool) (diasDesdeElFinDelMes : Nat) : Bool :=
  !envioLaInformacion && decide (60 < diasDesdeElFinDelMes)

example : debeSuspenderTransferencias false 60 = false := by decide
example : debeSuspenderTransferencias false 61 = true := by decide

/-- Art. 153: "Los hechos económicos se contabilizarán en la fecha que ocurran, dentro de cada
período mensual; no se anticiparán ni postergarán los registros respectivos." Días numerados
desde una fecha común. -/
def registroOportuno (diaDelHecho diaDelRegistro : Nat) : Bool := diaDelHecho == diaDelRegistro

/-- Un gasto del Estado: año en que nació la obligación, año en que se pagó y monto. -/
structure Gasto where
  anioDevengado : Nat
  anioPagado : Option Nat
  monto : Nat
  deriving Repr, DecidableEq

/-- Art. 154: en la ejecución presupuestaria son gastos "las obligaciones derivadas de la recepción de
bienes y servicios adquiridos por la autoridad competente", según "el principio contable del
devengado". -/
def gastoDevengado (anio : Nat) (gs : List Gasto) : Nat :=
  ((gs.filter (·.anioDevengado == anio)).map (·.monto)).sum

/-- Art. 154: "constituirán egresos de caja los pagos que se realicen durante el ejercicio, cualquiera
sea la fecha en que hubiera nacido la obligación, incluyendo las salidas de dinero en calidad de
anticipos." -/
def egresoDeCaja (anio : Nat) (gs : List Gasto) : Nat :=
  ((gs.filter (·.anioPagado == some anio)).map (·.monto)).sum

/-- Art. 155: las obligaciones pendientes "Son aquellas que quedaren pendientes de pago al 31 de
diciembre de cada año." Devengadas hasta ese año y no pagadas en él ni antes. -/
def pendientesDePago (anio : Nat) (gs : List Gasto) : Nat :=
  ((gs.filter (fun g => decide (g.anioDevengado ≤ anio) &&
    match g.anioPagado with
    | none => true
    | some p => decide (anio < p))).map (·.monto)).sum

/-- Dejar de pagar baja el egreso de caja del año y no el gasto devengado: la diferencia aparece
como obligación pendiente. -/
example :
    let gs : List Gasto := [⟨2026, some 2026, 700⟩, ⟨2026, some 2027, 200⟩, ⟨2026, none, 100⟩]
    gastoDevengado 2026 gs = 1000 ∧ egresoDeCaja 2026 gs = 700 ∧
      pendientesDePago 2026 gs = 300 ∧ egresoDeCaja 2027 gs = 200 := by decide

/-! ## Atrasos (innumerado tras el Art. 155) -/

/-- `innumerado-tras-155-1`: si el vencimiento no lo fijan la ley, un acto administrativo válido ni el
contrato, "el plazo para el vencimiento será de noventa (90) días desde la fecha de
devengamiento". `fijado` es el plazo acordado, si lo hay. -/
def plazoDeVencimiento (fijado : Option Nat) : Nat := fijado.getD 90

/-- `innumerado-tras-155-1`: son atrasos las obligaciones "en las cuales no se ha efectuado el pago
hasta la fecha de su vencimiento." -/
def estaEnAtraso (pagada : Bool) (fijado : Option Nat) (diasDesdeElDevengo : Nat) : Bool :=
  !pagada && decide (plazoDeVencimiento fijado < diasDesdeElDevengo)

example : estaEnAtraso false none 90 = false := by decide
example : estaEnAtraso false none 91 = true := by decide

/-- El contrato puede dar un plazo más largo que los noventa días. -/
example : estaEnAtraso false (some 120) 91 = false := by decide

/-! ## Arts. 156 y 159 -/

/-- Art. 156: las unidades de contabilidad "conservarán durante siete años los registros financieros
junto con los documentos de sustento correspondientes". Los años se cuentan desde el registro
(I-1712). -/
def debeConservarse (aniosCompletosDesdeElRegistro : Nat) : Bool :=
  decide (aniosCompletosDesdeElRegistro < 7)

example : debeConservarse 6 = true := by decide
example : debeConservarse 7 = false := by decide

/-- Los documentos duran más que los cinco años que hacen falta para dar de baja una obligación
(Art. 117): cuando se puede dar de baja, todavía tienen que existir los soportes. -/
theorem soportes_sobreviven_a_la_baja : debeConservarse 5 = true := rfl

/-- Art. 159: el ente rector "publicará semestralmente la información consolidada del Sector Público no
Financiero". Meses desde la publicación anterior. -/
def publicacionConsolidadaAlDia (meses : Nat) : Bool := decide (meses ≤ 6)

/-- El semestre se cuenta como en el Art. 296 de la Constitución. -/
theorem semestre_conforme_296 (m : Nat) : publicacionConsolidadaAlDia m = informeAlDia m := rfl

/-! ## Plan financiero del Tesoro (innumerado tras el Art. 160) -/

/-- `innumerado-tras-160-1`: "El plan será actualizado dentro de los primeros quince días del año, y de
forma trimestral." Primera actualización del año, por su día. -/
def primeraActualizacionEnPlazo (diaDelAnio : Nat) : Bool := decide (diaDelAnio ≤ 15)

def actualizacionTrimestralAlDia (mesesDesdeLaUltima : Nat) : Bool :=
  decide (mesesDesdeLaUltima ≤ 3)

/-! ## Arts. 163 a 165 y 167: Cuenta Única del Tesoro -/

/-- Art. 163: la salida de recursos "se efectuará cuando exista obligaciones de pago, legalmente
exigibles, debidamente determinadas por las entidades responsables correspondientes, previa
afectación presupuestaria o registró contable." -/
def salidaDeRecursosPermitida (exigible determinada afectacionORegistro : Bool) : Bool :=
  exigible && determinada && afectacionORegistro

/-- Art. 163: "No se aplicará el sigilo bancario a los recursos de las entidades del sector público, con
excepción de los créditos otorgados por la banca pública a favor de personas jurídicas de derecho
privado." -/
def rigeSigiloBancario (creditoDeBancaPublicaAPrivado : Bool) : Bool :=
  creditoDeBancaPublicaAPrivado

/-- Art. 163: se ordena "el reintegro inmediato a la Cuenta Única del Tesoro Nacional, de los recursos
de las entidades públicas que violen el artículo 299 inciso tercero de la Constitución". -/
def debeReintegrarse (invirtioEnElExterior autorizacionLegal : Bool) : Bool :=
  invirtioEnElExterior && !autorizacionLegal

/-- Se reintegra justo lo que el Art. 299 de la Constitución prohíbe. -/
theorem reintegro_conforme_299 (a : Bool) :
    debeReintegrarse true a = !puedeInvertirEnExterior true a := by cases a <;> rfl

/-- Art. 164: los rendimientos "se restituirán a esa cuenta en su totalidad, salvo las comisiones
pertinentes que autorice el ente rector", y "están exentas de todo tipo de retención incluidas las
tributarias." -/
def rendimientoRestituido (rendimiento comisionAutorizada : Nat) : Nat :=
  rendimiento - comisionAutorizada

/-- Art. 165: "La liquidación de estos fondos se efectuará dentro del ejercicio fiscal
correspondiente." -/
def liquidacionDeFondoValida (anioDelFondo anioDeLiquidacion : Nat) : Bool :=
  anioDelFondo == anioDeLiquidacion

inductive DuenioDelExcedente where
  | presupuestoGeneral
  | propioGobiernoAutonomo
  deriving Repr, DecidableEq

/-- Art. 167: "Todos los excedentes de caja de los presupuestos de las entidades del Presupuesto General
del Estado, al finalizar el año fiscal se constituirán en ingresos de caja del Presupuesto General
del Estado del siguiente ejercicio fiscal." Los de los GAD "se constituirán en ingresos caja del
siguiente ejercicio fiscal", en su propio presupuesto. -/
def destinoDelExcedenteDeCaja (esGobiernoAutonomo : Bool) : DuenioDelExcedente :=
  if esGobiernoAutonomo then .propioGobiernoAutonomo else .presupuestoGeneral

/-- El ministerio que no gasta pierde el saldo; el municipio lo conserva. -/
example : destinoDelExcedenteDeCaja false = .presupuestoGeneral ∧
    destinoDelExcedenteDeCaja true = .propioGobiernoAutonomo := by decide

/-! ## Arts. 168 a 170 -/

/-- Art. 168: "Cualquier inversión de recursos financieros públicos en el extranjero sólo podrá
realizarse previa autorización del ente rector de las finanzas públicas." La inversión de los
activos internacionales del Banco Central, incluida la reserva, "se realizarán sin autorización
previa." -/
def inversionExteriorPermitida (activoDelBancoCentral autorizada : Bool) : Bool :=
  activoDelBancoCentral || autorizada

/-- Fuera de los activos del Banco Central, es la regla del Art. 299 de la Constitución con la
autorización que esta ley pide. -/
theorem inversion_exterior_conforme_299 (a : Bool) :
    inversionExteriorPermitida false a = puedeInvertirEnExterior true a := by cases a <;> rfl

inductive EmisorDeEspecies where
  | gobiernoAutonomo
  | seguridadSocial
  | empresaPublica
  | otraEntidad
  deriving Repr, DecidableEq

/-- Art. 169: el ente rector "es el único organismo que autoriza la emisión y fija el precio de los
pasaportes y más especies valoradas", "a excepción de aquellas emitidas por los gobiernos
autónomos descentralizados, las entidades de seguridad social y las empresas públicas." -/
def requiereAutorizacionDeEspecie : EmisorDeEspecies → Bool
  | .otraEntidad => true
  | _ => false

/-- Art. 169: nadie "podrá cobrar tarifa alguna por la venta de bienes y servicios sin que medie la
comercialización de especies valoradas, la factura, nota de venta u otros instrumentos autorizados
para el efecto." -/
def puedeCobrarTarifa (especieFacturaONota : Bool) : Bool := especieFacturaONota

/-- Art. 170: las sentencias que implican egresos se pagan "con cargo a las asignaciones presupuestarias
de la respectiva entidad u organismo, para lo cual si es necesario se realizarán las reformas
respectivas en el gasto no permanente." Reforma necesaria, en monto. -/
def reformaParaPagarSentencia (condena asignacionDisponible : Nat) : Nat :=
  condena - asignacionDisponible

/-- Con la reforma, la entidad siempre cubre la condena. -/
theorem sentencia_se_cubre (c a : Nat) : c ≤ a + reformaParaPagarSentencia c a := by
  unfold reformaParaPagarSentencia; omega

/-- Art. 170: "Los recursos de la Cuenta Única del Tesoro son inembargables y no pueden ser objeto de
ningún tipo de apremio, medida preventiva ni cautelar." -/
def embargable (enLaCuentaUnica : Bool) (embargableFueraDeElla : Bool) : Bool :=
  !enLaCuentaUnica && embargableFueraDeElla

theorem cuenta_unica_inembargable (e : Bool) : embargable true e = false := rfl

/-! ## Art. 171: Notas del Tesoro -/

/-- Art. 171: el monto de las notas "no podrá superar al 8% de los gastos totales del Presupuesto General
del Estado", y además no pasa del que el ente rector fija cada año. Se mide sobre el saldo en
circulación (I-1713). -/
def saldoDeNotasPermitido (saldo montoFijado gastosTotales : Nat) : Bool :=
  decide (saldo ≤ montoFijado) && decide (montoFijado * 100 ≤ gastosTotales * 8)

/-- Con gastos de 36.000 millones el máximo es 2.880. -/
example : saldoDeNotasPermitido 2880 2880 36000 = true := by decide
example : saldoDeNotasPermitido 2800 2881 36000 = false := by decide

/-- Art. 171: "En ningún caso, el plazo para la redención de las Notas del Tesoro será igual o mayor a los
trescientos sesenta (360) días." En canjes y novaciones "se considera las fechas de la colocación
inicial y la fecha de vencimiento del último canje o novación." Los dos días se cuentan desde un mismo
origen. -/
def plazoDeNotaValido (diaDeColocacionInicial diaDeVencimientoDelUltimo : Nat) : Bool :=
  decide (diaDeVencimientoDelUltimo - diaDeColocacionInicial < 360)

/-- Una nota de 180 días vale. Canjeada el día 100 por otra de 180, vence el día 280 y también vale;
canjeada a su vencimiento, vence el día 360 y ya no. -/
example : plazoDeNotaValido 0 180 = true ∧ plazoDeNotaValido 0 280 = true ∧
    plazoDeNotaValido 0 360 = false := by decide

/-- Alargar el vencimiento nunca vuelve válido un plazo que ya no lo era. -/
theorem canje_no_sanea (c v v' : Nat) (hv : v ≤ v') (h : plazoDeNotaValido c v' = true) :
    plazoDeNotaValido c v = true := by
  simp only [plazoDeNotaValido, decide_eq_true_eq] at *
  omega

/-- Art. 171: "El Banco Central no podrá invertir en Notas del Tesoro o en cualquier título valor emitido
por el Estado o por las instituciones que lo componen". -/
def puedeComprarNotas (esBancoCentral : Bool) : Bool := !esBancoCentral

/-! ## Art. 174: acceso a la información -/

/-- Art. 174: el Estado garantiza el acceso a la información presupuestaria y financiera; "Se exceptúa de
esta disposición los planes de negocio, las estrategias de negocios y los documentos
relacionados, para las Empresas Públicas y Banca Pública." -/
def informacionAccesible (planDeNegocio empresaOBancaPublica : Bool) : Bool :=
  !(planDeNegocio && empresaOBancaPublica)

/-- Un ministerio no puede reservar un plan de negocio, y una empresa pública no puede reservar sus
estados financieros. -/
theorem reserva_solo_planes_de_empresas :
    informacionAccesible true false = true ∧ informacionAccesible false true = true := ⟨rfl, rfl⟩

end LeyesEcuador.Coplafip
