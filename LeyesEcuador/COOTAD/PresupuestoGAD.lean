import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea

/-!
# Presupuesto de los gobiernos autónomos descentralizados (COOTAD, Arts. 213, 216, 233, 235 a 237, 239, 240, 242 a 249, 251, 256, 257, 259, 260, 263, 265 y 328)

Autor: Daniel Sánchez

El calendario del presupuesto de un GAD, del 30 de julio al primero de enero,
el equilibrio entre gastos e ingresos, el veto del ejecutivo, el mínimo para
los grupos de atención prioritaria y las reglas de traspasos, suplementos,
cierre y liquidación.

Las fechas se cuentan como día del año en un año de 365 días: el orden de los
plazos es el mismo en un año bisiesto (I-709). "Antes del" excluye el día
nombrado y "hasta el" lo incluye.

Si el último día cae en fin de semana o descanso obligatorio, el plazo pasa al
siguiente día hábil (Disposición General Sexta). `prorroga` son los días que
faltan hasta ese día hábil: cero si el vencimiento ya es hábil.
-/

namespace LeyesEcuador.COOTAD

open Constitucion

/-! ## Fechas del año -/

/-- Días de cada mes en un año de 365 días. -/
def diasDelMes : List Nat := [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]

/-- Día del año (1 a 365) de una fecha `dia` del mes `mes` (1 a 12). -/
def diaDelAnio (mes dia : Nat) : Nat := (diasDelMes.take (mes - 1)).sum + dia

example : diaDelAnio 1 1 = 1 := by decide
example : diaDelAnio 12 31 = 365 := by decide

/-! ## Art. 216: el ejercicio financiero -/

/-- Art. 216: "El ejercicio financiero de los gobiernos autónomos
descentralizados se iniciará el primero de enero y terminará el treinta y uno
de diciembre de cada año". "No podrá mantenerse ni prorrogarse la vigencia del
presupuesto del año anterior." Un presupuesto solo rige en su propio año, con dos excepciones. En los
años en que toman posesión nuevas autoridades, el Art. 107 del COPLAFIP prorroga el anterior hasta
aprobar el nuevo (I-743). Y la transitoria tercera de la ley del R.O.-6S. 229 (23-II-2026) hace que
los GAD obligados a la regla de asignación mínima (Art. 198.1) empiecen 2027 con el presupuesto
codificado al 31 de diciembre de 2026. -/
def presupuestoRige (obligadoALaRegla anioDePosesion : Bool)
    (anioDelPresupuesto anioEnCurso : Nat) : Bool :=
  anioDelPresupuesto == anioEnCurso
    || (anioDePosesion && anioDelPresupuesto + 1 == anioEnCurso)
    || (obligadoALaRegla && anioDelPresupuesto == 2026 && anioEnCurso == 2027)

/-- Sin nuevas autoridades, y fuera de 2026, el presupuesto no pasa al año siguiente. -/
theorem no_se_prorroga (o : Bool) {a : Nat} (h : a ≠ 2026) :
    presupuestoRige o false a (a + 1) = false := by
  simp [presupuestoRige, h]

/-- El año de la posesión rige el del año anterior, nunca uno más viejo. -/
theorem se_prorroga_un_solo_anio (o : Bool) (a : Nat) :
    presupuestoRige o true a (a + 1) = true ∧ presupuestoRige o true a (a + 2) = false := by
  constructor
  · simp [presupuestoRige]
  · simp only [presupuestoRige, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    omega

/-- El de 2026 pasa a 2027 en los GAD obligados a la regla; en los demás, solo si hay posesión. -/
example : presupuestoRige true false 2026 2027 = true ∧
    presupuestoRige false false 2026 2027 = false ∧
    presupuestoRige false true 2026 2027 = true := by decide

/-! ## Arts. 233 a 248: el calendario -/

/-- Las etapas del presupuesto, en el orden en que la ley las fija. -/
inductive EtapaPresupuesto where
  /-- Art. 235: "efectuar antes del 30 de julio, una estimación provisional de
  los ingresos para el próximo ejercicio financiero." -/
  | estimacionProvisional
  /-- Art. 237: "señalará a cada dependencia o servicio hasta el 15 de agosto,
  los límites del gasto". -/
  | limitesDelGasto
  /-- Art. 233: "deberán preparar antes del 10 de septiembre de cada año su plan
  operativo anual y el correspondiente presupuesto para el año siguiente". -/
  | planOperativoAnual
  /-- Art. 239: los proyectos de las dependencias "deberán ser presentados a la
  unidad financiera o a quien haga sus veces, hasta el 30 de septiembre". -/
  | proyectosDeLasDependencias
  /-- Art. 240: "preparará el anteproyecto de presupuesto y lo presentará a
  consideración del Ejecutivo local hasta el 20 de octubre." -/
  | anteproyecto
  /-- Art. 242: "presentará al órgano legislativo local el proyecto definitivo
  del presupuesto hasta el 31 de octubre". -/
  | proyectoDefinitivo
  /-- Art. 244: la comisión "emitirá su informe hasta el 20 de noviembre de cada
  año." -/
  | informeDeLaComision
  /-- Art. 245: "lo aprobará en dos sesiones hasta el 10 de diciembre de cada
  año". -/
  | aprobacion
  /-- Art. 247: "podrá oponer su veto hasta el 15 de diciembre". -/
  | veto
  /-- Art. 247: "deberá pronunciarse sobre el veto del ejecutivo al proyecto de
  presupuesto, hasta el 20 de diciembre." -/
  | pronunciamientoSobreElVeto
  deriving Repr, DecidableEq

open EtapaPresupuesto

/-- Último día válido de cada etapa (día del año). Para "antes del" es el día
anterior a la fecha nombrada (I-709). -/
def ultimoDia : EtapaPresupuesto → Nat
  | estimacionProvisional => diaDelAnio 7 30 - 1
  | limitesDelGasto => diaDelAnio 8 15
  | planOperativoAnual => diaDelAnio 9 10 - 1
  | proyectosDeLasDependencias => diaDelAnio 9 30
  | anteproyecto => diaDelAnio 10 20
  | proyectoDefinitivo => diaDelAnio 10 31
  | informeDeLaComision => diaDelAnio 11 20
  | aprobacion => diaDelAnio 12 10
  | veto => diaDelAnio 12 15
  | pronunciamientoSobreElVeto => diaDelAnio 12 20

def etapasEnOrden : List EtapaPresupuesto :=
  [estimacionProvisional, limitesDelGasto, planOperativoAnual, proyectosDeLasDependencias,
    anteproyecto, proyectoDefinitivo, informeDeLaComision, aprobacion, veto,
    pronunciamientoSobreElVeto]

/-- Una etapa se cumple a tiempo si ocurre a más tardar su último día, o el
siguiente día hábil si ese no lo es. -/
def etapaATiempo (e : EtapaPresupuesto) (diaDelAnio prorroga : Nat) : Bool :=
  diaDelAnio ≤ ultimoDia e + prorroga

/-- Los plazos de la ley están en orden: cada etapa vence antes que la
siguiente. -/
theorem calendario_ordenado :
    (etapasEnOrden.map ultimoDia).Pairwise (· < ·) := by decide

example : etapaATiempo .proyectoDefinitivo (diaDelAnio 10 31) 0 = true := by decide
example : etapaATiempo .planOperativoAnual (diaDelAnio 9 10) 0 = false := by decide

/-- El 31 de octubre de 2026 es sábado: el proyecto se puede presentar el lunes 2 de
noviembre, no el martes 3. -/
example : etapaATiempo .proyectoDefinitivo (diaDelAnio 11 2) 2 = true ∧
    etapaATiempo .proyectoDefinitivo (diaDelAnio 11 3) 2 = false := by decide

/-- Art. 248: "la máxima autoridad del ejecutivo lo sancionará dentro del plazo
de tres días y entrará en vigencia, indefectiblemente, a partir del primero de
enero." Último día para sancionar, contado desde el día en que se aprueba. -/
def ultimoDiaDeSancion (diaDeAprobacion : Nat) : Nat := diaDeAprobacion + 3

/-- Aun si el legislativo se pronuncia sobre el veto el último día, la sanción
cae antes del 31 de diciembre: el presupuesto está listo para el primero de
enero. -/
theorem sancion_antes_de_fin_de_anio :
    ultimoDiaDeSancion (ultimoDia .pronunciamientoSobreElVeto) < diaDelAnio 12 31 := by decide

/-! ## Arts. 243 y 246: equilibrio y estimación de ingresos -/

/-- Art. 243: "El total de los gastos del proyecto de presupuesto no podrá
exceder del total de sus ingresos." Los gastos de alta prioridad que exceden
los ingresos calculados entran solo si el legislativo aprueba el proyecto
complementario de financiamiento, por el monto que este financia. -/
def proyectoEquilibrado (gastos ingresos financiamientoComplementarioAprobado : Nat) : Bool :=
  gastos ≤ ingresos + financiamientoComplementarioAprobado

/-- Sin financiamiento complementario, los gastos no pasan de los ingresos. -/
theorem sin_complementario (g i : Nat) :
    proyectoEquilibrado g i 0 = decide (g ≤ i) := by
  simp [proyectoEquilibrado]

/-- Art. 246: "El órgano legislativo del gobierno autónomo descentralizado no
podrá aumentar la estimación de los ingresos de la proforma presupuestaria,
salvo que se demuestre la existencia de ingresos no considerados en el cálculo
respectivo." -/
def estimacionAdmisible (estimacionDeLaProforma estimacionAprobada : Nat)
    (ingresosNoConsideradosDemostrados : Bool) : Bool :=
  estimacionAprobada ≤ estimacionDeLaProforma || ingresosNoConsideradosDemostrados

example : estimacionAdmisible 100 90 false = true := by decide
example : estimacionAdmisible 100 110 false = false := by decide

/-! ## Art. 236: base de la estimación de ingresos -/

/-- Art. 236: "La base para la estimación de los ingresos será la suma
resultante del promedio de los incrementos de recaudación de los últimos tres
años más la recaudación efectiva del año inmediato anterior." Recaudación de
los cuatro últimos años, del más antiguo (`r0`) al del año anterior (`r3`). Un
incremento puede ser negativo; el promedio se redondea con la división entera
de Lean, hacia menos infinito (I-710). -/
def baseEstimacion (r0 r1 r2 r3 : Int) : Int :=
  r3 + ((r1 - r0) + (r2 - r1) + (r3 - r2)) / 3

/-- La suma de los incrementos es lo que creció la recaudación en tres años. -/
theorem incrementos_telescopicos (r0 r1 r2 r3 : Int) :
    baseEstimacion r0 r1 r2 r3 = r3 + (r3 - r0) / 3 := by
  simp only [baseEstimacion]
  congr 2
  omega

/-- Con recaudación constante, la base es esa recaudación. -/
theorem base_constante (r : Int) : baseEstimacion r r r r = r := by
  simp [baseEstimacion]

/-- Recaudaciones de 100, 110, 130 y 160: incrementos de 10, 20 y 30, promedio
20, base 180. -/
example : baseEstimacion 100 110 130 160 = 180 := by decide

/-- Si la recaudación cayó, la base queda por debajo del año anterior. -/
example : baseEstimacion 160 130 110 100 = 80 := by decide

/-! ## Arts. 245 y 247: aprobación y veto -/

/-- Art. 245: "Si a la expiración de este plazo no lo hubiere aprobado, éste
entrará en vigencia." Quién deja aprobado el presupuesto: el legislativo, si lo
aprobó hasta el 10 de diciembre, o la ley, con el proyecto del ejecutivo. -/
inductive OrigenDelPresupuesto where
  | aprobadoPorElLegislativo
  | proyectoDelEjecutivoPorVencimiento
  deriving Repr, DecidableEq

def origenDelPresupuesto (diaDeAprobacion : Option Nat) (prorroga : Nat) : OrigenDelPresupuesto :=
  match diaDeAprobacion with
  | some d => if d ≤ ultimoDia .aprobacion + prorroga then .aprobadoPorElLegislativo
              else .proyectoDelEjecutivoPorVencimiento
  | none => .proyectoDelEjecutivoPorVencimiento

/-- Aprobar tarde equivale a no aprobar. -/
theorem aprobar_tarde (d p : Nat) (h : ultimoDia .aprobacion + p < d) :
    origenDelPresupuesto (some d) p = .proyectoDelEjecutivoPorVencimiento := by
  simp only [origenDelPresupuesto]
  split
  · omega
  · rfl

/-- Art. 247: "Para rechazar el veto se requerirá la decisión de los dos tercios
de los miembros del órgano legislativo." "Si a la expiración del plazo indicado
en el inciso anterior el legislativo del gobierno autónomo descentralizado no se
hubiere pronunciado sobre las observaciones de la máxima autoridad ejecutiva,
éstas se entenderán aprobadas." Resultado del veto: `true` si queda el texto del
legislativo, `false` si quedan las observaciones del ejecutivo. Los dos tercios
se cuentan sobre los miembros, no sobre los presentes (I-711). -/
def prevaleceElLegislativo (diaDelPronunciamiento : Option Nat) (prorroga : Nat)
    (votosPorRechazar miembros : Nat) : Bool :=
  match diaDelPronunciamiento with
  | some d => decide (d ≤ ultimoDia .pronunciamientoSobreElVeto + prorroga)
      && alMenos 2 3 votosPorRechazar miembros
  | none => false

/-- Si el legislativo calla, ganan las observaciones del ejecutivo. -/
theorem silencio_aprueba_el_veto (p v m : Nat) : prevaleceElLegislativo none p v m = false := rfl

/-- Con quince concejales hacen falta diez votos para rechazar el veto. -/
example : prevaleceElLegislativo (some (diaDelAnio 12 18)) 0 10 15 = true := by decide
example : prevaleceElLegislativo (some (diaDelAnio 12 18)) 0 9 15 = false := by decide
example : prevaleceElLegislativo (some (diaDelAnio 12 21)) 0 15 15 = false := by decide

/-- El 20 de diciembre de 2026 es domingo: el lunes 21 todavía es a tiempo. -/
example : prevaleceElLegislativo (some (diaDelAnio 12 21)) 1 15 15 = true := by decide

/-! ## Art. 249: grupos de atención prioritaria -/

/-- Art. 249: "No se aprobará el presupuesto del gobierno autónomo descentralizado
si en el mismo no se asigna, por lo menos, el diez por ciento (10%) de sus
ingresos no tributarios para el financiamiento de la planificación y ejecución
de programas sociales para la atención a grupos de atención prioritaria." Se
compara sin redondear. -/
def asignacionPrioritariaSuficiente (ingresosNoTributarios asignacion : Nat) : Bool :=
  ingresosNoTributarios * 10 ≤ asignacion * 100

/-- Más ingresos no tributarios nunca bajan el mínimo exigido. -/
theorem minimo_prioritario_monotono {a b : Nat} (x : Nat) (h : a ≤ b)
    (hb : asignacionPrioritariaSuficiente b x = true) :
    asignacionPrioritariaSuficiente a x = true := by
  simp only [asignacionPrioritariaSuficiente, decide_eq_true_eq] at *
  omega

example : asignacionPrioritariaSuficiente (usd 1000000) (usd 100000) = true := by decide
example : asignacionPrioritariaSuficiente (usd 1000000) (usd 99999) = false := by decide

/-- Art. 328, literal d): está prohibido a los órganos legislativos "Aprobar el
presupuesto anual si no contiene asignaciones suficientes para la continuación
de los programas y proyectos iniciados en ejercicios anteriores". Y "si no se
asigna como mínimo el diez por ciento del presupuesto para programas de
desarrollo con grupos de atención prioritaria". El Art. 328 mide el diez por
ciento sobre el presupuesto y el Art. 249 sobre los ingresos no tributarios
(I-719). -/
def puedeAprobarsePorArt328 (presupuesto asignacionPrioritaria : Nat)
    (continuidadAsegurada : Bool) : Bool :=
  continuidadAsegurada && decide (presupuesto * 10 ≤ asignacionPrioritaria * 100)

/-- Como los ingresos no tributarios son parte del presupuesto, cumplir el Art.
328 basta para cumplir el Art. 249. -/
theorem art328_implica_art249 {presupuesto ingresosNoTributarios a : Nat}
    (h : ingresosNoTributarios ≤ presupuesto)
    (h328 : puedeAprobarsePorArt328 presupuesto a true = true) :
    asignacionPrioritariaSuficiente ingresosNoTributarios a = true := by
  simp only [puedeAprobarsePorArt328, asignacionPrioritariaSuficiente, Bool.true_and,
    decide_eq_true_eq] at *
  omega

/-- Lo contrario no vale: con un presupuesto de 1 000 y 200 de ingresos no
tributarios, asignar 20 cumple el Art. 249 y no el Art. 328. -/
example : asignacionPrioritariaSuficiente 200 20 = true := by decide
example : puedeAprobarsePorArt328 1000 20 true = false := by decide

/-! ## Arts. 213 y 251: compromisos y cupos -/

/-- Art. 213: "no podrán registrar como deuda flotante los gastos cuyos
compromisos de pago en el ejercicio excedan la caja disponible para ese pago."
-/
def puedeRegistrarComoDeudaFlotante (compromisos cajaDisponible : Nat) : Bool :=
  compromisos ≤ cajaDisponible

/-- Art. 213: "En el último semestre del período para el cual fueron elegidas las
autoridades de los gobiernos autónomos descentralizados, no podrán asumir
compromisos presupuestarios que no consten en el plan operativo anual". El
último semestre son los últimos seis meses del período (I-712). -/
def puedeAsumirCompromiso (mesesQueFaltanDelPeriodo : Nat) (constaEnElPlanOperativo dispuestoPorLey : Bool) :
    Bool :=
  decide (6 < mesesQueFaltanDelPeriodo) || constaEnElPlanOperativo || dispuestoPorLey

example : puedeAsumirCompromiso 7 false false = true := by decide
example : puedeAsumirCompromiso 6 false false = false := by decide

/-- Art. 251: "fijar los primeros ocho días de cada mes, los cupos de gasto por
partidas". -/
def cupoFijadoATiempo (diaDelMes : Nat) : Bool := 1 ≤ diaDelMes && diaDelMes ≤ 8

/-- Art. 251: "Los compromisos que no fueren satisfechos hasta el 31 de
diciembre, para los fines de la liquidación definitiva del presupuesto se
considerarán anulados." -/
def compromisoAnulado (satisfechoHasta31DeDiciembre : Bool) : Bool := !satisfechoHasta31DeDiciembre

/-! ## Arts. 256, 257, 259 y 260: reformas del presupuesto -/

/-- Art. 256: "Los traspasos de un área a otra deberán ser autorizados por el
legislativo del gobierno autónomo descentralizado". Dentro de una misma área
autoriza el ejecutivo. `true` si basta el ejecutivo. -/
def traspasoLoAutorizaElEjecutivo (mismaArea : Bool) : Bool := mismaArea

/-- Art. 257: "No podrán efectuarse traspasos en los casos que se indican a
continuación". Cada numeral con su excepción:
numeral 1, egresos negados por el legislativo, salvo con el trámite de los
suplementos para nuevos servicios; numeral 2, nuevos cargos o aumentos de
sueldos, salvo para inversiones de nuevas competencias o maquinaria; numeral 3,
programas de planes generales o regionales de desarrollo; numeral 4, partidas de
la deuda pública, salvo alguno de los hechos de sus literales a) a c). -/
structure SolicitudDeTraspaso where
  egresoNegadoPorElLegislativo : Bool
  conTramiteDeSuplemento : Bool
  creaCargosOAumentaSueldos : Bool
  paraNuevasCompetenciasOMaquinaria : Bool
  dePlanesGeneralesORegionales : Bool
  dePartidaDeDeuda : Bool
  excepcionDeDeudaDemostrada : Bool
  deriving Repr

def traspasoPermitido (s : SolicitudDeTraspaso) : Bool :=
  (!s.egresoNegadoPorElLegislativo || s.conTramiteDeSuplemento)
    && (!s.creaCargosOAumentaSueldos || s.paraNuevasCompetenciasOMaquinaria)
    && !s.dePlanesGeneralesORegionales
    && (!s.dePartidaDeDeuda || s.excepcionDeDeudaDemostrada)

/-- Un programa de un plan general o regional nunca se traspasa. -/
theorem plan_general_no_se_traspasa (s : SolicitudDeTraspaso)
    (h : s.dePlanesGeneralesORegionales = true) : traspasoPermitido s = false := by
  simp [traspasoPermitido, h]

/-- Art. 259: "Los suplementos de créditos no podrán significar en ningún caso
disminución de las partidas constantes en el presupuesto." Y las condiciones de
sus literales a) a d): necesidad urgente e imprevista, sin imprevistos ni
traspasos que alcancen, con nuevas fuentes de ingreso o mayor rendimiento
demostrado, y sin afectar la deuda pública ni las inversiones. -/
def suplementoProcede (urgenteEImprevisto sinImprevistosNiTraspasos nuevosIngresos
    sinAfectarDeudaNiInversion disminuyePartidas : Bool) : Bool :=
  urgenteEImprevisto && sinImprevistosNiTraspasos && nuevosIngresos
    && sinAfectarDeudaNiInversion && !disminuyePartidas

/-- Art. 260: "Los suplementos de crédito serán solicitados al legislativo del
gobierno autónomo descentralizado por el ejecutivo en el segundo semestre del
ejercicio presupuestario, salvo situación de emergencia". El segundo semestre
va de julio (mes 7) a diciembre. -/
def puedeSolicitarSuplemento (mes : Nat) (emergencia : Bool) : Bool :=
  decide (7 ≤ mes) || emergencia

example : puedeSolicitarSuplemento 6 false = false := by decide
example : puedeSolicitarSuplemento 6 true = true := by decide
example : puedeSolicitarSuplemento 7 false = true := by decide

/-! ## Arts. 263 y 265: cierre y liquidación -/

/-- Art. 263: "Los ingresos que se recauden con posterioridad a esa fecha se
acreditarán en el presupuesto vigente a la fecha en que se perciban, aun cuando
hayan sido considerados en el presupuesto anterior." Año del presupuesto al que
va un ingreso. -/
def presupuestoQueRecibeElIngreso (_anioEnQueSePresupuesto anioEnQueSePercibe : Nat) : Nat :=
  anioEnQueSePercibe

/-- Art. 265: "procederá a la liquidación del presupuesto del ejercicio anterior,
hasta el 31 de enero". -/
def liquidacionATiempo (mes dia : Nat) : Bool := mes == 1 && dia ≤ 31

/-- Art. 265, numeral 2: "Si las rentas efectivas fueren mayores que los gastos
devengados se considerará superávit, En el caso inverso habrá déficit." Con
rentas iguales a los gastos no hay ni uno ni otro (I-713). -/
inductive ResultadoPresupuestario where
  | superavit
  | deficit
  | equilibrio
  deriving Repr, DecidableEq

def resultadoDeEjecucion (rentasEfectivas gastosDevengados : Nat) : ResultadoPresupuestario :=
  if gastosDevengados < rentasEfectivas then .superavit
  else if rentasEfectivas < gastosDevengados then .deficit
  else .equilibrio

example : resultadoDeEjecucion 110 100 = .superavit := by decide
example : resultadoDeEjecucion 100 110 = .deficit := by decide
example : resultadoDeEjecucion 100 100 = .equilibrio := by decide

end LeyesEcuador.COOTAD
