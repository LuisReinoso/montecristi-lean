import LeyesEcuador.Constitucion.FinanzasPublicas
import LeyesEcuador.Coplafip.CoplafipRecursos

/-!
# Programación y proforma (COPLAFIP, Arts. 87, 96, 97, 99, 100, 102 a 105)

Autor: Daniel Sánchez

El calendario de la programación macroeconómica y fiscal, a quién obliga, qué
anexos lleva la proforma, los límites de la asignación para contingencias y las
prohibiciones de preasignar y de donar.
-/

namespace LeyesEcuador.Coplafip

open Constitucion

/-! ## Calendario de la programación (Art. 87 e innumerados tras los Arts. 86 y 88) -/

/-- `innumerado-tras-86-1`: la programación macroeconómica "será presentada hasta el 15 de abril de
cada año." -/
def programacionMacroEnPlazo (mes dia : Nat) : Bool := noDespuesDe mes dia 4 15

/-- Art. 87: el ente rector presenta la programación fiscal "hasta el 30 de abril de cada
ejercicio fiscal". -/
def programacionFiscalEnPlazo (mes dia : Nat) : Bool := noDespuesDe mes dia 4 30

/-- La programación macroeconómica, insumo de la fiscal, vence antes que ella. -/
theorem macro_antes_que_fiscal (m d : Nat) (h : programacionMacroEnPlazo m d = true) :
    programacionFiscalEnPlazo m d = true := by
  simp [programacionMacroEnPlazo, programacionFiscalEnPlazo, noDespuesDe] at *
  omega

example : programacionFiscalEnPlazo 4 30 = true := by decide
example : programacionFiscalEnPlazo 5 1 = false := by decide

/-- Art. 87: la programación fiscal "será anual y plurianual para un periodo no menor de cuatro
años." -/
def horizonteFiscalValido (anios : Nat) : Bool := decide (4 ≤ anios)

/-- Un horizonte igual al de la programación cuatrianual de la Constitución basta. -/
theorem horizonte_cuatrianual_basta : horizonteFiscalValido aniosProgramacion = true := by decide

/-- Destinatario de la programación fiscal. -/
inductive PresupuestoProgramado where
  | presupuestoGeneral
  | programacionCuatrianual
  | otroPresupuesto
  deriving Repr, DecidableEq

/-- Art. 87: "servirá como marco obligatorio para la formulación y ejecución del Presupuesto
General del Estado y la Programación Presupuestaria Cuatrianual, y referencial para otros
presupuestos del Sector Público No Financiero y Seguridad Social". -/
def fuerzaDeLaProgramacionFiscal : PresupuestoProgramado → Observancia
  | .presupuestoGeneral | .programacionCuatrianual => .obligatoria
  | .otroPresupuesto => .indicativa

inductive ProgramacionQueRige where
  | delAnioAnterior
  | nuevoGobierno
  deriving Repr, DecidableEq

/-- Art. 87: en el año de posesión, hasta que se aprueben el Plan Nacional de Desarrollo y la
programación de inicio de gestión, "regirá la programación fiscal plurianual y anual aprobada y
actualizada en el año anterior." Hacen falta las dos aprobaciones. -/
def programacionEnAnioDePosesion (planAprobado programacionAprobada : Bool) :
    ProgramacionQueRige :=
  if planAprobado && programacionAprobada then .nuevoGobierno else .delAnioAnterior

example : programacionEnAnioDePosesion true false = .delAnioAnterior := by decide

/-- `innumerado-tras-88-1`: el documento "se publicará anualmente dentro de los cinco días
posteriores a la aprobación y/o actualización de la programación fiscal plurianual y anual." -/
def documentoFiscalPublicadoEnPlazo (diasDesdeLaAprobacion : Nat) : Bool :=
  decide (diasDesdeLaAprobacion ≤ 5)

/-- `innumerado-tras-88-1`: los límites, objetivos y metas "serán obligatorios para el periodo
fiscal siguiente e indicativos para los siguientes tres años". Años desde el de aprobación; fuera
de esos cuatro años no hay meta. -/
def fuerzaDeLaMeta (aniosAdelante : Nat) : Option Observancia :=
  if aniosAdelante = 1 then some .obligatoria
  else if 2 ≤ aniosAdelante ∧ aniosAdelante ≤ 4 then some .indicativa else none

/-- Las metas cubren los cuatro años que pide el horizonte mínimo. -/
theorem metas_cubren_cuatro_anios :
    ((List.range 10).filter (fun a => (fuerzaDeLaMeta a).isSome)).length = 4 := by decide

/-! ## Arts. 96 y 97: lineamientos y techos -/

/-- Art. 96: el ente rector "emitirá lineamientos a todas las entidades del Sector Público, excepto
los Gobiernos Autónomos Descentralizados. Estos lineamientos serán referenciales para los
Gobiernos Autónomos Descentralizados." -/
def lineamientosDelCiclo (esGobiernoAutonomo : Bool) : Observancia :=
  if esGobiernoAutonomo then .indicativa else .obligatoria

/-- Art. 97: las entidades, "con base en estos límites, podrán otorgar certificación y establecer
compromisos financieros plurianuales." -/
def puedeCertificarPlurianual (yaCertificado nuevo limiteMaximo : Nat) : Bool :=
  decide (yaCertificado + nuevo ≤ limiteMaximo)

/-- Art. 97: "Si los programas y proyectos superan el plazo de cuatro años, el ente rector
establecerá los límites máximos, previo a la inclusión del Proyecto en el Programa de
Inversiones". -/
def requiereLimitePrevio (aniosDelProyecto : Nat) : Bool := decide (4 < aniosDelProyecto)

/-- Un proyecto de cuatro años cabe en la programación cuatrianual. -/
theorem cuatrianual_sin_limite_previo : requiereLimitePrevio aniosProgramacion = false := by decide

/-! ## Arts. 99, 100 y 102: contenido de la proforma -/

/-- Art. 99: "En cumplimiento de la Constitución de la República solamente las preasignaciones de
dicha norma podrán recibir asignación de recursos, prohibiéndose crear otras preasignaciones
presupuestarias." -/
def preasignacionAdmitida (d : DestinoPreasignacion) : Bool := d != .otro

/-- Es la regla del Art. 298 de la Constitución. -/
theorem preasignacion_conforme_298 (d : DestinoPreasignacion) :
    preasignacionAdmitida d = preasignacionPermitida d := by cases d <;> rfl

/-- Anexos que el Código exige a la proforma del Presupuesto General. -/
structure AnexosDeLaProforma where
  justificativos : Bool
  gastoTributario : Bool
  subsidios : Bool
  preasignaciones : Bool
  pasivosContingentes : Bool
  brechasDeEquidad : Bool
  programacionFiscal : Bool
  estrategiasFiscales : Bool
  riesgosFiscales : Bool
  notasDelTesoro : Bool
  planFinancieroDelTesoro : Bool
  deriving Repr, DecidableEq

/-- Art. 99: "deberán constar como anexos los justificativos de ingresos y gastos, así como las
estimaciones de: gasto tributario, subsidios, preasignaciones, pasivos contingentes, gasto para
cierre de brechas de equidad, el resumen de programación fiscal plurianual y anual, el resumen
de estrategias fiscales, el documento de riesgos fiscales, el informe anual de gestión de Notas
del Tesoro, el Plan Financiero del Tesoro Nacional, entre otros." -/
def AnexosDeLaProforma.completos (a : AnexosDeLaProforma) : Bool :=
  a.justificativos && a.gastoTributario && a.subsidios && a.preasignaciones &&
    a.pasivosContingentes && a.brechasDeEquidad && a.programacionFiscal &&
    a.estrategiasFiscales && a.riesgosFiscales && a.notasDelTesoro && a.planFinancieroDelTesoro

/-- `innumerado-tras-85-1`: la política de riesgos fiscales se expide "anualmente" y "se anexará a
la proforma del Presupuesto General del Estado." Sin ella los anexos están incompletos. -/
theorem sin_riesgos_fiscales_incompletos (a : AnexosDeLaProforma) (h : a.riesgosFiscales = false) :
    a.completos = false := by simp [AnexosDeLaProforma.completos, h]

/-- Art. 100: "únicamente se incluirán los que hubieren sido incorporados en el Plan Anual de
Inversión (PAI), o que hubieren obtenido la prioridad por parte del ente rector de la
planificación". Y: "Toda planificación de gasto permanente y gasto no permanente de las
entidades, deberá observar el techo de gasto comunicado por el ente rector de las finanzas
públicas." -/
def proyectoEntraEnProforma (enElPlanAnual priorizado : Bool) : Bool := enElPlanAnual || priorizado

def proformaInstitucionalValida (gastoPermanente gastoNoPermanente techo : Nat) : Bool :=
  decide (gastoPermanente + gastoNoPermanente ≤ techo)

example : proformaInstitucionalValida 70 30 100 = true := by decide
example : proformaInstitucionalValida 70 31 100 = false := by decide

/-- Art. 102: "Las proformas incluirán todos los ingresos y egresos previstos para el ejercicio
fiscal en el que se vayan a ejecutar. Ninguna entidad del sector público podrá excluir recursos
para cubrir egresos por fuera de su presupuesto." -/
def proformaUniversal (previstos incluidos : List Nat) : Bool := previstos == incluidos

/-- Quitar un ingreso, aunque sea pequeño, rompe la universalidad. -/
example : proformaUniversal [500, 20] [500] = false := by decide

/-! ## Asignación para contingencias (innumerado tras el Art. 102) -/

/-- `innumerado-tras-102-1`: la asignación "no podrá ser superior al 3% del gasto total del
Presupuesto General del Estado luego de descontar el porcentaje correspondiente a los Gobiernos
Autónomos Descentralizados", "siempre y cuando esta asignación no afecte a sectores
prioritarios." -/
def asignacionParaContingenciasValida (asignacion gastoTotal parteDeLosGad : Nat)
    (afectaSectoresPrioritarios : Bool) : Bool :=
  decide (asignacion * 100 ≤ (gastoTotal - parteDeLosGad) * 3) && !afectaSectoresPrioritarios

/-- Con un gasto de 36.000 y 3.000 de los GAD, el tope es 990 y no 1.080. -/
example : asignacionParaContingenciasValida 990 36000 3000 false = true := by decide
example : asignacionParaContingenciasValida 991 36000 3000 false = false := by decide

/-! ## Arts. 103 a 105 -/

inductive QuienElaboraLaProforma where
  | laEntidad
  | enteRector
  deriving Repr, DecidableEq

/-- Art. 103: "En caso de que una entidad u organismo no presente oportunamente su proforma
institucional, el ente rector de las finanzas públicas elaborará las proformas de las entidades y
organismos que forman parte del Presupuesto General del Estado". -/
def quienElaboraLaProforma (presentoATiempo : Bool) : QuienElaboraLaProforma :=
  if presentoATiempo then .laEntidad else .enteRector

/-- Art. 104: "Prohíbase a las entidades y organismos del sector público realizar donaciones o
asignaciones no reembolsables, por cualquier concepto, a personas naturales, organismos o
personas jurídicas de derecho privado", salvo los casos del Reglamento y "siempre que exista la
partida presupuestaria." -/
def donacionPermitida (receptorPrivado casoDelReglamento hayPartida : Bool) : Bool :=
  !receptorPrivado || (casoDelReglamento && hayPartida)

/-- Ni el caso reglamentario se puede donar sin partida. -/
theorem donacion_sin_partida (c : Bool) : donacionPermitida true c false = false := by
  cases c <;> rfl

/-- Art. 105: los recursos de las competencias transferidas "se incluirán en los presupuestos de
éstos, para lo cual se realizará la respectiva reducción en los presupuestos de las entidades que
efectúan la transferencia". Presupuestos (entidad que transfiere, GAD) después de transferir. -/
def transferirCompetencia (deLaEntidad delGad monto : Nat) : Nat × Nat :=
  (deLaEntidad - monto, delGad + monto)

/-- La transferencia mueve recursos y no los crea. -/
theorem transferencia_conserva_el_total (e g m : Nat) (h : m ≤ e) :
    (transferirCompetencia e g m).1 + (transferirCompetencia e g m).2 = e + g := by
  simp only [transferirCompetencia]
  omega

end LeyesEcuador.Coplafip
