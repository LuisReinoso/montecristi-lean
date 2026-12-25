import LeyesEcuador.Constitucion.Educacion
import LeyesEcuador.EducacionSuperior.LoesAutoridades

/-!
# Intervención, extinción y sanciones (Ley Orgánica de Educación Superior, Arts. 161, 197 a 207, 207.2 y 209 a 211)

Autor: Daniel Sánchez

Cuándo se interviene una universidad, qué puede hacer la comisión interventora,
qué pasos llevan a la extinción, los topes de las sanciones por lucro y por
incumplimiento, y el proceso disciplinario de estudiantes y profesores.

Los treinta días del Art. 197 limitan cuándo se puede suspender a las
autoridades y no cuánto dura la suspensión (I-2428). La parte proporcional de
los fondos que se retiene es la asignada a las carreras que no cumplen
(I-2429). Contra toda sanción del Órgano Colegiado Superior cabe apelar al
Consejo de Educación Superior (I-2430). Si un incumplimiento es causal de
intervención lo aprecia el Consejo de Educación Superior (I-2433).

Fuente: Ley Orgánica de Educación Superior, texto consolidado de Lexis con
última reforma del 14-VIII-2026. La sentencia 12-22-IN/25 desestimó la demanda
contra el Art. 161 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.EducacionSuperior

/-! ## Arts. 197 a 199: intervención -/

/-- Art. 199: las tres causales. La de violencia exige que las situaciones "no
puedan ser resueltas bajo sus mecanismos y procedimientos internos". -/
structure CausalesDeIntervencion where
  /-- Art. 199: "La violación o el incumplimiento" de la Constitución, la ley, los
  reglamentos o el estatuto. -/
  incumplimientoDeNormas : Bool
  /-- Art. 199: "La existencia de irregularidades académicas, administrativas o
  económico-financieras" que atenten contra el normal funcionamiento. -/
  irregularidadesGraves : Bool
  violencia : Bool
  violenciaResolubleInternamente : Bool
  deriving DecidableEq, Repr

/-- Art. 199: hay causal si se da cualquiera de las tres. -/
def hayCausalDeIntervencion (c : CausalesDeIntervencion) : Bool :=
  c.incumplimientoDeNormas || c.irregularidadesGraves ||
    (c.violencia && !c.violenciaResolubleInternamente)

/-- Arts. 197 y 199: la intervención la resuelve el Consejo de Educación Superior
"con base en los informes del Consejo de Aseguramiento de la Calidad de Educación
Superior" y necesita una causal. -/
def intervencionProcede (c : CausalesDeIntervencion) (resuelveElCES informesDelCACES : Bool) :
    Bool :=
  resuelveElCES && informesDelCACES && hayCausalDeIntervencion c

/-- La violencia que la institución puede resolver por sí misma no autoriza la
intervención. -/
theorem violencia_resoluble_no_basta (ces caces v : Bool) :
    intervencionProcede ⟨false, false, v, true⟩ ces caces = false := by
  simp [intervencionProcede, hayCausalDeIntervencion]

/-- Art. 198: áreas que puede cubrir la intervención parcial. -/
inductive AreaDeIntervencion where
  | administrativa
  | economicaFinanciera
  | academica
  deriving DecidableEq, Repr

/-- Art. 198: "La integral cubre todos los aspectos de la gestión universitaria, y
la parcial cubre las áreas administrativa, económica-financiera o académica".
`none` es la intervención integral. -/
def cubreLaIntervencion (parcial : Option (List AreaDeIntervencion)) (a : AreaDeIntervencion) :
    Bool :=
  match parcial with
  | none => true
  | some areas => areas.contains a

/-- Art. 197: la intervención puede suspender a las autoridades "previa
autorización del Consejo de Educación Superior, dentro del plazo de treinta días
de iniciada la intervención". Días de calendario; los días se cuentan desde un
origen común (I-2428). -/
def suspensionDeAutoridadesValida (inicioDeLaIntervencion diaDeLaSuspension : Nat)
    (autorizaElCES : Bool) : Bool :=
  autorizaElCES &&
    decide (inicioDeLaIntervencion ≤ diaDeLaSuspension ∧
      diaDeLaSuspension ≤ inicioDeLaIntervencion + 30)

example : suspensionDeAutoridadesValida 100 130 true = true ∧
    suspensionDeAutoridadesValida 100 131 true = false ∧
    suspensionDeAutoridadesValida 100 110 false = false := by decide

/-- Quién hace de rector durante la intervención. -/
inductive QuienDirige where
  | rector
  | presidenteDeLaComision
  deriving DecidableEq, Repr

/-- Art. 197: si se suspende a las autoridades, "el Presidente de la Comisión
interventora asumirá las funciones de rector de la institución de educación
superior y la representación legal, judicial y extrajudicial". -/
def quienDirige (autoridadesSuspendidas : Bool) : QuienDirige :=
  if autoridadesSuspendidas then .presidenteDeLaComision else .rector

/-- Art. 197: "El Presidente de la Comisión interventora deberá cumplir los mismos
requisitos exigidos para ser rector de una universidad o escuela politécnica." -/
def puedePresidirLaInterventora (a : AspiranteAAutoridad) : Bool := requisitosRector false a

/-! ## Arts. 200 a 203: suspensión y extinción -/

/-- Lo que ya ocurrió con una institución. -/
structure Antecedentes where
  huboIntervencion : Bool
  suspendidaPorElCES : Bool
  suspendidaPorElCACES : Bool
  deriving DecidableEq, Repr

/-- Art. 200: la suspensión que dicta el CES "deriva del resultado del proceso de
intervención cuando a partir de éste, no se han identificado condiciones
favorables para su regularización". -/
def suspensionPorElCESProcede (huboIntervencion regularizable : Bool) : Bool :=
  huboIntervencion && !regularizable

/-- Art. 201: el CACES "podrá suspender a las instituciones del sistema de
educación superior", "cuando éstas incumplan con sus obligaciones de
aseguramiento de la calidad", con el procedimiento del reglamento. No exige una
intervención previa. -/
def suspensionPorElCACESProcede (incumpleObligacionesDeCalidad siguioElProcedimiento : Bool) :
    Bool :=
  incumpleObligacionesDeCalidad && siguioElProcedimiento

/-- Art. 202: la extinción "requiere el previo cumplimiento de las instancias de
intervención y suspensión". "No se requerirá intervención previa, cuando haya
operado la suspensión dispuesta por el Consejo de Aseguramiento de la Calidad".
Los institutos y conservatorios se extinguen "de manera directa por decisión del
Consejo de Educación Superior". -/
def extincionProcede (tipo : Constitucion.TipoIES) (a : Antecedentes) (decideElCES : Bool) :
    Bool :=
  match tipo with
  | .institutoOConservatorio => decideElCES
  | .universidadOPolitecnica =>
      (a.huboIntervencion && a.suspendidaPorElCES) || a.suspendidaPorElCACES

/-- Una universidad no se extingue sin suspensión previa, decida lo que decida el
CES. -/
theorem universidad_exige_suspension (i d : Bool) :
    extincionProcede .universidadOPolitecnica ⟨i, false, false⟩ d = false := by
  simp [extincionProcede]

/-- Instrumento por el que se creó una universidad. -/
inductive InstrumentoDeCreacion where
  | ley
  | decreto
  | convenioInternacional
  deriving DecidableEq, Repr

/-- Quién dicta el acto que hace efectiva la extinción. -/
inductive ActoFinal where
  | leyDerogatoriaDeLaAsamblea
  | decretoDelPresidente
  | denunciaDelTratado
  deriving DecidableEq, Repr

/-- Art. 203: la extinción se efectiviza cuando la Asamblea "expida la ley
derogatoria de la Ley de creación", cuando el Presidente "expida el decreto
derogatorio de funcionamiento", o, si se creó por convenio, con "la denuncia del
tratado que permitió su creación". Se deshace con el mismo tipo de acto que la
creó. -/
def actoFinal : InstrumentoDeCreacion → ActoFinal
  | .ley => .leyDerogatoriaDeLaAsamblea
  | .decreto => .decretoDelPresidente
  | .convenioInternacional => .denunciaDelTratado

/-! ## Art. 161: sanciones por lucro -/

/-- Art. 161: las instituciones "presentarán anualmente al Consejo de Educación
Superior, un Informe de auditoría externa", de una empresa "previamente
calificada". -/
def cumpleConLaAuditoria (presentoEnElAnio empresaCalificada : Bool) : Bool :=
  presentoEnElAnio && empresaCalificada

/-- Art. 161, literal a: "Multa económica de hasta un diez por ciento (10%) del
monto de los contratos, convenios o transacciones." En centavos. -/
def multaPorLucroValida (multa monto : Nat) : Bool := decide (multa * 10 ≤ monto)

/-- Art. 161, literal c: "Inhabilitación de hasta diez (10) años". -/
def inhabilitacionPorLucroValida (anios : Nat) : Bool := decide (anios ≤ 10)

example : multaPorLucroValida 1000 10000 = true ∧ multaPorLucroValida 1001 10000 = false := by
  decide

/-- Por el Art. 352 de la Constitución ninguna institución de educación superior
puede lucrar; la multa del Art. 161 nunca supera la décima parte de lo
contratado. -/
theorem multa_menor_que_el_contrato (multa monto : Nat) (h : 0 < monto)
    (hm : multaPorLucroValida multa monto = true) : multa < monto := by
  simp only [multaPorLucroValida, decide_eq_true_eq] at hm
  omega

/-! ## Arts. 204 y 205: sanciones a instituciones y autoridades -/

/-- Art. 204: las sanciones del artículo caben cuando los incumplimientos "no
constituyan causales para la intervención de la institución" y "previo el proceso
administrativo correspondiente". Los días son los de suspensión sin sueldo:
"suspensión de hasta 180 días sin remuneración". Art. 211: "se respetará el
debido proceso y derecho a la defensa". Si el hecho es causal de intervención lo
aprecia el Consejo de Educación Superior (I-2433). -/
def sancionALaAutoridadValida (esCausalDeIntervencion huboProceso huboDefensa : Bool)
    (diasDeSuspension : Nat) : Bool :=
  !esCausalDeIntervencion && huboProceso && huboDefensa && decide (diasDeSuspension ≤ 180)

/-- Leídos a la letra, los Arts. 199 y 204 se estorban: todo incumplimiento de la
ley es causal de intervención (literal a del Art. 199) y el Art. 204 solo
sanciona los que no lo son. Con esa lectura el Art. 204 nunca se aplicaría a un
incumplimiento de la ley; por eso el modelo recibe la calificación como dato
(I-2433). -/
theorem articulo_204_sin_campo_a_la_letra (c : CausalesDeIntervencion) (p d : Bool) (n : Nat)
    (h : c.incumplimientoDeNormas = true) :
    sancionALaAutoridadValida (hayCausalDeIntervencion c) p d n = false := by
  simp [sancionALaAutoridadValida, hayCausalDeIntervencion, h]

/-- Una carrera: lo que recibe del Estado, en centavos, y si cumple los
estándares académicos. -/
structure CarreraConFondos where
  asignacion : Nat
  cumpleEstandares : Bool
  deriving DecidableEq, Repr

/-- Art. 205: previo "informe vinculante" del CACES se suspende la entrega de
fondos "en la parte proporcional, cuando una o más carreras o programas no
cumplan los estándares académicos" (I-2429). -/
def fondosRetenidos (informeVinculante : Bool) : List CarreraConFondos → Nat
  | [] => 0
  | c :: cs =>
      (if informeVinculante && !c.cumpleEstandares then c.asignacion else 0) +
        fondosRetenidos informeVinculante cs

/-- Total que el Estado asigna a las carreras. -/
def fondosAsignados : List CarreraConFondos → Nat
  | [] => 0
  | c :: cs => c.asignacion + fondosAsignados cs

/-- Nunca se retiene más de lo asignado. -/
theorem retencion_acotada (i : Bool) (l : List CarreraConFondos) :
    fondosRetenidos i l ≤ fondosAsignados l := by
  induction l with
  | nil => simp [fondosRetenidos, fondosAsignados]
  | cons c cs ih =>
      simp only [fondosRetenidos, fondosAsignados]
      split <;> omega

/-- Sin informe vinculante no se retiene nada. -/
theorem sin_informe_no_hay_retencion (l : List CarreraConFondos) : fondosRetenidos false l = 0 := by
  induction l with
  | nil => rfl
  | cons c cs ih => simp [fondosRetenidos, ih]

example : fondosRetenidos true [⟨100000, true⟩, ⟨40000, false⟩, ⟨60000, true⟩] = 40000 := by decide

/-! ## Arts. 206, 209 y 210: fraudes y cursos suspendidos -/

/-- Art. 206: el órgano colegiado sanciona, "con la destitución de su cargo, a los
responsables de falsificación o expedición fraudulenta de títulos" y el rector
"tendrá la obligación de presentar la denuncia penal". Las dos consecuencias van
juntas: (destitución, denuncia). -/
def consecuenciasDeFalsificarTitulos (responsable : Bool) : Bool × Bool :=
  (responsable, responsable)

/-- Art. 209: a quien ejecuta programas de educación superior "sin sujetarse a los
procedimientos de creación o aprobación establecidos en esta Ley" se le clausura
de inmediato, y "Los actos y contratos que celebren estas entidades no tendrán
valor legal alguno." -/
def contratoDeMatriculaValido (institucionAutorizada demasRequisitos : Bool) : Bool :=
  institucionAutorizada && demasRequisitos

/-- Art. 210: la suspensión injustificada de cursos se sanciona "sin perjuicio de
la correspondiente indemnización económica que deberán pagar estos centros a los
estudiantes, por concepto de daños y perjuicios, declarada judicialmente". Lo que
se paga es lo que declare el juez. -/
def indemnizacionPorCursosSuspendidos (injustificada : Bool) (declaradaPorElJuez : Option Nat) :
    Nat :=
  if injustificada then declaradaPorElJuez.getD 0 else 0

/-! ## Arts. 207 y 207.2: proceso disciplinario -/

inductive Persona where
  | estudiante
  | profesorOInvestigador
  | servidorPublico
  | trabajador
  deriving DecidableEq, Repr

inductive RegimenDisciplinario where
  | educacionSuperior
  | servicioPublico
  | codigoDelTrabajo
  deriving DecidableEq, Repr

/-- Art. 207: estudiantes, profesores e investigadores responden por las faltas de
este artículo. "Las sanciones para las y los servidores públicos serán las
previstas en la Ley Orgánica del Servicio Público, y para las y los trabajadores
de las instituciones de educación superior públicas y privadas se aplicará el
Código del Trabajo." -/
def regimenDisciplinario : Persona → RegimenDisciplinario
  | .estudiante => .educacionSuperior
  | .profesorOInvestigador => .educacionSuperior
  | .servidorPublico => .servicioPublico
  | .trabajador => .codigoDelTrabajo

inductive Sancion where
  | amonestacionEscrita
  | perdidaDeAsignaturas
  | suspensionTemporal
  | separacionDefinitiva
  deriving DecidableEq, Repr

inductive Gravedad where
  | leve
  | grave
  | muyGrave
  deriving DecidableEq, Repr

/-- Art. 207: "La sanción de separación definitiva de la institución, así como lo
previsto en el literal e) precedente, son competencia privativa del Órgano
Colegiado Superior." El literal e es la violencia de género. Art. 207.2: los
casos de acoso "serán conocidos siempre por el Órgano Colegiado Superior". -/
def competenciaPrivativaDelColegiado (s : Sancion) (violenciaDeGeneroOAcoso : Bool) : Bool :=
  s == .separacionDefinitiva || violenciaDeGeneroOAcoso

/-- Art. 207: el órgano resuelve "en un plazo no mayor a los sesenta días de
instaurado el proceso disciplinario". Días de calendario. -/
def resolucionATiempo (diasDesdeQueSeInstauro : Nat) : Bool :=
  decide (diasDesdeQueSeInstauro ≤ 60)

/-- Art. 207: se puede recurrir ante el Órgano Colegiado Superior por "faltas
calificadas como graves y de las muy graves cuya imposición no sea competencia del
Órgano Colegiado Superior". Una falta leve no tiene ese recurso. -/
def puedeRecurrirAlColegiado (g : Gravedad) (privativa : Bool) : Bool :=
  match g with
  | .leve => false
  | .grave => true
  | .muyGrave => !privativa

/-- Art. 207: "De esta resolución cabe recurso de apelación ante Consejo de
Educación Superior." Se puede apelar lo que resolvió el Órgano Colegiado
Superior, al conocer un recurso o en primera instancia (I-2430). -/
def puedeApelarAlCES (resolvioElColegiado : Bool) : Bool := resolvioElColegiado

/-- Toda sanción por una falta grave o muy grave tiene algún recurso: o va al
Órgano Colegiado Superior, o la impuso ese órgano y se apela al CES. -/
theorem siempre_hay_recurso (g : Gravedad) (privativa : Bool) (h : g ≠ .leve) :
    puedeRecurrirAlColegiado g privativa = true ∨ puedeApelarAlCES privativa = true := by
  cases g <;> cases privativa <;> simp_all [puedeRecurrirAlColegiado, puedeApelarAlCES]

/-- Art. 207: "Los recursos que se interpongan en contra de la resolución, no
suspenderán su ejecución." -/
def sancionSeEjecuta (hayResolucion _hayRecursoPendiente : Bool) : Bool := hayResolucion

/-- Apelar no detiene la separación de la universidad. -/
theorem apelar_no_suspende (r : Bool) : sancionSeEjecuta r true = sancionSeEjecuta r false := rfl

/-- Art. 207: una sanción es válida si la impone el órgano competente, tras un
proceso que "vele por el debido proceso y el derecho a la defensa". -/
def sancionDisciplinariaValida (p : Persona) (s : Sancion)
    (violenciaDeGeneroOAcoso laImpusoElColegiado debidoProceso : Bool) : Bool :=
  regimenDisciplinario p == .educacionSuperior && debidoProceso &&
    (!competenciaPrivativaDelColegiado s violenciaDeGeneroOAcoso || laImpusoElColegiado)

/-- Nadie queda separado definitivamente por decisión de otro órgano. -/
theorem separacion_solo_por_el_colegiado (p : Persona) (v d : Bool) :
    sancionDisciplinariaValida p .separacionDefinitiva v false d = false := by
  simp [sancionDisciplinariaValida, competenciaPrivativaDelColegiado]

end LeyesEcuador.EducacionSuperior
