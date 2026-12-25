import LeyesEcuador.Constitucion.ServicioPublico
import LeyesEcuador.LOSEP.Nepotismo

/-!
# El Contralor, las declaraciones patrimoniales y las consultas (Ley Orgánica de la Contraloría General del Estado, Arts. 31, 33, 34, 35, 36, 37, 45 y 92)

Autor: Daniel Sánchez

Quién no puede ser Contralor, en qué organismos no puede sentarse, quién lo
reemplaza y hasta dónde llega una delegación. También cuándo se entrega la
declaración patrimonial juramentada, a quién alcanza la investigación, y cuánto
obliga lo que la Contraloría responde en una consulta.

El artículo que sigue al Art. 32 se identifica como `innumerado-tras-32-1`. El
texto vigente del Art. 31, numeral 25, es el del R.O.-4S. 140, 7-X-2025: el que
había puesto la Ley Orgánica de Integridad Pública cayó con la sentencia
52-25-IN/25.

Lean prueba que quien pasa las inhabilidades del Art. 34 cumple también el
Art. 232 de la Constitución, y que la consulta no obliga a la entidad pero la
recomendación de auditoría sí.
-/

namespace LeyesEcuador.Contraloria

open LeyesEcuador.LOSEP (Vinculo parienteHasta)

/-! ## Art. 31, numeral 9: declaraciones patrimoniales -/

/-- En qué momento del cargo está el servidor. -/
inductive MomentoDelCargo where
  | inicio
  /-- En funciones, con los meses completos desde la última declaración. -/
  | enFunciones (mesesDesdeLaUltima : Nat)
  /-- Terminó, también si fue antes del período. -/
  | fin
  deriving Repr, DecidableEq

/-- Art. 31, numeral 9: la declaración patrimonial juramentada se presenta "al
inicio y al finalizar sus funciones y cada dos años", y también "cuando se separen
de sus funciones en forma anticipada por cualquier causa". La regla es para los
cargos que nombra el inciso segundo y los "incluidos en otras leyes" (I-2807). -/
def debeDeclarar : MomentoDelCargo → Bool
  | .inicio => true
  | .enFunciones m => decide (24 ≤ m)
  | .fin => true

example : debeDeclarar (.enFunciones 23) = false ∧ debeDeclarar (.enFunciones 24) = true := by
  decide

/-- Art. 31, numeral 9: la de cada dos años va "acompañando en este caso un historial
de los bienes adquiridos y transferidos durante ese lapso". -/
def requiereHistorialDeBienes : MomentoDelCargo → Bool
  | .enFunciones m => debeDeclarar (.enFunciones m)
  | _ => false

/-- El historial solo se pide cuando hay una declaración que presentar. -/
theorem historial_solo_con_declaracion (m : MomentoDelCargo)
    (h : requiereHistorialDeBienes m = true) : debeDeclarar m = true := by
  cases m <;> simp_all [requiereHistorialDeBienes]

/-- La ley pide declarar al terminar. Si el servidor no lo hace, la Constitución
(Art. 231) presume enriquecimiento ilícito. -/
theorem no_declarar_al_final_hace_presumir :
    debeDeclarar .fin = true ∧ Constitucion.presumeEnriquecimientoIlicito true false = true := by
  decide

/-- Art. 31, numeral 9: "La investigación patrimonial se hará extensiva a los
parientes comprendidos dentro del cuarto grado de consanguinidad y segundo de
afinidad y al cónyuge del funcionario declarante". La unión de hecho no se nombra
(I-2804). -/
def investigacionAlcanzaA (v : Vinculo) : Bool := v == .conyuge || parienteHasta 4 2 v

example : investigacionAlcanzaA (.consanguinidad 4) = true ∧
    investigacionAlcanzaA (.consanguinidad 5) = false ∧
    investigacionAlcanzaA (.afinidad 3) = false := by decide

/-! ## Arts. 31, numeral 25, 45, numeral 9, y 92: qué obliga y qué no -/

/-- Lo que la Contraloría le dice a una entidad. -/
inductive Pronunciamiento where
  /-- Asesoría o respuesta a una consulta (Art. 31, numeral 25). -/
  | consultaAbsuelta
  /-- Recomendación de un informe de auditoría (Art. 92). -/
  | recomendacionDeAuditoria
  deriving Repr, DecidableEq

/-- Art. 31, numeral 25: la asesoría se da "sin que la asesoría implique vinculación en
la toma de decisiones".

Art. 92: las recomendaciones de auditoría "deben ser aplicadas de manera inmediata y
con el carácter de obligatorio". -/
def obligaALaEntidad : Pronunciamiento → Bool
  | .consultaAbsuelta => false
  | .recomendacionDeAuditoria => true

/-- Art. 45, numeral 9: es causal de responsabilidad administrativa "No tomar
inmediatamente acciones correctivas necesarias en conocimiento del informe del
auditor interno o externo; o de consultas absueltas por organismos de control". ¿No
actuar después de este pronunciamiento es causal? Depende de que hubiera una acción
correctiva necesaria. -/
def omisionEsCausal (_p : Pronunciamiento) (habiaCorreccionNecesaria : Bool) : Bool :=
  habiaCorreccionNecesaria

/-- Los Arts. 31 y 45 no dicen lo mismo de una consulta: no obliga a la entidad,
pero el servidor que la conoce y no corrige lo que hacía falta corregir incurre en
la causal del numeral 9 (I-2808). -/
theorem consulta_no_vincula_y_su_omision_sanciona :
    obligaALaEntidad .consultaAbsuelta = false ∧
      omisionEsCausal .consultaAbsuelta true = true := by decide

/-- Art. 31, numeral 25: la asesoría es obligatoria "a petición de éstas, y acorde a su
capacidad operativa, en las áreas propias de su competencia". -/
def debeAsesorar (laPidieron hayCapacidadOperativa esDeSuCompetencia : Bool) : Bool :=
  laPidieron && hayCapacidadOperativa && esDeSuCompetencia

/-- Art. 31, numeral 25: "Las absoluciones no se considerarán como una anticipación de
criterio para las acciones de control posteriores". Haber respondido a favor de la
entidad no cierra el examen posterior. -/
def puedeExaminarDespues (_respondioAFavorDeLaEntidad : Bool) : Bool := true

/-! ## Artículo innumerado después del Art. 32: dónde no puede estar el Contralor -/

/-- Un organismo público o privado. -/
structure Organismo where
  contrataAdministraORecibeRecursosPublicos : Bool
  estaSujetoALaContraloria : Bool
  esComiteDeContratacion : Bool
  deriving Repr, DecidableEq

/-- `innumerado-tras-32-1`: el Contralor "no podrá integrar de ninguna manera los
organismos públicos o privados que contraten, administren o se financien en todo o
en parte con recursos públicos", ni los que "se encuentran sujetos bajo cualquier
circunstancia a la regulación, control, supervisión, fiscalización, auditoría o
emisión de informes por parte de la Contraloría General del Estado", ni sus "comités
u órganos de contratación". -/
def contralorPuedeIntegrar (o : Organismo) : Bool :=
  !(o.contrataAdministraORecibeRecursosPublicos || o.estaSujetoALaContraloria ||
    o.esComiteDeContratacion)

/-- Basta que el organismo esté sujeto al control para que el Contralor no pueda
integrarlo, aunque no reciba dinero público. -/
theorem no_integra_a_quien_controla (o : Organismo) (h : o.estaSujetoALaContraloria = true) :
    contralorPuedeIntegrar o = false := by
  simp [contralorPuedeIntegrar, h]

/-! ## Art. 34: quién no puede ser Contralor -/

/-- Lo que el Art. 34 mira de una persona. -/
structure CandidatoAContralor where
  /-- Vínculo con el Presidente o el Vicepresidente de la República. -/
  vinculoConElEjecutivo : Vinculo
  /-- Sentencia condenatoria o auto de llamamiento a juicio por delito doloso de
  acción pública con pena privativa de libertad. -/
  condenaOLlamamientoAJuicio : Bool
  /-- Contrato con el Estado de obra, servicio público o explotación de recursos. -/
  contratoConElEstado : Bool
  fuerzaPublicaEnServicioActivo : Bool
  tieneIntereses : Bool
  representaTercerosConIntereses : Bool
  deriving Repr, DecidableEq

/-- Art. 34: no puede ser designado "El cónyuge o pariente dentro del cuarto grado de
consanguinidad o segundo de afinidad, del Presidente o Vicepresidente de la
República" (literal a); "El que hubiere recibido sentencia condenatoria o auto de
llamamiento a juicio, por delitos dolosos de acción pública" (literal b); "El que
tenga contrato con el Estado, como persona natural o como representante o apoderado de
personas jurídicas" (literal c); "Los miembros de la fuerza pública en servicio activo"
(literal d); ni "Quien tenga intereses o represente a terceros que los tuvieren en las
áreas que vayan a ser controladas o reguladas" (literal e). -/
def puedeSerContralor (c : CandidatoAContralor) : Bool :=
  !(c.vinculoConElEjecutivo == .conyuge || parienteHasta 4 2 c.vinculoConElEjecutivo) &&
    !c.condenaOLlamamientoAJuicio && !c.contratoConElEstado &&
    !c.fuerzaPublicaEnServicioActivo && !(c.tieneIntereses || c.representaTercerosConIntereses)

example : puedeSerContralor ⟨.ninguno, false, false, false, false, false⟩ = true ∧
    puedeSerContralor ⟨.afinidad 2, false, false, false, false, false⟩ = false ∧
    puedeSerContralor ⟨.afinidad 3, false, false, false, false, false⟩ = true := by decide

/-- El literal e repite la prohibición del Art. 232 de la Constitución: quien puede ser
Contralor cumple lo que ella pide a los funcionarios de los organismos de control. -/
theorem contralor_cumple_art232 (c : CandidatoAContralor) (h : puedeSerContralor c = true) :
    Constitucion.puedeSerFuncionarioDeControl c.tieneIntereses
      c.representaTercerosConIntereses = true := by
  simp only [puedeSerContralor, Bool.and_eq_true] at h
  exact h.2

/-! ## Arts. 33, 35, 36 y 37: reemplazo, delegación y personal -/

/-- Quién dirige la Contraloría en un momento dado. -/
inductive QuienDirige where
  | contralor
  | subcontralor
  deriving Repr, DecidableEq

/-- Art. 33: el Subcontralor "Subrogará al Contralor General en caso de ausencia
temporal o definitiva, hasta la designación del nuevo titular". -/
def quienDirige (ausente nuevoTitularDesignado : Bool) : QuienDirige :=
  if ausente && !nuevoTitularDesignado then .subcontralor else .contralor

example : quienDirige true false = .subcontralor ∧ quienDirige true true = .contralor := by decide

/-- Cargos de la Contraloría. -/
inductive CargoDeLaContraloria where
  | subcontralor
  | secretarioGeneralOParticular
  | coordinador
  | asesor
  | directorNacionalORegional
  | delegadoProvincial
  | otro
  deriving Repr, DecidableEq

/-- Art. 35: "Serán de libre nombramiento y remoción: el Subcontralor, los Secretarios
General y Particulares, Coordinadores, Asesores, Directores Nacionales y Regionales y
Delegados Provinciales." -/
def esDeLibreRemocion : CargoDeLaContraloria → Bool
  | .otro => false
  | _ => true

/-- Quien subroga al Contralor puede ser removido libremente por el mismo Contralor. -/
theorem subcontralor_de_libre_remocion : esDeLibreRemocion .subcontralor = true := rfl

/-- Art. 36: el Contralor puede delegar en funcionarios de la institución, "quienes no
podrán a su vez volver a delegar, sin perjuicio de emitir órdenes de trabajo". Número de
delegaciones sucesivas entre el Contralor y quien firma. -/
def firmaConCompetencia (delegaciones : Nat) : Bool := decide (delegaciones ≤ 1)

/-- Firma el Contralor o su delegado directo; el delegado del delegado, no. -/
example : firmaConCompetencia 0 = true ∧ firmaConCompetencia 1 = true ∧
    firmaConCompetencia 2 = false := by decide

/-- Art. 36: el delegado que actúa "al margen de los términos e instrucciones de la
delegación responderá personal y pecuniariamente". -/
def delegadoRespondeConSuPatrimonio (dentroDeLasInstrucciones : Bool) : Bool :=
  !dentroDeLasInstrucciones

/-- Vías para reclamar una decisión. -/
inductive Via where
  | administrativa
  | contenciosoAdministrativa
  deriving Repr, DecidableEq

/-- Art. 37: las decisiones del Contralor sobre su personal "serán definitivas en la vía
administrativa, pero podrán impugnarse en la vía contencioso administrativa". -/
def viaParaDecisionesDePersonal : Via → Bool
  | .administrativa => false
  | .contenciosoAdministrativa => true

end LeyesEcuador.Contraloria
