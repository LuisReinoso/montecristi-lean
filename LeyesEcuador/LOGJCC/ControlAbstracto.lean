import LeyesEcuador.LOGJCC.NormasComunes
import LeyesEcuador.Constitucion.Organismos
import LeyesEcuador.Constitucion.Legislacion
import LeyesEcuador.Constitucion.EstadoExcepcion

/-!
# Control de constitucionalidad: plazos y mayorías (LOGJCC, Arts. 78, 80, 83 a 90, 92 a 94, 97, 105, 106, 109 a 111, 117, 124, 131, 132, 134, 138 y 142)

Autor: Daniel Sánchez

Cuándo se puede demandar la inconstitucionalidad de cada clase de norma, los términos del
procedimiento general ante la Corte Constitucional y su reducción en los controles urgentes,
la mayoría para decidir, los casos en que el silencio de la Corte equivale a un dictamen
favorable, y los plazos del control de tratados, estados de excepción, leyes objetadas,
estatutos de autonomía y consultas de los jueces. Se comparan con los Arts. 139, 166 y 428 de
la Constitución.
-/

namespace LeyesEcuador.LOGJCC

open Constitucion (mayoriaAbsoluta miembrosCorte)

/-! ## Arts. 78, 106, 110 y 138: cuándo se puede demandar -/

/-- Lo que se demanda. -/
inductive ObjetoDeLaDemanda where
  /-- Leyes y demás normas del régimen general (Art. 78). -/
  | normaGeneral
  /-- Actos normativos no parlamentarios y actos administrativos generales (Art. 138). -/
  | actoNormativoNoParlamentario
  /-- Enmiendas, reformas y cambios constitucionales (Art. 106). -/
  | reformaConstitucional
  /-- Resolución legislativa que aprueba un tratado (Art. 110, numeral 3). -/
  | aprobacionDeTratado
  /-- Tratado que no requiere aprobación legislativa (Art. 110, numeral 4). -/
  | tratadoSinAprobacion
  deriving Repr, DecidableEq

inductive Vicio where
  | fondo
  | forma
  deriving Repr, DecidableEq

/-- Art. 78, numeral 1: "Por razones de contenido, las acciones pueden ser interpuestas en
cualquier momento." Numeral 2: "Por razones de forma, las acciones pueden ser interpuestas
dentro del año siguiente a su entrada en vigencia." Art. 138: "La acción de
inconstitucionalidad puede ser solicitada en cualquier tiempo a partir de la expedición del
acto." Art. 106, numeral 6: "la demanda de inconstitucionalidad debe ser interpuesta dentro de
los treinta días siguientes a su entrada en vigencia." Art. 106: las enmiendas y reformas por
referendo se demandan "únicamente por vicios de procedimiento ocurridos con posterioridad a la
convocatoria respectiva"; las demás, "por vicios de forma y procedimiento". Art. 110, numeral 3: la aprobación de un
tratado puede demandarse "dentro del plazo de dos meses siguientes a su expedición, únicamente
por vicios formales y procedimentales"; numeral 4: el tratado sin aprobación "podrán ser
demandados dentro del plazo de seis meses siguientes a su suscripción."

Los plazos en días se cuentan en días; los de meses y años, en meses (I-1111). Resultado: si la
demanda está a tiempo. -/
def demandaATiempo (o : ObjetoDeLaDemanda) (v : Vicio) (dias meses : Nat) : Bool :=
  match o, v with
  | .normaGeneral, .fondo => true
  | .normaGeneral, .forma => dentroDe 12 meses
  | .actoNormativoNoParlamentario, _ => true
  | .reformaConstitucional, .forma => dentroDe 30 dias
  | .reformaConstitucional, .fondo => false
  | .aprobacionDeTratado, .forma => dentroDe 2 meses
  | .aprobacionDeTratado, .fondo => false
  | .tratadoSinAprobacion, _ => dentroDe 6 meses

/-- Contra una ley, el vicio de fondo nunca caduca. -/
theorem fondo_no_caduca (d m : Nat) : demandaATiempo .normaGeneral .fondo d m = true := rfl

/-- Una reforma constitucional tiene el plazo más corto: a los 31 días ya no se puede demandar. -/
example : demandaATiempo .reformaConstitucional .forma 31 1 = false := by decide

/-- El contenido de una reforma no se demanda por esta vía. -/
example : demandaATiempo .reformaConstitucional .fondo 10 0 = false := by decide

/-- El vicio de forma de una ley caduca al año, pero el de un acto normativo no parlamentario
no caduca (I-1111). -/
example : demandaATiempo .normaGeneral .forma 400 13 = false
    ∧ demandaATiempo .actoNormativoNoParlamentario .forma 400 13 = true := ⟨rfl, rfl⟩

/-! ## Arts. 80 a 94: términos del procedimiento general -/

/-- Art. 80, numeral 1: "La sala de admisión decidirá sobre la admisibilidad de la demanda
dentro del término de quince días." -/
def diasAdmision : Nat := 15

/-- Art. 83: "Se concederá el término de cinco días a la persona demandante para realizar la
corrección." Art. 84, numeral 3: se rechaza la demanda "Cuando no se corrija la demanda dentro
del término de cinco días." -/
def diasCorreccion : Nat := 5

/-- Arts. 83 y 84: qué pasa con una demanda que debía corregirse. -/
def demandaRechazadaPorNoCorregir (corregida : Bool) (diasDesdeLaInadmision : Nat) : Bool :=
  !corregida && !dentroDe diasCorreccion diasDesdeLaInadmision

/-- Art. 85: "En el término de diez días siguientes al sorteo, el órgano emisor de la
disposición demandada o cualquier persona, podrán intervenir para defender o impugnar la
constitucionalidad de las disposiciones jurídicas demandadas." -/
def diasIntervenciones : Nat := 10

/-- Art. 88: los criterios de los jueces pueden presentarse "hasta el vencimiento del término de
veinte días contados a partir de las comparecencias públicas y oficiales." -/
def diasCriterios : Nat := 20

/-- Art. 89: "El proyecto será presentado dentro del término de quince días a partir del
vencimiento del término para la presentación de los criterios de los jueces de la Corte."
Las observaciones van "dentro del término de cinco días siguientes a la presentación en
Secretaría." -/
def diasProyecto : Nat := 15

def diasObservaciones : Nat := 5

/-- Art. 90, numeral 1: "La decisión deberá adoptarse dentro del término de diez días a partir
del vencimiento del término para la presentación de las observaciones de los miembros de la
Corte Constitucional". -/
def diasDecision : Nat := 10

/-- Los términos encadenados del procedimiento, desde el sorteo hasta la decisión. -/
def terminosDelProcedimiento : List Nat :=
  [diasIntervenciones, diasCriterios, diasProyecto, diasObservaciones, diasDecision]

/-- Sesenta días de término entre el sorteo y la decisión, sin informes técnicos ni audiencia. -/
theorem procedimiento_sesenta_dias : terminosDelProcedimiento.sum = 60 := rfl

/-- Art. 86: con informes técnicos "se extenderá el término para presentar el proyecto de
sentencia hasta quince días". Art. 87: la audiencia "se podrá solicitar hasta cinco días después
de vencido el término" y "se realizará hasta cinco días después de haber sido solicitada." -/
def diasExtensionPorInformes : Nat := 15

def diasAudienciaPublica : Nat := 5 + 5

/-- Art. 92: los votos concurrentes o salvados se entregan "dentro del término de diez días a
partir de la adopción de la decisión." Art. 93: la publicación "se efectuará dentro del término
de diez días a partir de la adopción de la decisión" y "La notificación de la sentencia se
realizará dentro del término de veinticuatro horas de expedida la sentencia." -/
def diasVotosYPublicacion : Nat := 10

def horasNotificacionSentenciaCC : Nat := 24

/-- Art. 94: la aclaración o ampliación se pide "en el término de tres días a partir de su
notificación y será resuelta dentro del término de ocho días a partir de su presentación." -/
def diasPedirAclaracion : Nat := 3

def diasResolverAclaracion : Nat := 8

/-! ## Art. 90: mayoría -/

/-- Art. 90, numeral 2: "La decisión se adoptará por la mayoría absoluta, se aclara que la
mayoría corresponde a cinco (5) votos, de las juezas o jueces de la Corte Constitucional". -/
def decisionAdoptada (votos : Nat) : Bool := decide (5 ≤ votos)

/-- Cinco votos son la mayoría absoluta de los nueve jueces del Art. 432 de la Constitución:
las dos reglas coinciden. -/
theorem cinco_es_mayoria_absoluta (v : Nat) :
    decisionAdoptada v = mayoriaAbsoluta v miembrosCorte := by
  rw [Bool.eq_iff_iff]
  simp only [decisionAdoptada, mayoriaAbsoluta, decide_eq_true_eq]
  unfold miembrosCorte
  omega

/-! ## Art. 97: términos reducidos -/

/-- Art. 97: en el control de la convocatoria a referendo, de las reformas constitucionales, de
los estados de excepción, de las leyes objetadas y de los estatutos de autonomía, "Los
previstos para veinte días se reducirán a diez.", "Los previstos para quince días se reducirán
a siete.", "Los previstos para diez días se reducirán a cinco." y "Los previstos para cinco días
se reducirán a tres." Los demás términos no cambian (I-1112). -/
def terminoReducido : Nat → Nat
  | 20 => 10
  | 15 => 7
  | 10 => 5
  | 5 => 3
  | n => n

/-- Reducir nunca alarga un término. -/
theorem reducido_no_alarga (n : Nat) : terminoReducido n ≤ n := by
  unfold terminoReducido
  split <;> omega

/-- En el procedimiento urgente, del sorteo a la decisión hay treinta días: la mitad. -/
theorem urgente_la_mitad :
    (terminosDelProcedimiento.map terminoReducido).sum = 30
      ∧ (terminosDelProcedimiento.map terminoReducido).sum * 2 = terminosDelProcedimiento.sum :=
  ⟨rfl, rfl⟩

/-! ## Arts. 105, 111, 134 y 142: silencio de la Corte -/

/-- Si la Corte dejó vencer el plazo sin pronunciarse. -/
def silencioVencido (plazo : Nat) (diasTranscurridos : Nat) (sePronuncio : Bool) : Bool :=
  !sePronuncio && !dentroDe plazo diasTranscurridos

/-- Art. 105: "Si la Corte Constitucional no resolviere sobre la convocatoria, los
considerandos y el cuestionario del referendo, dentro del término de veinte días siguientes a
haber iniciado el respectivo control previo, se entenderá que ha emitido dictamen favorable." -/
def dictamenFavorableReferendo (dias : Nat) (resolvio : Bool) : Bool :=
  silencioVencido 20 dias resolvio

/-- Art. 111, numeral 2, letra c: "La Corte Constitucional deberá resolver dentro del término de
treinta días contados a partir de la finalización del término para la publicación antes
mencionada. En caso de no hacerlo, se entenderá que existe informe favorable de
constitucionalidad". La letra b fija ese término de publicación: "dentro del término de diez
días, contados a partir de la publicación". -/
def informeFavorableTratado (diasDesdeElFinDeLaPublicacion : Nat) (resolvio : Bool) : Bool :=
  silencioVencido 30 diasDesdeElFinDeLaPublicacion resolvio

/-- Art. 134: "La Corte Constitucional deberá pronunciarse en el plazo de cuarenta y cinco días
siguientes a la recepción del proyecto. En caso de que la Corte no se pronuncie en este plazo,
se presumirá la constitucionalidad". -/
def estatutoPresuntoConstitucional (dias : Nat) (sePronuncio : Bool) : Bool :=
  silencioVencido 45 dias sePronuncio

/-- Art. 142: el juez que duda de una norma remite la consulta a la Corte, "la que en un plazo no
mayor a cuarenta y cinco días resolverá sobre la constitucionalidad de la norma." "Si
transcurrido el plazo previsto la Corte Constitucional no se pronuncia, el proceso seguirá
sustanciándose." -/
def procesoSigueSinRespuesta (dias : Nat) (sePronuncio : Bool) : Bool :=
  silencioVencido 45 dias sePronuncio

/-- El Art. 142 de la ley y el Art. 428 de la Constitución dan el mismo plazo, y el proceso
sigue exactamente cuando la Constitución deja accionar al perjudicado. -/
theorem consulta_como_la_constitucion (d : Nat) (s : Bool) :
    procesoSigueSinRespuesta d s = Constitucion.puedeAccionarPerjudicado d s := by
  cases s
  · rw [Bool.eq_iff_iff]
    simp only [procesoSigueSinRespuesta, silencioVencido, dentroDe,
      Constitucion.puedeAccionarPerjudicado, Bool.not_false, Bool.true_and, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    unfold Constitucion.plazoCorteConsulta
    omega
  · rfl

/-- El silencio solo opera vencido el plazo: el día 20 la Corte aún puede pronunciarse sobre
el referendo. -/
example : dictamenFavorableReferendo 20 false = false ∧ dictamenFavorableReferendo 21 false = true :=
  ⟨rfl, rfl⟩

/-! ## Arts. 109 y 117: tratados y vicios subsanables -/

/-- Art. 109: la Corte decide sobre los tratados "en el término de ocho días desde su recepción,
si requieren o no aprobación legislativa." -/
def diasNecesidadDeAprobacion : Nat := 8

/-- Art. 117: el plazo para subsanar un vicio de procedimiento lo fija la Corte, pero "Dicho
plazo no podrá ser superior a treinta días contados a partir del momento en que la autoridad
esté en capacidad de subsanarlo." -/
def plazoSubsanacion (fijadoPorLaCorte : Nat) : Nat := min fijadoPorLaCorte 30

theorem subsanacion_acotada (n : Nat) : plazoSubsanacion n ≤ 30 := Nat.min_le_right n 30

/-! ## Art. 124: estados de excepción -/

/-- Art. 124, numeral 1: "La Presidenta o Presidente remitirá el decreto a la Corte
Constitucional dentro de las cuarenta y ocho horas siguientes a su firma." Numeral 2: "De no
hacerlo, la Corte Constitucional lo conocerá de oficio." El control ocurre siempre; solo cambia
quién lo inicia. -/
def remisionATiempo (horasDesdeLaFirma : Nat) : Bool := dentroDe 48 horasDesdeLaFirma

/-- Es el mismo plazo de la notificación del Art. 166 de la Constitución. -/
theorem remision_como_notificacion (d : Constitucion.DecretoExcepcion) :
    remisionATiempo d.horasHastaNotificar = Constitucion.notificadoATiempo d := by
  simp [remisionATiempo, dentroDe, Constitucion.notificadoATiempo]

/-! ## Arts. 131 y 132: leyes objetadas por inconstitucionalidad -/

/-- Art. 131, numeral 2: "La documentación deberá ser remitida dentro de los diez días
siguientes a la presentación de la objeción presidencial." Y: "La Corte Constitucional emitirá
su dictamen en el plazo de treinta días contados desde la remisión de la documentación." -/
def diasRemisionObjecion : Nat := 10

def diasDictamenObjecion : Nat := 30

/-- El plazo del dictamen es el del Art. 139 de la Constitución. -/
theorem dictamen_como_la_constitucion : diasDictamenObjecion = Constitucion.plazoDictamenCC := rfl

/-- Art. 132: "Cuando declare la constitucionalidad del proyecto, la Asamblea Nacional deberá
promulgarlo y ordenar su publicación." "Cuando se declara la inconstitucionalidad parcial, la
Asamblea Nacional deberá reformular el proyecto de ley para adecuarlo a los términos previstos
en la sentencia." "Cuando se declara la inconstitucionalidad total, el proyecto deberá ser
archivado". -/
def destinoTrasSentencia : Constitucion.DictamenCC → Constitucion.DestinoProyecto
  | .inconstitucionalidadTotal => .archivado
  | .inconstitucionalidadParcial => .enmendadoPasaASancion
  | .sinInconstitucionalidad => .promulgado

/-- Es la misma regla del Art. 139 de la Constitución. -/
theorem destino_como_la_constitucion (d : Constitucion.DictamenCC) :
    destinoTrasSentencia d = Constitucion.destinoTrasDictamen d := by
  cases d <;> rfl

end LeyesEcuador.LOGJCC
