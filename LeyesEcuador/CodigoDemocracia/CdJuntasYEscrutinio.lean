import LeyesEcuador.CodigoDemocracia.OrganosElectorales
import LeyesEcuador.CodigoDemocracia.RecursosYQuejas
import LeyesEcuador.CodigoDemocracia.SufragioYPosesion

/-!
# Sesiones, juntas receptoras, registro, escrutinio y reemplazos (Código de la Democracia)

Autor: Daniel Sánchez

Reglas con plazo, número o requisito comprobable de los Arts. 17, 27, 28, 38,
43, 44, 45, 47, 54, 68, 69, 75, 78, 80, 87, 90, 122, 125, 126, 132, 134, 138,
139, 143, 144, 148, 160, 167 y 167.1.

Los plazos se reciben ya contados en días desde el hecho que los abre (I-1006)
y los hechos que califica la autoridad electoral llegan como datos.
-/

namespace LeyesEcuador.CodigoDemocracia

/-! ## Arts. 17 y 38: privación de libertad de autoridades electorales -/

/-- Delito por el que se pretende privar de libertad. -/
inductive DelitoImputado where
  | flagrante
  | sexual
  | violenciaDeGeneroOIntrafamiliar
  | otro
  deriving Repr, DecidableEq

/-- Art. 17: "Ninguna autoridad podrá privar de la libertad a una consejera o
consejero, jueza o juez, vocal de un organismo electoral, funcionaria o
funcionario electoral o delegada o delegado de un sujeto político, cuando se
encuentre en ejercicio de sus funciones, salvo delito flagrante, delitos
sexuales y violencia de género e intrafamiliar." -/
def privacionPermitidaArt17 (enEjercicio : Bool) (d : DelitoImputado) : Bool :=
  !enEjercicio || d != .otro

/-- Art. 38: los vocales de las juntas electorales "no podrán ser privados de
su libertad ni procesados penalmente, salvo los casos de delito flagrante,
delitos sexuales, y de violencia de género sin autorización del pleno del
Consejo Nacional Electoral y por requerimiento de la autoridad judicial
competente." Fuera de esos casos, hace falta la autorización. -/
def privacionPermitidaArt38 (enEjercicio : Bool) (d : DelitoImputado)
    (autorizacionDelPleno : Bool) : Bool :=
  !enEjercicio || d != .otro || autorizacionDelPleno

/-- Lo que permite el Art. 17 lo permite también el Art. 38. -/
theorem art38_no_mas_estricto (e : Bool) (d : DelitoImputado) (a : Bool)
    (h : privacionPermitidaArt17 e d = true) : privacionPermitidaArt38 e d a = true := by
  cases e <;> cases d <;> simp_all [privacionPermitidaArt17, privacionPermitidaArt38]

/-- Art. 38: "las y los vocales de las juntas provinciales, fuero de Corte
Provincial de Justicia. Sin embargo no se reconocerá este fuero en el caso de
violencia intrafamiliar." -/
def conservaFuero (violenciaIntrafamiliar : Bool) : Bool := !violenciaIntrafamiliar

/-! ## Arts. 27 y 28: convocatoria y votación en el Consejo Nacional Electoral -/

/-- Art. 27: las sesiones ordinarias "serán convocadas por quien esté
ejerciendo la presidencia con al menos doce horas de antelación." Art. 28: las
extraordinarias, "con anticipación de doce horas por lo menos". -/
def convocatoriaCNEATiempo (horasDeAntelacion : Nat) : Bool := 12 ≤ horasDeAntelacion

/-- Art. 28: la presidencia convoca "a solicitud de tres consejeras o consejeros
principales". Queda obligada cuando insisten: "si su petición no fuese acogida por la presidencia,
los peticionarios podrán insistir en su requerimiento y el presidente estará en la obligación de
convocarla". -/
def debeConvocarExtraordinaria (solicitantes : Nat) (insistieron : Bool) : Bool :=
  decide (3 ≤ solicitantes) && insistieron

/-- Art. 28: "Si la sesión tiene el quórum mínimo de tres, será necesario el
voto de todas las consejeras o consejeros presentes, para adoptar una
resolución." Con más presentes rige la mayoría del Art. 29. -/
def apruebaExtraordinaria (presentes aFavor : Nat) (presideAFavor : Bool) : Bool :=
  if presentes = 3 then aFavor == 3 else apruebaCNE presentes aFavor presideAFavor

/-- Con tres presentes, dos votos bastan en sesión ordinaria y no en una
extraordinaria. -/
example : apruebaCNE 3 2 false = true ∧ apruebaExtraordinaria 3 2 false = false := by decide

/-! ## Arts. 43 a 47 y 54: juntas receptoras del voto -/

/-- Art. 43: las juntas receptoras "se integrarán con un mínimo de tres vocales
y un máximo de cinco". -/
def vocalesJuntaReceptoraValido (vocales : Nat) : Bool := 3 ≤ vocales && vocales ≤ 5

/-- Art. 54: las del exterior "se integrarán con un mínimo de tres vocales y un
máximo de cinco". -/
def vocalesJuntaExteriorValido (vocales : Nat) : Bool := 3 ≤ vocales && vocales ≤ 5

theorem exterior_como_nacional (v : Nat) :
    vocalesJuntaExteriorValido v = vocalesJuntaReceptoraValido v := rfl

/-- Art. 43: "Cada junta estará compuesta por igual número de vocales
principales y suplentes". -/
def composicionJuntaValida (principales suplentes : Nat) : Bool :=
  vocalesJuntaReceptoraValido principales && principales == suplentes

/-- Art. 44: integran las juntas quienes "consten en el registro electoral y que
sepan leer y escribir." "La notificación de la designación a los vocales de las
juntas receptoras del voto se realizará hasta quince días antes de las
elecciones". -/
def puedeSerVocal (enElRegistro sabeLeerYEscribir : Bool) : Bool :=
  enElRegistro && sabeLeerYEscribir

def notificacionVocalATiempo (diasAntesDeLaEleccion : Nat) : Bool := 15 ≤ diasAntesDeLaEleccion

/-- Art. 45: "la o el vocal principal designado en primer lugar, cumplirá las
funciones de Presidente o Presidenta. A falta del designado, asumirá la
Presidencia cualquiera de los otros vocales, según el orden de sus
nombramientos. De concurrir sólo suplentes, se seguirá el mismo procedimiento."
Recibe el orden de nombramiento de los principales y de los suplentes
presentes; preside el primero. -/
def presideLaJunta (principalesPresentes suplentesPresentes : List Nat) : Option Nat :=
  match principalesPresentes.min? with
  | some p => some p
  | none => suplentesPresentes.min?

example : presideLaJunta [3, 2] [1] = some 2 := by decide
example : presideLaJunta [] [4, 2] = some 2 := by decide

/-- Art. 47: "Si pasados treinta (30) minutos desde la hora fijada para la
instalación, estuvieren presentes únicamente dos vocales y no concurriere
autoridad electoral alguna, aquellos podrán designar el tercer vocal de entre
los electores." -/
def vocalesDesignanTercero (minutosDeRetraso vocalesPresentes : Nat)
    (autoridadPresente : Bool) : Bool :=
  30 ≤ minutosDeRetraso && vocalesPresentes == 2 && !autoridadPresente

/-! ## Arts. 68, 69 y 75: Tribunal Contencioso Electoral -/

/-- Art. 68: "Se encuentran impedidos de integrar el Tribunal las y los
candidatos a cargos de elección popular; y, el personal en servicio activo de
las Fuerzas Armadas y de la Policía Nacional." -/
def puedeIntegrarTCE (candidato fuerzaPublicaActiva : Bool) : Bool :=
  !candidato && !fuerzaPublicaActiva

/-- Art. 69: el cargo es "incompatible con cualquier otra función, excepto con
la docencia universitaria fuera del horario de trabajo del Tribunal." -/
def otraFuncionCompatibleTCE (docenciaUniversitaria fueraDelHorario : Bool) : Bool :=
  docenciaUniversitaria && fueraDelHorario

/-- Art. 75: para ser Secretario General se requiere "tener título de tercer
nivel en Derecho" y haber ejercido la profesión, la judicatura o la docencia
"por un lapso mínimo de cinco años". La nacionalidad, los derechos políticos y
la probidad llegan calificados. -/
def puedeSerSecretarioTCE (otrosRequisitos tituloEnDerecho : Bool) (aniosDeEjercicio : Nat) :
    Bool :=
  otrosRequisitos && tituloEnDerecho && 5 ≤ aniosDeEjercicio

/-! ## Arts. 78 y 80: registro electoral -/

/-- Art. 78: el registro electoral es "el listado de personas mayores de
dieciséis años, habilitadas para votar en cada elección". -/
def enEdadDelRegistro (edad : Nat) : Bool := 16 ≤ edad

/-- Art. 78: el registro se entrega a las organizaciones "noventa días plazo
previo a la convocatoria". Las observaciones se presentan "en los quince días
posteriores a la resolución de entrega del mismo" y "serán absueltas en el plazo
máximo de diez días." El registro depurado "será publicado en el plazo máximo de
treinta días previo a la convocatoria". -/
def observacionRegistroATiempo (diasDesdeLaEntrega : Nat) : Bool := diasDesdeLaEntrega ≤ 15

def observacionAbsueltaATiempo (dias : Nat) : Bool := dias ≤ 10

def diasEntregaAntesDeConvocar : Nat := 90

def diasPublicacionAntesDeConvocar : Nat := 30

/-- Las observaciones caben en el tiempo que va de la entrega a la
publicación: quince días para presentarlas y diez para absolverlas son menos
que los sesenta que separan los dos hitos. -/
theorem observaciones_antes_de_publicar :
    15 + 10 ≤ diasEntregaAntesDeConvocar - diasPublicacionAntesDeConvocar := by decide

/-- Art. 80: "Constarán en los padrones electorales las personas que hayan
obtenido su cédula de identidad hasta el día que el Consejo Nacional Electoral
determine el cierre del registro." Días contados desde un mismo origen. -/
def constaEnElPadron (diaDeCedulacion diaDeCierre : Nat) : Bool := diaDeCedulacion ≤ diaDeCierre

/-- Art. 122: "Si el elector no consta en el padrón electoral no podrá sufragar
pero se le entregará un certificado de presentación." -/
def puedeSufragar (constaEnElPadron identidadComprobada : Bool) : Bool :=
  constaEnElPadron && identidadComprobada

/-! ## Arts. 87 y 90: convocatorias y periodicidad -/

/-- Art. 87: tras la destitución del Presidente o la disolución de la Asamblea,
"en un término de siete días después de la publicación de la resolución de
destitución o del respectivo decreto ejecutivo, el Consejo Nacional Electoral
convocará para una misma fecha a elecciones legislativas y presidenciales". -/
def convocatoriaMuerteCruzadaATiempo (diasDesdeLaPublicacion : Nat) : Bool :=
  diasDesdeLaPublicacion ≤ 7

/-- Art. 87: "El Consejo Nacional Electoral podrá disponer que las elecciones se
realicen en un plazo menor a ciento veinte días, contados a partir de la
convocatoria." No hay plazo mínimo. -/
def plazoElectoralMuerteCruzadaValido (_diasHastaLaEleccion : Nat) : Bool := true

/-- Art. 90: las elecciones seccionales "se realizarán cada cuatro años y no
serán concurrentes con las elecciones nacionales." -/
def eleccionSeccionalValida (aniosDesdeLaAnterior : Nat) (concurrenteConNacionales : Bool) :
    Bool :=
  aniosDesdeLaAnterior == 4 && !concurrenteConNacionales

/-! ## Arts. 125, 126 y 160: escrutinio en la junta y clases de voto -/

/-- Art. 125, numeral 1: si hay más papeletas que sufragantes, "por sorteo se
excluirán del escrutinio las papeletas excedentes"; si hay menos, "se
continuará el escrutinio con las papeletas existentes". -/
def papeletasEscrutadas (papeletas sufragantes : Nat) : Nat := min papeletas sufragantes

theorem nunca_mas_votos_que_sufragantes (p s : Nat) : papeletasEscrutadas p s ≤ s :=
  Nat.min_le_right p s

/-- Clase de un voto en el escrutinio. -/
inductive ClaseDeVoto where
  | valido
  | nulo
  | blanco
  deriving Repr, DecidableEq

/-- Lo que muestra una papeleta. -/
structure Papeleta where
  /-- Candidatos o binomios marcados en una elección unipersonal, o listas
  marcadas en una pluripersonal. -/
  marcas : Nat
  /-- Marca candidatos de listas distintas en una pluripersonal. -/
  entreListas : Bool
  /-- Lleva "nulo", "anulado" o tachaduras que muestran la voluntad de anular. -/
  anulada : Bool
  deriving Repr, DecidableEq

/-- Art. 126: son nulos los votos con "marcas por más de un candidato" o
binomio, cuando el elector "marque más de una lista en las elecciones
pluripersonales o exprese su preferencia por candidatos entre listas", y los
que lleven "nulo" o "anulado". "Los que no tengan marca alguna se considerarán
votos en blanco". -/
def claseDeVoto (p : Papeleta) : ClaseDeVoto :=
  if p.anulada || 1 < p.marcas || p.entreListas then .nulo
  else if p.marcas = 0 then .blanco
  else .valido

/-- Art. 160: "El elector indicará su preferencia por una sola lista según las
dignidades que correspondan." Un voto válido marca exactamente una lista. -/
theorem valido_una_sola_lista (p : Papeleta) (h : claseDeVoto p = .valido) : p.marcas = 1 := by
  unfold claseDeVoto at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i h1 h2
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
      omega

/-! ## Arts. 132 a 139: escrutinio en las juntas electorales -/

/-- Art. 132: las juntas se instalan en escrutinio "a partir de las diecisiete
horas (17h00) o diecinueve horas (19h00) en el caso de la Junta Especial del
Exterior". Es la misma hora en que termina el sufragio (`cierre`). -/
def horaInstalacionEscrutinio (exterior : Bool) : Nat := if exterior then 19 * 60 else 17 * 60

theorem escrutinio_al_cierre (x : Bool) : horaInstalacionEscrutinio x = cierre x := by
  cases x <;> rfl

/-- Art. 132: "El escrutinio no durará más de diez (10) días contados desde el
siguiente al que se realizaron las elecciones", salvo ampliación del Consejo. -/
def escrutinioATiempo (dias : Nat) (ampliadoPorElCNE : Bool) : Bool := ampliadoPorElCNE || dias ≤ 10

/-- Art. 138, numeral 1: "existe inconsistencia numérica cuando la diferencia
entre el número de sufragantes y el número de sufragios contabilizados en el
acta de escrutinio sea mayor a un punto porcentual." El punto se toma sobre los
sufragantes. -/
def inconsistenciaNumerica (sufragantes sufragios : Nat) : Bool :=
  sufragantes < 100 * (max sufragantes sufragios - min sufragantes sufragios)

example : inconsistenciaNumerica 300 303 = false ∧ inconsistenciaNumerica 300 304 = true :=
  by decide

/-- Firmas de un acta de la junta receptora. -/
structure FirmasDelActa where
  presidente : Bool
  secretario : Bool
  deriving Repr, DecidableEq

/-- Art. 134: "Se declararán suspensas las actas que presenten inconsistencias
numéricas o falta de firmas conjuntas del presidente y secretario". -/
def actaSuspensa (inconsistencia : Bool) (f : FirmasDelActa) : Bool :=
  inconsistencia || !(f.presidente && f.secretario)

/-- Art. 143, numeral 4: la votación es nula "Si las actas de escrutinio no
llevaren ni la firma del Presidente ni la del Secretario de la Junta". -/
def nulidadPorFirmas (f : FirmasDelActa) : Bool := !f.presidente && !f.secretario

/-- Un acta con una sola firma queda suspensa pero no anula la votación. -/
example : actaSuspensa false ⟨true, false⟩ = true ∧ nulidadPorFirmas ⟨true, false⟩ = false :=
  by decide

/-- Toda acta que anula la votación por falta de firmas está también suspensa. -/
theorem nula_implica_suspensa (i : Bool) (f : FirmasDelActa) (h : nulidadPorFirmas f = true) :
    actaSuspensa i f = true := by
  cases f with
  | mk p s => cases p <;> cases s <;> cases i <;> simp_all [nulidadPorFirmas, actaSuspensa]

/-- Art. 139: si falta el acta y no está en el paquete, se escrutan los votos
"siempre y cuando se presenten dos copias de los resúmenes de resultados
entregados a los sujetos políticos o de las actas." -/
def escrutaSinActa (actaEnElPaquete : Bool) (copiasPresentadas : Nat) : Bool :=
  !actaEnElPaquete && 2 ≤ copiasPresentadas

/-! ## Arts. 143, 144 y 148: nulidades y repetición -/

/-- Causas del Art. 143 para anular las votaciones de una junta. -/
structure HechosDeLaVotacion where
  diaUHoraDistintos : Bool
  sinPresidenteNiSecretario : Bool
  escrutinioEnOtroLugar : Bool
  suplantacionOFalsificacion : Bool
  firmas : FirmasDelActa
  papeletasNoSuministradas : Bool
  deriving Repr, DecidableEq

/-- Art. 143: "Se declarará la nulidad de las votaciones" en sus cinco
numerales. -/
def nulidadDeLaVotacion (h : HechosDeLaVotacion) : Bool :=
  h.diaUHoraDistintos || h.sinPresidenteNiSecretario || h.escrutinioEnOtroLugar ||
    h.suplantacionOFalsificacion || nulidadPorFirmas h.firmas || h.papeletasNoSuministradas

/-- Art. 144: "Se declarará la nulidad de los escrutinios" sin quórum legal, sin
"las firmas del Presidente y del Secretario" o si "se comprobare falsedad del
acta". Aquí basta que falte una de las dos firmas. -/
def nulidadDelEscrutinio (sinQuorum : Bool) (f : FirmasDelActa) (actaFalsa : Bool) : Bool :=
  sinQuorum || !(f.presidente && f.secretario) || actaFalsa

/-- Una firma faltante no anula la votación de la junta receptora y sí el
escrutinio de la junta electoral. -/
example : nulidadPorFirmas ⟨true, false⟩ = false ∧
    nulidadDelEscrutinio false ⟨true, false⟩ false = true := by decide

/-- Art. 148: si de la nulidad depende el resultado, el Consejo "dispondrá,
hasta dentro de diez días, que se repitan las elecciones cuyas votaciones
fueron anuladas." -/
def repeticionDispuestaATiempo (dias : Nat) : Bool := dias ≤ 10

/-! ## Arts. 167 y 167.1: reemplazos -/

/-- Sexo registrado de una autoridad, para la paridad. -/
inductive Sexo where
  | mujer
  | hombre
  deriving Repr, DecidableEq

/-- Art. 167: "se respetará el principio de paridad, eligiendo entre los
concejales a un hombre en caso de que la primera autoridad de la alcaldía sea
mujer o a una mujer, en caso que sea hombre." -/
def vicealcaldiaParitaria (alcaldia vicealcaldia : Sexo) : Bool := alcaldia != vicealcaldia

/-- Art. 167: si muere o falta definitivamente la autoridad electa antes de
posesionarse, "asumirá su dignidad el respectivo binomio o suplente"; si es la
alcaldía, "asumirá sus funciones quien sea designada como vicealcaldesa o
vicealcalde". -/
inductive Reemplazante where
  | binomioOSuplente
  | vicealcaldia
  deriving Repr, DecidableEq

def reemplazoAntesDePosesion (esAlcaldia : Bool) : Reemplazante :=
  if esAlcaldia then .vicealcaldia else .binomioOSuplente

/-- Art. 167.1: sin suplentes disponibles se convoca a "aquellos candidatos
principales y suplentes que sigan en la lista en el orden de votación"; para
asambleístas, después, "al candidato siguiente según la votación de la lista
nacional"; agotada la fuerza política, en ausencia definitiva, "el candidato o
candidata correspondiente de la siguiente lista más votada." Se toma el primero
disponible en ese orden. -/
def reemplazoArt167_1 (siguienteEnLaLista siguienteEnLaListaNacional
    siguienteListaMasVotada : Option Nat) : Option Nat :=
  siguienteEnLaLista <|> siguienteEnLaListaNacional <|> siguienteListaMasVotada

example : reemplazoArt167_1 none (some 7) (some 9) = some 7 := rfl

end LeyesEcuador.CodigoDemocracia
