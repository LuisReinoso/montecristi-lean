import LeyesEcuador.Constitucion.Asamblea

/-!
# Leyes: clases, iniciativa, sanción y objeción (Constitución, Arts. 132, 133 a 139)

Autor: Daniel Sánchez

Qué clase de ley es cada proyecto, quién puede presentarlo y con qué requisitos,
qué pasa con un proyecto de ley aprobado por la Asamblea según lo que haga el
Presidente (sancionarlo, callar u objetarlo total o parcialmente), y qué pasa
con un proyecto cuando la Corte Constitucional lo examina.

El texto del Art. 138 es el de la enmienda publicada en el R.O.-3S. 568,
30-V-2024. Antes de ella, ratificar el proyecto frente a una objeción parcial
también pedía las dos terceras partes de los miembros; desde 2024 basta la
mayoría absoluta.
-/

namespace LeyesEcuador.Constitucion

/-- Art. 137: "Sancionado el proyecto de ley o de no haber objeciones dentro
del plazo de treinta días posteriores a su recepción por parte de la
Presidenta o Presidente de la República, se promulgará la ley". -/
def plazoObjecion : Nat := 30

/-- El silencio equivale a sanción. `dias` son los días desde que el
Presidente recibió el proyecto. -/
def promulgadaPorSilencio (dias : Nat) (objetado : Bool) : Bool :=
  !objetado && plazoObjecion < dias

/-- Art. 138, objeción total:

> Si la Presidenta o Presidente de la República objeta totalmente el proyecto
> de ley, la Asamblea podrá volver a considerarlo solamente después de un año
> contado a partir de la fecha de la objeción. Transcurrido este plazo, la
> Asamblea podrá ratificarlo en un solo debate, con el voto favorable de las
> dos terceras partes de sus miembros

`dias` son los días desde la objeción. Un año son 365 días (I-02). -/
def ratificaTrasObjecionTotal (dias votos miembros : Nat) : Bool :=
  365 ≤ dias && alMenos 2 3 votos miembros

/-- Antes de un año, ningún número de votos supera una objeción total. -/
theorem objecion_total_un_anio (dias votos miembros : Nat) (h : dias < 365) :
    ratificaTrasObjecionTotal dias votos miembros = false := by
  simp [ratificaTrasObjecionTotal]
  omega

/-- Lo que hace la Asamblea ante una objeción parcial. -/
inductive DecisionParcial where
  /-- "allanarse a ella y enmendar el proyecto con el voto favorable de la
  mayoría de asistentes a la sesión". -/
  | allanarse
  /-- "ratificar el proyecto inicialmente aprobado, con el voto de su mayoría
  absoluta". `dia` cuenta desde la entrega de la objeción. -/
  | ratificar (dia votos miembros : Nat)
  /-- No la trata. -/
  | nada
  deriving Repr

/-- El texto que se publica después de una objeción parcial. -/
inductive TextoPublicado where
  /-- El que aprobó la Asamblea. -/
  | original
  /-- El que propuso el Presidente en su objeción. -/
  | conObjecion
  deriving Repr, DecidableEq

/-- Art. 138, objeción parcial: la Asamblea la examina "dentro del plazo de
treinta días, contados a partir de la fecha de su entrega", y "Si la
Asamblea no considera la objeción en el plazo señalado, se entenderá que se
ha allanado a ésta". El texto original solo sobrevive si se ratifica a
tiempo con mayoría absoluta; una ratificación que no reúne esos votos se
trata como si la Asamblea no hubiera decidido (I-19). -/
def textoTrasObjecionParcial : DecisionParcial → TextoPublicado
  | .ratificar dia votos miembros =>
      if dia ≤ plazoObjecion && mayoriaDeLaAsamblea votos miembros then .original else .conObjecion
  | _ => .conObjecion

/-- Sin mayoría absoluta de los miembros se publica el texto del Presidente. -/
theorem sin_mayoria_gana_la_objecion (dia votos miembros : Nat)
    (h : mayoriaDeLaAsamblea votos miembros = false) :
    textoTrasObjecionParcial (.ratificar dia votos miembros) = .conObjecion := by
  simp [textoTrasObjecionParcial, h]

/-- Si la Asamblea deja pasar los treinta días, se publica el texto del
Presidente. -/
theorem tarde_gana_la_objecion (dia votos miembros : Nat) (h : plazoObjecion < dia) :
    textoTrasObjecionParcial (.ratificar dia votos miembros) = .conObjecion := by
  have : ¬ dia ≤ 30 := by simp [plazoObjecion] at h; omega
  simp [textoTrasObjecionParcial, plazoObjecion, this]

/-- Los votos que superan una objeción total superan una parcial: dos
tercios de los miembros son mayoría absoluta. -/
theorem total_pide_mas_que_parcial (dias votos miembros : Nat) (hm : 4 ≤ miembros)
    (h : ratificaTrasObjecionTotal dias votos miembros = true) :
    textoTrasObjecionParcial (.ratificar 1 votos miembros) = .original := by
  simp [ratificaTrasObjecionTotal] at h
  have := dos_tercios_es_mayoria_de_la_asamblea votos miembros hm h.2
  simp [textoTrasObjecionParcial, plazoObjecion, this]

/-! ## Art. 133: leyes orgánicas y ordinarias -/

/-- Las materias que el Art. 133 reserva a las leyes orgánicas, y las demás. -/
inductive MateriaLey where
  /-- "Las que regulen la organización y funcionamiento de las instituciones
  creadas por la Constitución." -/
  | institucionesConstitucionales
  /-- "Las que regulen el ejercicio de los derechos y garantías
  constitucionales." -/
  | derechosYGarantias
  /-- "Las que regulen la organización, competencias, facultades y
  funcionamiento de los gobiernos autónomos descentralizados." -/
  | gobiernosAutonomos
  /-- "Las relativas al régimen de partidos políticos y al sistema electoral." -/
  | partidosYElectoral
  /-- "Las demás serán leyes ordinarias". -/
  | otra
  deriving Repr, DecidableEq

def esOrganica : MateriaLey → Bool
  | .otra => false
  | _ => true

/-- Art. 133: la expedición, reforma, derogación e interpretación de las leyes
orgánicas "requerirán mayoría absoluta de los miembros de la Asamblea Nacional".
El texto no fija la mayoría de las leyes ordinarias (I-26). -/
def aprobaLeyOrganica (votos miembros : Nat) : Bool := mayoriaDeLaAsamblea votos miembros

/-- Art. 133: "Las demás serán leyes ordinarias, que no podrán modificar ni
prevalecer sobre una ley orgánica." Una ley puede modificar a otra si es
orgánica o si la modificada es ordinaria. -/
def puedeModificar (dictada modificada : MateriaLey) : Bool :=
  esOrganica dictada || !esOrganica modificada

/-- Una ley ordinaria no modifica una orgánica. -/
theorem ordinaria_no_modifica_organica (dictada modificada : MateriaLey)
    (hd : esOrganica dictada = false) (hm : esOrganica modificada = true) :
    puedeModificar dictada modificada = false := by
  simp [puedeModificar, hd, hm]

/-- Solo "las demás" materias son ordinarias: toda otra es orgánica. -/
theorem solo_otra_es_ordinaria (m : MateriaLey) (h : esOrganica m = false) :
    m = .otra := by
  cases m <;> simp_all [esOrganica]

example : aprobaLeyOrganica 76 151 = false := by decide
example : aprobaLeyOrganica 77 151 = true := by decide
example : puedeModificar .otra .partidosYElectoral = false := by decide
example : puedeModificar .partidosYElectoral .otra = true := by decide

/-! ## Arts. 134 a 136: iniciativa y requisitos de los proyectos -/

/-- Art. 134, numeral 1: los asambleístas presentan proyectos "con el apoyo de
una bancada legislativa o de al menos el cinco por ciento de los miembros de la
Asamblea Nacional". -/
def iniciativaAsambleista (tieneBancada : Bool) (apoyos miembros : Nat) : Bool :=
  tieneBancada || alMenos 1 20 apoyos miembros

/-- Un apoyo que llega al diez por ciento llega también al cinco por ciento. -/
theorem diez_por_ciento_incluye_cinco (apoyos miembros : Nat)
    (h : alMenos 1 10 apoyos miembros = true) : alMenos 1 20 apoyos miembros = true := by
  simp only [alMenos, decide_eq_true_eq] at h ⊢
  omega

example : iniciativaAsambleista false 7 151 = false := by decide
example : iniciativaAsambleista false 8 151 = true := by decide

/-- Art. 134, numeral 5: la iniciativa ciudadana exige "el respaldo de por lo
menos el cero punto veinticinco por ciento de las ciudadanas y ciudadanos
inscritos en el padrón electoral nacional". Es una fracción de 1/400. -/
def iniciativaCiudadana (respaldos padron : Nat) : Bool := alMenos 1 400 respaldos padron

example : iniciativaCiudadana 32500 13000000 = true := by decide
example : iniciativaCiudadana 32499 13000000 = false := by decide

/-- Lo que puede ser materia de un proyecto. -/
inductive MateriaProyecto where
  /-- Crear, modificar o suprimir impuestos. -/
  | impuestos
  /-- Aumentar el gasto público. -/
  | aumentoGastoPublico
  /-- Modificar la división político administrativa del país. -/
  | divisionPoliticoAdministrativa
  /-- Cualquier otra materia. -/
  | otra
  deriving Repr, DecidableEq

/-- Art. 135: "Sólo la Presidenta o Presidente de la República podrá presentar
proyectos de ley que creen, modifiquen o supriman impuestos, aumenten el gasto
público o modifiquen la división político administrativa del país." El artículo
no dice "exonerar", que sí aparece en el Art. 301. -/
def soloPresidencia : MateriaProyecto → Bool
  | .otra => false
  | _ => true

example : soloPresidencia .impuestos = true := by decide
example : soloPresidencia .otra = false := by decide

/-- Lo que el Art. 136 exige de un proyecto. -/
structure ProyectoLey where
  unaSolaMateria : Bool
  exposicionDeMotivos : Bool
  articuladoPropuesto : Bool
  derogacionesExpresas : Bool
  deriving Repr

/-- Art. 136: "Los proyectos de ley deberán referirse a una sola materia y serán
presentados" a la Presidencia de la Asamblea "con la suficiente exposición de
motivos, el articulado que se proponga y la expresión clara de los artículos que
con la nueva ley se derogarían o se reformarían". "Si el proyecto no reúne estos
requisitos no se tramitará." La suficiencia de la exposición se recibe como dato
(I-31). -/
def seTramita (p : ProyectoLey) : Bool :=
  p.unaSolaMateria && p.exposicionDeMotivos && p.articuladoPropuesto
    && p.derogacionesExpresas

/-- Un proyecto que no dice qué artículos deroga o reforma no se tramita, aunque
todo lo demás esté bien. -/
theorem sin_derogaciones_no_se_tramita (p : ProyectoLey) (h : p.derogacionesExpresas = false) :
    seTramita p = false := by
  simp [seTramita, h]

/-! ## Art. 139: dictamen de inconstitucionalidad -/

/-- Art. 139: el dictamen de la Corte Constitucional "lo emitirá dentro del plazo
de treinta días". -/
def plazoDictamenCC : Nat := 30

inductive DictamenCC where
  | inconstitucionalidadTotal
  | inconstitucionalidadParcial
  | sinInconstitucionalidad
  deriving Repr, DecidableEq

inductive DestinoProyecto where
  | archivado
  | enmendadoPasaASancion
  | promulgado
  deriving Repr, DecidableEq

/-- Art. 139: "Si el dictamen confirmara la inconstitucionalidad total del
proyecto, éste será archivado, y si esta fuera parcial, la Asamblea Nacional
realizará las enmiendas necesarias para que el proyecto pase a la sanción de la
Presidenta o Presidente de la República. Si la Corte Constitucional dictamina que
no hay inconstitucionalidad, la Asamblea Nacional lo promulgará y ordenará su
publicación." -/
def destinoTrasDictamen : DictamenCC → DestinoProyecto
  | .inconstitucionalidadTotal => .archivado
  | .inconstitucionalidadParcial => .enmendadoPasaASancion
  | .sinInconstitucionalidad => .promulgado

/-- Solo la inconstitucionalidad total archiva el proyecto. -/
theorem solo_total_archiva (d : DictamenCC) (h : destinoTrasDictamen d = .archivado) :
    d = .inconstitucionalidadTotal := by
  cases d <;> simp_all [destinoTrasDictamen]

def dictamenATiempo (dias : Nat) : Bool := dias ≤ plazoDictamenCC

example : dictamenATiempo 30 = true := by decide
example : dictamenATiempo 31 = false := by decide

/-! ## Art. 132: qué requiere ley -/

/-- Lo que la Asamblea quiere hacer. -/
inductive ActoDeLaAsamblea where
  | regularDerechos
  | tipificarInfracciones
  | crearModificarOSuprimirTributos
  | atribuirCompetenciasAGad
  | modificarDivisionTerritorial (soloParroquias : Bool)
  | facultadNormativaAOrganismosDeControl
  | otraAtribucion
  deriving Repr, DecidableEq

/-- Art. 132: "Las atribuciones de la Asamblea Nacional que no requieran de la expedición de una
ley se ejercerán a través de acuerdos o resoluciones." Requieren ley los seis casos del
artículo; en la división político-administrativa, "excepto en lo relativo a las parroquias". -/
def requiereLey : ActoDeLaAsamblea → Bool
  | .modificarDivisionTerritorial soloParroquias => !soloParroquias
  | .otraAtribucion => false
  | _ => true

theorem tributo_requiere_ley : requiereLey .crearModificarOSuprimirTributos = true := rfl

theorem parroquias_sin_ley : requiereLey (.modificarDivisionTerritorial true) = false := rfl

/-- Lo que no requiere ley se hace por acuerdo o resolución. -/
inductive FormaDelActo where
  | ley
  | acuerdoOResolucion
  deriving Repr, DecidableEq

def formaDelActo (a : ActoDeLaAsamblea) : FormaDelActo :=
  if requiereLey a then .ley else .acuerdoOResolucion

theorem infracciones_por_ley : formaDelActo .tipificarInfracciones = .ley := rfl

end LeyesEcuador.Constitucion
