import LeyesEcuador.CodigoTributario.PlazosTributarios
import LeyesEcuador.Constitucion.ControlSocial

/-!
# Junta de Regulación y Superintendencia de Competencia Económica (LORCPM, Arts. 35, 36, 37, 38, 43, 44, 45, 46 y 47)

Autor: Daniel Sánchez

Quién regula y quién sanciona. La Junta de Regulación es de la Función Ejecutiva; la
Superintendencia, de la Función de Transparencia y Control Social. El módulo da quién vota en la
Junta, los requisitos, el período y el cese del Superintendente, y las prohibiciones de sus
servidores, incluido el año sin ejercer en la materia tras dejar el cargo.

Fuente: Ley Orgánica de Regulación y Control del Poder de Mercado, R.O.-S. 555, 13-X-2011, texto
consolidado de Lexis con última reforma del 24-VII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.PoderDeMercado

open CodigoTributario (Fecha sumarAnios)

/-! ## Arts. 35 y 36: Junta de Regulación y órganos -/

/-- Quienes asisten a la Junta de Regulación. -/
inductive AsistenteALaJunta where
  | produccion
  | politicaEconomica
  | sectoresEstrategicos
  | desarrolloSocial
  | superintendente
  deriving DecidableEq, Repr

/-- Art. 35: la Junta "estará integrada por las máximas autoridades de las carteras de estado, o sus
delegados, a cargo de la Producción, la Política Económica, los Sectores Estratégicos y el
Desarrollo Social." El Superintendente "participará en las sesiones de la Junta de Regulación en
calidad de invitado con voz informativa pero sin voto." -/
def votaEnLaJunta : AsistenteALaJunta → Bool
  | .superintendente => false
  | _ => true

/-- La Junta tiene cuatro votos: un número par, y la ley no dice cómo se resuelve un empate. -/
theorem junta_de_cuatro_votos :
    ([AsistenteALaJunta.produccion, .politicaEconomica, .sectoresEstrategicos, .desarrolloSocial,
      .superintendente].filter votaEnLaJunta).length = 4 := by decide

/-- Art. 35: la Junta puede dictar normas generales "en las materias propias de su competencia, sin
que puedan alterar o innovar las disposiciones legales." Art. 37: las de la Superintendencia tampoco
pueden alterar "las disposiciones legales y las regulaciones expedidas por la Junta de
Regulación." -/
def normaTecnicaValida (laDictaLaSuperintendencia enSuCompetencia alteraLaLey
    alteraRegulacionDeLaJunta : Bool) : Bool :=
  enSuCompetencia && !alteraLaLey && !(laDictaLaSuperintendencia && alteraRegulacionDeLaJunta)

/-- La misma regla que cambia una regulación de la Junta vale si la dicta la Junta y no vale si la
dicta la Superintendencia. -/
example : normaTecnicaValida false true false true = true ∧
    normaTecnicaValida true true false true = false := by decide

/-- Art. 36: "Se crearán al menos dos órganos especializados, uno de investigación; y, otro órgano de
resolución de primera instancia, el cual será colegiado y estará conformado por 5 integrantes." -/
def estructuraMinima (hayOrganoDeInvestigacion hayOrganoDeResolucion : Bool)
    (integrantesDelDeResolucion : Nat) : Bool :=
  hayOrganoDeInvestigacion && hayOrganoDeResolucion && integrantesDelDeResolucion == 5

/-- Lo que emite la Superintendencia cuando se le pregunta. -/
inductive Pronunciamiento where
  /-- Opinión sobre leyes, reglamentos y actos administrativos. -/
  | opinionSobreNormas
  /-- Respuesta a una consulta de aplicación de la ley a un caso particular. -/
  | absolucionDeConsulta
  deriving DecidableEq, Repr

/-- Art. 38, numeral 9: las opiniones sobre leyes, reglamentos y actos se dan "sin que tales
opiniones tengan efecto vinculante." Art. 44, numeral 15: las consultas sobre la aplicación de la ley
"tendrán carácter vinculante para el consultante." -/
def obligaA (p : Pronunciamiento) (esElConsultante : Bool) : Bool :=
  p == .absolucionDeConsulta && esElConsultante

/-- La respuesta a una consulta no obliga a los competidores de quien preguntó. -/
theorem consulta_no_obliga_a_terceros (p : Pronunciamiento) : obligaA p false = false := by
  simp [obligaA]

/-! ## Arts. 43 y 45: el Superintendente -/

/-- Quien aspira a ser Superintendente. -/
structure Aspirante where
  ecuatoriano : Bool
  derechosDeParticipacion : Bool
  /-- Título de cuarto nivel en materias afines a la competencia económica. -/
  cuartoNivelAfin : Bool
  aniosDeExperiencia : Nat
  /-- Períodos que ya fue nombrado Superintendente. -/
  periodosAnteriores : Nat
  deriving DecidableEq, Repr

/-- Art. 43: "se requiere ser ecuatoriano, estar en ejercicio de los derechos de participación,
tener título académico de cuarto nivel en materias afines a la competencia económica, y experiencia
profesional de 10 años." Los diez años son un mínimo. Y "podrá ser reelegido por una sola vez": caben
dos períodos (I-3012). -/
def cumpleRequisitos (a : Aspirante) : Bool :=
  a.ecuatoriano && a.derechosDeParticipacion && a.cuartoNivelAfin &&
    decide (10 ≤ a.aniosDeExperiencia) && decide (a.periodosAnteriores ≤ 1)

/-- Art. 43: "El Superintendente será nombrado por el Consejo de Participación Ciudadana y Control
Social, de una terna enviada por el Presidente de la República para tal efecto". Es la regla del
Art. 213 de la Constitución, con los requisitos de la ley. -/
def nombramientoValido (a : Aspirante) (enTernaDeLaPresidencia nombradoPorElConsejo : Bool) : Bool :=
  Constitucion.puedeSerSuperintendente enTernaDeLaPresidencia nombradoPorElConsejo &&
    cumpleRequisitos a

/-- Quien cumple todos los requisitos tampoco puede ser nombrado si no está en la terna. -/
theorem sin_terna_no_hay_nombramiento (a : Aspirante) (n : Bool) :
    nombramientoValido a false n = false := by
  simp [nombramientoValido, Constitucion.superintendente_sin_terna_no_es_valido]

example : cumpleRequisitos ⟨true, true, true, 10, 1⟩ = true ∧
    cumpleRequisitos ⟨true, true, true, 9, 0⟩ = false ∧
    cumpleRequisitos ⟨true, true, true, 20, 2⟩ = false := by decide

/-- Art. 43: "El Superintendente desempeñará sus funciones por cinco años". El período es el que la
Constitución fija en el Art. 205 para la Función de Transparencia. -/
def aniosDelSuperintendente : Nat := 5

/-- El período de la ley es el de la Constitución. -/
theorem periodo_igual_al_constitucional :
    aniosDelSuperintendente = Constitucion.mandatoRepresentante false := rfl

/-- Art. 43: el reemplazo por renuncia o ausencia definitiva "también durará cinco años en sus
funciones". No completa el período de quien se fue: empieza uno nuevo. -/
def finDelPeriodo (posesion : Fecha) : Fecha := sumarAnios posesion aniosDelSuperintendente

example : finDelPeriodo ⟨2024, 2, 29⟩ = ⟨2029, 2, 28⟩ := by decide

/-- Causas de cese del Art. 45. -/
inductive CausaDeCese where
  /-- 1. "Sentencia condenatoria ejecutoriada." -/
  | sentenciaCondenatoria (ejecutoriada : Bool)
  /-- 2. "Incompatibilidad superveniente." -/
  | incompatibilidad
  /-- 3. Incapacidad, con sus días de calendario y si la comprobó la Asamblea. -/
  | incapacidad (diasCalendario : Nat) (comprobadaPorLaAsamblea : Bool)
  /-- 4. Censura y destitución previo enjuiciamiento político. -/
  | censuraYDestitucion
  | muerte
  | renunciaVoluntaria
  deriving DecidableEq, Repr

/-- Art. 45: cesa por "Incapacidad mental o física, debidamente comprobada por la Asamblea Nacional,
que impidiere el ejercicio del cargo durante más de ciento ochenta días calendario." -/
def cesaEnElCargo : CausaDeCese → Bool
  | .sentenciaCondenatoria ejecutoriada => ejecutoriada
  | .incapacidad dias comprobada => decide (180 < dias) && comprobada
  | _ => true

/-- Con 180 días exactos no cesa; con 181 sí, si la Asamblea la comprobó. -/
example : cesaEnElCargo (.incapacidad 180 true) = false ∧
    cesaEnElCargo (.incapacidad 181 true) = true ∧
    cesaEnElCargo (.incapacidad 400 false) = false := by decide

/-! ## Arts. 46 y 47: servidores de la Superintendencia -/

/-- Art. 46: los servidores deberán dedicarse "en forma exclusiva y a tiempo completo a las labores
inherentes a su función, salvo los casos de docencia en entidades de educación superior." -/
def otraActividadPermitida (esDocenciaEnEducacionSuperior : Bool) : Bool :=
  esDocenciaEnEducacionSuperior

/-- Art. 46: no pueden ser nombrados quienes no cumplan los requisitos del cargo "o quienes tengan
intereses en las áreas que vayan a ser controladas." -/
def puedeSerServidor (cumpleRequisitosDelCargo tieneInteresesEnElArea : Bool) : Bool :=
  cumpleRequisitosDelCargo && !tieneInteresesEnElArea

/-- Art. 46: quienes hayan sido servidores "no podrán ejercer actividades profesionales en áreas
afines a la materia regulada bajo esta ley durante el lapso de un año contado a partir de la fecha
en que dichos servidores o funcionarios hubieren cesado en sus funciones; se exceptúa de esta
disposición al personal administrativo que por la naturaleza de sus funciones no hubiere tenido
acceso a la información ni a los expedientes". La prohibición dura hasta el mismo día del año
siguiente, inclusive (I-3013).

La sentencia 16-21-IN/25 desestimó la demanda contra este inciso. -/
def puedeEjercerEnLaMateria (cese hoy : Fecha) (administrativo tuvoAcceso : Bool) : Bool :=
  (administrativo && !tuvoAcceso) || !hoy.noDespues (sumarAnios cese 1)

example : puedeEjercerEnLaMateria ⟨2026, 3, 15⟩ ⟨2027, 3, 15⟩ false true = false ∧
    puedeEjercerEnLaMateria ⟨2026, 3, 15⟩ ⟨2027, 3, 16⟩ false true = true := by decide

/-- Ser personal administrativo no basta: quien vio expedientes espera el año igual que los
demás. -/
theorem administrativo_con_acceso_espera (cese hoy : Fecha) :
    puedeEjercerEnLaMateria cese hoy true true = puedeEjercerEnLaMateria cese hoy false true := rfl

/-- Art. 47: se puede informar sobre lo reservado solo "a los Jueces, Tribunales y Órganos
competentes de la Función Judicial y sólo por disposición expresa de juez". Violar el deber "se
considerará como causal de destitución." -/
def revelacionLicita (aLaFuncionJudicial ordenExpresaDeJuez : Bool) : Bool :=
  aLaFuncionJudicial && ordenExpresaDeJuez

/-- Entregar el expediente a un tribunal sin orden expresa también viola la reserva. -/
theorem sin_orden_no_se_revela (j : Bool) : revelacionLicita j false = false := by
  simp [revelacionLicita]

end LeyesEcuador.PoderDeMercado
