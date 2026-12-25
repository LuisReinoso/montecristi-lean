import LeyesEcuador.Constitucion.Educacion
import LeyesEcuador.Educacion.LoeiGobierno
import LeyesEcuador.Educacion.LoeiNiveles
import LeyesEcuador.Educacion.LoeiProteccion

/-!
# Apoyo a estudiantes, convivencia y formación docente (LOEI, Arts. 37, 44, 58, 59, 61, 66, 76, 81, 86, 96, 114 a 117, 135, 139, 144 y 146)

Autor: Daniel Sánchez

Cuántos profesionales de consejería y de inclusión hacen falta, cómo se distingue el acoso del
conflicto entre iguales, y qué se pide a los docentes de la educación bilingüe.
-/

namespace LeyesEcuador.Educacion

/-! ## Arts. 37 y 44: qué obliga y qué se vota -/

/-- Actos del Consejo Nacional de Educación. -/
inductive ActoDelConsejoNacional where
  | informeDiagnostico
  | recomendacionDeLaVeedora
  deriving Repr, DecidableEq

/-- Art. 37, literal a: el Consejo presenta "un informe diagnóstico con carácter vinculante para el diseño
de la política pública de la Autoridad Educativa Nacional". Las recomendaciones de la instancia veedora
no obligan (Art. 30). -/
def actoVinculante : ActoDelConsejoNacional → Bool
  | .informeDiagnostico => true
  | .recomendacionDeLaVeedora => recomendacionObliga .veedora

/-- El mismo órgano emite un acto que obliga y otro que no. -/
theorem consejo_obliga_solo_con_el_informe : actoVinculante .informeDiagnostico = true ∧
    actoVinculante .recomendacionDeLaVeedora = false := ⟨rfl, rfl⟩

/-- Art. 44: las instituciones particulares participan con un representante en el Consejo Académico "con
voz y voto exclusivamente en temas pedagógicos." -/
def votaEnElConsejoAcademico (esParticular temaPedagogico : Bool) : Bool :=
  !esParticular || temaPedagogico

example : votaEnElConsejoAcademico true false = false := by decide

/-! ## Arts. 66 y 76: inclusión y consejería estudiantil -/

/-- Art. 66: las instituciones "deberán contar con al menos una o un docente de apoyo a la inclusión". No
depende del número de estudiantes. -/
def cumpleDocenteDeInclusion (docentesDeApoyo : Nat) : Bool := decide (1 ≤ docentesDeApoyo)

/-- Art. 76: "cada profesional de los Departamentos de Consejería Estudiantil atenderá un máximo de
cuatrocientos cincuenta estudiantes". Profesionales que hacen falta, redondeados hacia arriba porque es un
máximo por persona. -/
def profesionalesDeConsejeria (estudiantes : Nat) : Nat := (estudiantes + 449) / 450

/-- Con ese número, nadie atiende a más de cuatrocientos cincuenta. -/
theorem consejeria_alcanza (e : Nat) : e ≤ 450 * profesionalesDeConsejeria e := by
  simp only [profesionalesDeConsejeria]; omega

/-- Y con uno menos no alcanza. -/
theorem consejeria_es_el_minimo (e k : Nat) (h : k < profesionalesDeConsejeria e) : 450 * k < e := by
  simp only [profesionalesDeConsejeria] at h; omega

example : profesionalesDeConsejeria 450 = 1 ∧ profesionalesDeConsejeria 451 = 2 := by decide

/-- Quién da la consejería estudiantil a una institución. -/
inductive ServicioDeConsejeria where
  | departamentoPropio
  | institucionNucleo
  deriving Repr, DecidableEq

/-- Art. 76: en las instituciones "con menos de cuatrocientos cincuenta estudiantes, lo realizarán las
instituciones educativas núcleo, que son aquellas que cuentan con un Departamento de Consejería
Estudiantil." -/
def servicioDeConsejeria (estudiantes : Nat) : ServicioDeConsejeria :=
  if estudiantes < 450 then .institucionNucleo else .departamentoPropio

example : servicioDeConsejeria 449 = .institucionNucleo ∧
    servicioDeConsejeria 450 = .departamentoPropio := by decide

/-! ## Arts. 81 y 96: estudios en el exterior y refuerzo -/

/-- Art. 81: "En ningún caso, las autoridades del ramo dictarán resoluciones que limiten el derecho a la
educación de persona alguna, sin importar cual fuere su condición u origen." -/
def resolucionSobreEstudiosValida (limitaElDerecho : Bool) : Bool := !limitaElDerecho

/-- Art. 96: los cursos de refuerzo tienen "carácter gratuito" también en las instituciones particulares, y
se brindan a los estudiantes "con algún tipo de vulnerabilidad y que lo soliciten a la institución." Precio
del curso, si toca. -/
def precioDelRefuerzo (_s : Sostenimiento) (vulnerable loSolicita : Bool) : Option Nat :=
  if vulnerable && loSolicita then some 0 else none

/-- Una institución particular, que puede cobrar pensiones, no puede cobrar el refuerzo. -/
theorem particular_no_cobra_refuerzo : cobroPermitido .particular false = true ∧
    precioDelRefuerzo .particular true true = some 0 := by decide

/-! ## Arts. 58, 59 y 61: qué abre cada bachillerato -/

/-- Clases de bachillerato. -/
inductive Bachillerato where
  | general
  | complementarioEnArtes
  | internacional
  deriving Repr, DecidableEq

/-- Art. 59: "Todos los bachilleratos habilitan el acceso al Sistema de Educación Superior." Art. 61: los
títulos de bachillerato "habilitan para las diferentes carreras que ofrece la educación superior." -/
def habilitaParaLaSuperior (_b : Bachillerato) : Bool := true

/-- Art. 58: el título de Bachiller en Artes "será requisito indispensable para continuar con estudios
artísticos de nivel superior." -/
def habilitaParaArtesEnLaSuperior : Bachillerato → Bool
  | .complementarioEnArtes => true
  | _ => false

/-- El Art. 58 limita, para los estudios artísticos, lo que los Arts. 59 y 61 dan a todos los
bachilleres. -/
theorem artes_es_la_excepcion : habilitaParaLaSuperior .general = true ∧
    habilitaParaArtesEnLaSuperior .general = false := ⟨rfl, rfl⟩

/-! ## Art. 86: pensiones en los planteles de las Fuerzas Armadas y la Policía -/

/-- Destino que se da a lo recaudado. -/
inductive DestinoDePensiones where
  | mantenimientoDeInfraestructura
  | equipamientoTecnologico
  | investigacionCientifica
  | otro
  deriving Repr, DecidableEq

/-- Art. 86: lo recaudado por matrículas, pensiones y donaciones se usa "exclusivamente para atender las
necesidades de mantenimiento de la infraestructura, equipamiento tecnológico e investigación científica
de la respectiva unidad educativa." -/
def destinoDePensionesValido (d : DestinoDePensiones) : Bool := d != .otro

/-- Con las pensiones no se pueden pagar sueldos ni otros gastos. -/
example : destinoDePensionesValido .otro = false := by decide

/-! ## Arts. 114 a 117: violencia, acoso, hostigamiento y conflicto -/

/-- Papel de una persona en la comunidad educativa. -/
inductive Miembro where
  | estudiante
  | docenteOAutoridad
  | otroMiembro
  deriving Repr, DecidableEq

/-- Una conducta entre miembros de la comunidad educativa. -/
structure Conducta where
  autor : Miembro
  afectado : Miembro
  deliberada : Bool
  causaDanio : Bool
  episodios : Nat
  /-- Hay superioridad del autor, indefensión del afectado o relación de poder. -/
  desigualdad : Bool
  finDeMaltratar : Bool
  deriving Repr, DecidableEq

/-- Art. 114: es violencia escolar la conducta deliberada "que cause muerte, daño o sufrimiento físico,
sexual, emocional o psicológico al o los estudiantes". -/
def esViolenciaEscolar (c : Conducta) : Bool :=
  c.deliberada && c.causaDanio && c.afectado == .estudiante

/-- Art. 115: el acoso escolar es una agresión u hostigamiento "directa o indirecta, repetitiva, realizada
fuera o dentro del establecimiento educativo por estudiantes", "valiéndose para ello de una situación de
superioridad o de indefensión". Repetitiva es al menos dos veces (I-2319). -/
def esAcosoEscolar (c : Conducta) : Bool :=
  c.autor == .estudiante && c.afectado == .estudiante && decide (2 ≤ c.episodios) && c.desigualdad &&
    c.causaDanio

/-- Art. 116: el hostigamiento académico es "el maltrato cruel que exhibe una autoridad o un docente contra
uno o varios estudiantes con el fin de maltratarlo o humillarlo." -/
def esHostigamientoAcademico (c : Conducta) : Bool :=
  c.autor == .docenteOAutoridad && c.afectado == .estudiante && c.finDeMaltratar

/-- Art. 117: el conflicto escolar es una oposición "sin que medie una relación de poder" y "que no sea
considerada en los términos de la Ley como violencia o acoso escolar." -/
def esConflictoEscolar (c : Conducta) : Bool :=
  !c.desigualdad && !esViolenciaEscolar c && !esAcosoEscolar c

/-- El mismo hecho no es a la vez acoso y conflicto. Solo el conflicto admite diálogo (Art. 125). -/
theorem acoso_no_es_conflicto (c : Conducta) (h : esAcosoEscolar c = true) :
    esConflictoEscolar c = false := by
  simp [esConflictoEscolar, h]

/-- Lo que hace un docente nunca es acoso escolar en el sentido del Art. 115: puede ser violencia u
hostigamiento académico. -/
theorem docente_no_comete_acoso_escolar (c : Conducta) (h : c.autor = .docenteOAutoridad) :
    esAcosoEscolar c = false := by
  simp [esAcosoEscolar, h]

/-- Una sola agresión deliberada entre estudiantes es violencia, aunque no sea acoso. -/
example : esViolenciaEscolar ⟨.estudiante, .estudiante, true, true, 1, true, true⟩ = true ∧
    esAcosoEscolar ⟨.estudiante, .estudiante, true, true, 1, true, true⟩ = false := by decide

/-! ## Arts. 135, 139 y 144: evaluación y formación -/

/-- Art. 135, literal a: el Instituto evalúa "de acuerdo con un plan estratégico de cuatro años". Art. 139,
literal a: la Junta lo actualiza "por lo menos cada cuatro años". Días desde la última actualización, con
años de 365 días (I-02). -/
def planEstrategicoVigente (diasDesdeLaActualizacion : Nat) : Bool :=
  decide (diasDesdeLaActualizacion ≤ 4 * 365)

/-- Art. 144: la Universidad Nacional de Educación "será gratuita hasta el tercer nivel." -/
def unaeGratuita : Constitucion.NivelEducativo → Bool
  | .cuarto => false
  | _ => true

/-- Es la gratuidad del Art. 356 de la Constitución: el posgrado en docencia, que da la categoría G y se
pide para ascender, puede cobrarse. -/
theorem unae_igual_constitucion (n : Constitucion.NivelEducativo) :
    unaeGratuita n = Constitucion.gratuitaEnPublica n := by
  cases n <;> rfl

/-! ## Art. 146: docentes de la educación bilingüe -/

/-- Lo que se comprueba de un docente o administrador de la educación intercultural bilingüe. -/
structure DocenteBilingue where
  hablaElIdioma : Bool
  escribeElIdioma : Bool
  resideEnElTerritorio : Bool
  nombradoPorConcurso : Bool
  deriving Repr, DecidableEq

/-- Art. 146: "Los administradores y docentes tendrán la obligación de hablar y escribir el idioma de la
nacionalidad respectiva y a residir en el territorio correspondiente. Serán nombrados a través de
concursos de méritos y oposición." -/
def docenteBilingueCumple (d : DocenteBilingue) : Bool :=
  d.hablaElIdioma && d.escribeElIdioma && d.resideEnElTerritorio && d.nombradoPorConcurso

/-- Hablar el idioma sin escribirlo no basta. -/
example : docenteBilingueCumple ⟨true, false, true, true⟩ = false := by decide

end LeyesEcuador.Educacion
