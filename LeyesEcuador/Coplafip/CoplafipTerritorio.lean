import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.Competencias

/-!
# Planes territoriales e institucionales (COPLAFIP, Arts. 29, 41, 44, 47 y 54)

Autor: Daniel Sánchez

Qué nivel de gobierno regula el uso del suelo, qué planes deben respetar esa
regulación, cómo se aprueba un plan de desarrollo y ordenamiento territorial y
quién reporta su plan institucional.
-/

namespace LeyesEcuador.Coplafip

open Constitucion

/-! ## Arts. 41 y 44: uso y ocupación del suelo -/

/-- Art. 44, literal b: "Corresponde exclusivamente a los gobiernos municipales y metropolitanos
la regulación, control y sanción respecto del uso y ocupación del suelo en el territorio del
cantón." El distrito metropolitano se cuenta en el nivel municipal. -/
def regulaUsoDelSuelo : NivelGobierno → Bool
  | .municipal => true
  | _ => false

/-- Art. 41: "Los planes de desarrollo y ordenamiento territorial regionales, provinciales y
parroquiales se articularán entre sí, debiendo observar, de manera obligatoria, lo dispuesto en
los planes de desarrollo y ordenamiento territorial cantonal y/o distrital respecto de la
asignación y regulación del uso y ocupación del suelo." -/
def debeObservarElPlanCantonal : NivelGobierno → Bool
  | .regional | .provincial | .parroquial => true
  | .municipal | .central => false

/-- Entre los gobiernos autónomos, o se regula el suelo o se respeta lo regulado: ninguno queda
fuera de las dos reglas ni en las dos. -/
theorem suelo_regula_u_observa (n : NivelGobierno) (h : n ≠ .central) :
    debeObservarElPlanCantonal n = !regulaUsoDelSuelo n := by
  cases n <;> simp_all [debeObservarElPlanCantonal, regulaUsoDelSuelo]

/-- El nivel más amplio no manda en el suelo: la región observa el plan del cantón. -/
example : debeObservarElPlanCantonal .regional = true := by decide

/-! ## Arts. 29 y 47: aprobación del plan -/

inductive SesionDeAprobacion where
  | primera
  | nueva
  deriving Repr, DecidableEq

/-- Art. 47: "se contará con el voto favorable de la mayoría absoluta de los miembros del órgano
legislativo de cada gobierno autónomo descentralizado. De no alcanzar esta votación, en una
nueva sesión se aprobará con el voto de la mayoría simple de los miembros presentes." La
mayoría simple es más de la mitad de los presentes (I-1705). -/
def votacionAprueba (s : SesionDeAprobacion) (votos presentes miembros : Nat) : Bool :=
  match s with
  | .primera => mayoriaAbsoluta votos miembros
  | .nueva => mayoriaAbsoluta votos presentes

/-- Lo que basta en la primera sesión basta en la segunda. -/
theorem segunda_sesion_mas_facil (votos presentes miembros : Nat) (h : presentes ≤ miembros)
    (hv : votacionAprueba .primera votos presentes miembros = true) :
    votacionAprueba .nueva votos presentes miembros = true := by
  simp [votacionAprueba, mayoriaAbsoluta] at *
  omega

/-- Un concejo de once con siete presentes: cuatro votos no aprueban en la primera sesión y sí
en la nueva. -/
example : votacionAprueba .primera 4 7 11 = false ∧ votacionAprueba .nueva 4 7 11 = true := by
  decide

/-- Art. 29, numeral 1: el consejo de planificación debe "emitir resolución favorable sobre las
prioridades estratégicas de desarrollo, como requisito indispensable para su aprobación ante el
órgano legislativo correspondiente". Sin ella ninguna votación aprueba el plan. -/
def planTerritorialAprobado (resolucionFavorable : Bool) (s : SesionDeAprobacion)
    (votos presentes miembros : Nat) : Bool :=
  resolucionFavorable && votacionAprueba s votos presentes miembros

/-- Ni la unanimidad del órgano legislativo suple la resolución del consejo. -/
theorem sin_resolucion_no_hay_plan (s : SesionDeAprobacion) (v p m : Nat) :
    planTerritorialAprobado false s v p m = false := by simp [planTerritorialAprobado]

/-! ## Art. 54: planes institucionales -/

/-- Art. 54: "Las instituciones sujetas al ámbito de este código, excluyendo los Gobiernos
Autónomos Descentralizados, reportarán al Ente rector de la planificación nacional sus
instrumentos de planificación institucionales". -/
def reportaPlanInstitucional (sometida esGobiernoAutonomo : Bool) : Bool :=
  sometida && !esGobiernoAutonomo

theorem gad_no_reporta_plan_institucional (s : Bool) :
    reportaPlanInstitucional s true = false := by simp [reportaPlanInstitucional]

end LeyesEcuador.Coplafip
