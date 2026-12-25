import LeyesEcuador.FuncionLegislativa.LoflAtribuciones
import LeyesEcuador.Constitucion.FinanzasPublicas

/-!
# Sesiones, orden del día y debates (Ley Orgánica de la Función Legislativa, Arts. 124 a 141)

Autor: Daniel Sánchez

Los recesos y qué plazos suspenden, las sesiones extraordinarias, cómo se cambia el
orden del día y cuánto puede hablar cada asambleísta. Las reglas del Consejo de
Administración Legislativa y de las comisiones que trae el Art. 129 están en
`LoflCal.lean` y `LoflComisiones.lean`.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Arts. 124 a 128: períodos y recesos -/

/-- Art. 125: hay sesiones ordinarias "dos veces al año, con recesos de quince días cada uno". -/
def diasDeRecesoLofl : Nat := 2 * 15

/-- Son los recesos del Art. 123 de la Constitución. -/
theorem recesos_como_art123 : diasDeRecesoLofl = diasDeRecesoAnual := rfl

/-- Art. 124: el receso "Puede interrumpirse por convocatoria de la Presidenta o del Presidente a
período extraordinario de sesiones o por solicitud del mismo número de asambleístas que se requiere
para la mayoría absoluta." -/
def interrumpeElReceso (convocaLaPresidencia : Bool) (firmantes miembros : Nat) : Bool :=
  convocaLaPresidencia || absolutaLofl firmantes miembros

/-- La petición que vale con esta ley vale también con el Art. 123 de la Constitución. -/
theorem peticion_como_art123 (f n : Nat) (h : interrumpeElReceso false f n = true) :
    peticionConvoca f n false = true := by
  have h' : absolutaLofl f n = true := by simpa [interrumpeElReceso] using h
  rw [absolutaLofl_es_la_de_la_constitucion] at h'
  simp [peticionConvoca, h']

/-- Art. 126: la Presidencia de la Asamblea convoca a sesiones extraordinarias "por sí o a petición
de la mayoría de sus miembros, o de la Presidenta o Presidente de la República", con "veinticuatro
horas de anticipación, por lo menos". Art. 127: si ya corre un período extraordinario y se produce
una agresión externa, guerra, conmoción o catástrofe interna "calificada por las dos terceras partes
de los miembros de la Asamblea Nacional", se convoca a otro sin ese plazo. -/
def convocatoriaExtraordinariaValida (porSi yaHayPeriodoExtraordinario : Bool)
    (firmantes votosDeCalificacion miembros : Nat) (pideLaPresidenciaDeLaRepublica : Bool)
    (horas : Nat) : Bool :=
  (porSi || peticionConvoca firmantes miembros pideLaPresidenciaDeLaRepublica)
    && (decide (24 ≤ horas)
      || (yaHayPeriodoExtraordinario && alMenos 2 3 votosDeCalificacion miembros))

/-- Sin las veinticuatro horas hacen falta un período extraordinario en curso y 101 votos que
califiquen la emergencia. -/
example : convocatoriaExtraordinariaValida true false 0 0 151 false 24 = true ∧
    convocatoriaExtraordinariaValida true true 0 100 151 false 1 = false ∧
    convocatoriaExtraordinariaValida true true 0 101 151 false 1 = true ∧
    convocatoriaExtraordinariaValida true false 0 101 151 false 1 = false := by decide

/-- Art. 125: en un período extraordinario se tratan "exclusivamente, los asuntos específicos
señalados en la convocatoria". -/
def temaPermitido (extraordinario enLaConvocatoria : Bool) : Bool := !extraordinario || enLaConvocatoria

/-- El tipo de trámite de un proyecto. -/
inductive TramiteDeLey where
  | ordinario
  | urgenteEconomico
  deriving Repr, DecidableEq

/-- Art. 126: en receso "los plazos o términos de los trámites ordinarios para la aprobación de
leyes se suspenderán", y los "de proyectos de urgencia en materia económica, no se suspenderán".
Días del plazo que ya corrieron. -/
def diasCorridos (t : TramiteDeLey) (transcurridos enReceso : Nat) : Nat :=
  match t with
  | .ordinario => transcurridos - enReceso
  | .urgenteEconomico => transcurridos

/-- Un receso completo se come la mitad del plazo de un proyecto urgente. Si el receso cae dentro de
los treinta días y nadie convoca a sesiones extraordinarias, el día 31 hay decreto ley con quince
días de sesiones. -/
theorem receso_favorece_al_decreto_ley :
    seVuelveDecretoLey (diasCorridos .urgenteEconomico 31 15) false = true ∧
      seVuelveDecretoLey (diasCorridos .ordinario 31 15) false = false ∧ 30 - 15 = 15 := by decide

/-! ## Art. 129: orden del día -/

/-- Art. 129: el orden del día se notifica "por lo menos con cuarenta y ocho horas de anticipación".
-/
def notificacionDelOrdenATiempo (horas : Nat) : Bool := decide (48 ≤ horas)

/-- Una propuesta para cambiar el orden del día. -/
structure CambioDeOrden where
  porEscrito : Bool
  horasAntes : Nat
  firmas : Nat
  /-- Lugar que ocupa entre los pedidos de esa sesión, contado desde 1. -/
  turno : Nat
  ordenYaAprobado : Bool
  votos : Nat
  miembros : Nat
  deriving Repr

/-- Art. 129: el cambio va "previa petición escrita", "con al menos veinticuatro horas de
anticipación", "con la firma de al menos el 10 % de las y los asambleístas", y se aprueba "por
decisión de la mayoría absoluta del Pleno de la Asamblea Nacional". "En cada sesión podrán tratarse
hasta tres pedidos de cambios del orden del día", y "Una vez aprobado el orden del día, este no
podrá ser modificado." -/
def cambiaElOrden (c : CambioDeOrden) : Bool :=
  c.porEscrito && decide (24 ≤ c.horasAntes) && alMenos 1 10 c.firmas c.miembros
    && decide (c.turno ≤ 3) && !c.ordenYaAprobado && absolutaLofl c.votos c.miembros

example : cambiaElOrden ⟨true, 24, 16, 3, false, 77, 151⟩ = true ∧
    cambiaElOrden ⟨true, 24, 15, 3, false, 77, 151⟩ = false ∧
    cambiaElOrden ⟨true, 24, 16, 4, false, 77, 151⟩ = false ∧
    cambiaElOrden ⟨true, 24, 16, 3, false, 76, 151⟩ = false := by decide

/-- Hablar de un tema nuevo cuesta más que decidirlo: agregar una resolución al orden del día pide
77 votos y aprobarla, con 77 presentes, 40. -/
theorem agendar_cuesta_mas_que_resolver :
    cambiaElOrden ⟨true, 24, 16, 1, false, 40, 151⟩ = false ∧
      apruebaDecision .acuerdoOResolucion 1 40 77 151 false = true := by decide

/-- Entre la notificación y el cierre de los cambios, que es veinticuatro horas antes de la sesión,
queda al menos un día. -/
theorem un_dia_para_pedir_cambios (n : Nat) (hn : notificacionDelOrdenATiempo n = true) : 24 ≤ n - 24 := by
  simp only [notificacionDelOrdenATiempo, decide_eq_true_eq] at hn
  omega

/-- Cada asambleísta apoya "una propuesta de modificación por sesión" (Art. 129). Con 151
integrantes hay firmas para nueve propuestas y solo se tratan tres. -/
theorem firmas_para_nueve : 16 * 9 ≤ 151 ∧ 151 < 16 * 10 := by decide

/-- Art. 129: "En ningún caso el plazo para el tratamiento de los puntos pendientes podrá exceder el
plazo de treinta días." -/
def pendienteATiempo (dias : Nat) : Bool := decide (dias ≤ 30)

/-! ## Arts. 130 a 134, 138 y 138.1: el uso de la palabra -/

/-- Qué se debate o por qué se pide la palabra. -/
inductive Intervencion where
  /-- Art. 130: "diez minutos en la primera ocasión, y cinco minutos en la segunda". -/
  | debatePrimera
  | debateSegunda
  /-- Art. 130: en resoluciones, "por una sola vez durante cinco minutos". -/
  | resolucion
  /-- Art. 130: quien preside la comisión expone el proyecto "por un lapso de quince minutos". -/
  | ponencia
  /-- Art. 132: la persona aludida habla "por un tiempo máximo de cinco minutos". -/
  | alusion
  /-- Art. 138: "un tiempo máximo de hasta tres minutos". -/
  | puntoDeOrden
  /-- Art. 138.1: "podrá pedir punto de información e intervenir hasta tres minutos". -/
  | puntoDeInformacion
  /-- Art. 129: "El ponente podrá fundamentar su solicitud por un lapso de hasta tres minutos." -/
  | cambioDelOrden
  deriving Repr, DecidableEq

/-- Los minutos de cada intervención. Art. 130: quien habla en otra lengua materna puede traducir
"en un tiempo máximo de diez minutos adicionales", y en resoluciones "en un tiempo máximo adicional
de dos minutos". Los diez minutos se suman a cada intervención en el debate (I-2627). -/
def minutosDe (i : Intervencion) (traduceDeSuLengua : Bool) : Nat :=
  match i with
  | .debatePrimera => 10 + if traduceDeSuLengua then 10 else 0
  | .debateSegunda => 5 + if traduceDeSuLengua then 10 else 0
  | .resolucion => 5 + if traduceDeSuLengua then 2 else 0
  | .ponencia => 15
  | .alusion => 5
  | .puntoDeOrden => 3
  | .puntoDeInformacion => 3
  | .cambioDelOrden => 3

/-- Un proyecto de ley puede llevar 37 horas y 45 minutos de debate si los 151 hablan las dos veces,
sin contar la ponencia. Art. 133: la Presidencia puede cerrarlo antes, "cualquiera fuere el número
de asambleístas que hubieren solicitado la palabra". -/
theorem debate_de_una_ley :
    151 * (minutosDe .debatePrimera false + minutosDe .debateSegunda false) = 37 * 60 + 45 := by decide

/-- Art. 134: al reanudar, quien ya habló dos veces "no podrá intervenir nuevamente, salvo que
hubiere quedado en uso de la palabra al suspenderse la discusión". Vale el máximo de dos
intervenciones del Art. 130. -/
def puedeIntervenir (vecesQueHablo : Nat) (quedoEnUsoDeLaPalabra : Bool) : Bool :=
  decide (vecesQueHablo < 2) || quedoEnUsoDeLaPalabra

example : puedeIntervenir 2 false = false ∧ puedeIntervenir 2 true = true := by decide

/-! ## Arts. 135, 136, 139 y 140: mociones y apelación -/

/-- Art. 135: las mociones se aprueban "con el voto favorable de la mayoría absoluta de integrantes
del Pleno de la Asamblea Nacional, excepto en los casos en los que se requiera otro tipo de mayoría
conforme con esta Ley". `reglaPropia` es la mayoría que fija otro artículo para esa decisión, si la
hay. -/
def apruebaMocion (reglaPropia : Option Mayoria) (votos presentes miembros : Nat) : Bool :=
  alcanzaMayoria (reglaPropia.getD .absoluta) votos presentes miembros

/-- Una moción sin regla propia pide 77 votos. La que propone una resolución tiene regla propia, la
mayoría simple del Art. 8 (I-2626), y puede pasar con 40. -/
theorem mocion_comun_y_resolucion :
    apruebaMocion none 40 77 151 = false ∧ apruebaMocion (some .simple) 40 77 151 = true ∧
      apruebaMocion (some .calificada) 100 151 151 = false := by decide

/-- Art. 136: las mociones que caben mientras se discute otra, en su orden de prioridad. -/
inductive MocionIncidental where
  | cuestionPrevia
  | pasoAComision
  | suspension
  /-- Art. 136: "Para modificarla o ampliarla, previa aceptación del proponente." -/
  | modificacion (aceptaElProponente : Bool)
  /-- Cualquier otra. -/
  | otraMocion
  deriving Repr, DecidableEq

/-- Art. 136: "Mientras se discute una moción no podrá proponerse otra", salvo las cuatro del
artículo. La modificación no aceptada espera a que se niegue la principal. -/
def cabeDuranteOtra (m : MocionIncidental) (principalNegada : Bool) : Bool :=
  match m with
  | .otraMocion => false
  | .modificacion acepta => acepta || principalNegada
  | _ => true

example : cabeDuranteOtra (.modificacion false) false = false ∧
    cabeDuranteOtra (.modificacion false) true = true ∧ cabeDuranteOtra .otraMocion true = false := by decide

/-- Art. 139: quien dirige la sesión "no podrá presentar mociones ni participar en el debate; si
deseare hacerlo, deberá encargar la Presidencia". -/
def puedeMocionar (dirigeLaSesion encargoLaPresidencia : Bool) : Bool :=
  !dirigeLaSesion || encargoLaPresidencia

/-- Art. 140: "No podrá haber más de una apelación a la Presidencia en una sesión", no se apela a
quien dirige durante el trámite, y quien perdió una apelación "no podrá apelar a la Presidencia en
las tres sesiones siguientes". `sesionesDesdeQuePerdio` es 1 en la sesión que sigue. -/
def puedeApelar (yaHuboApelacion duranteElTramite : Bool) (sesionesDesdeQuePerdio : Option Nat) : Bool :=
  !yaHuboApelacion && !duranteElTramite &&
    match sesionesDesdeQuePerdio with
    | none => true
    | some s => decide (3 < s)

example : puedeApelar false false (some 3) = false ∧ puedeApelar false false (some 4) = true := by decide

/-- Art. 141: "En caso de existir divergencias entre las actas y las grabaciones de voz o de imagen
y voz, prevalecerán estas últimas." -/
def registroQuePrevalece {α : Type} (_acta grabacion : α) : α := grabacion

end LeyesEcuador.FuncionLegislativa
