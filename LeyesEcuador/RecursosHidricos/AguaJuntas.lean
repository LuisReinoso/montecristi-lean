import LeyesEcuador.Constitucion.Ambiente
import LeyesEcuador.Constitucion.Asamblea

/-!
# Gestión del agua y juntas (Ley Orgánica de Recursos Hídricos, Arts. 6, 7, 19, 43 a 47 y 51 a 53)

Autor: Daniel Sánchez

Quién puede prestar los servicios de agua, cuándo entra un privado, cómo se crea una junta
administradora de agua potable, cuándo la interviene el municipio y cuándo una práctica
consuetudinaria obliga a un tercero.

Fuente: Ley Orgánica de Recursos Hídricos, Usos y Aprovechamiento del Agua, R.O.-2S. 305,
6-VIII-2014, copia de Ediciones Legales (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.RecursosHidricos

open Constitucion (PrestadorDeAgua puedePrestarServicioDeAgua alMenos)

/-! ## Arts. 6 y 7: gestión pública o comunitaria -/

/-- Participación de la iniciativa privada o de la economía popular y solidaria en el servicio. -/
structure ParticipacionExcepcional where
  emergenciaDeclarada : Bool := false
  /-- Se limita a subprocesos de la administración del servicio. -/
  soloSubprocesos : Bool := false
  /-- La autoridad competente no tiene condiciones técnicas o financieras para hacerlo. -/
  autoridadSinCondiciones : Bool := false
  auditoriaPrevia : Bool := false
  meses : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7: "Excepcionalmente podrán participar la iniciativa privada y la economía popular y
solidaria" en dos casos: "Declaratoria de emergencia adoptada por la autoridad competente", o
"Desarrollo de subprocesos de la administración del servicio público cuando la autoridad competente
no tenga las condiciones técnicas o financieras para hacerlo. El plazo máximo será de diez años,
previa auditoría". El plazo y la auditoría se leen como condiciones del segundo caso, donde están
escritos (I-2913). -/
def excepcionValida (p : ParticipacionExcepcional) : Bool :=
  p.emergenciaDeclarada ||
    (p.soloSubprocesos && p.autoridadSinCondiciones && p.auditoriaPrevia && decide (p.meses ≤ 120))

/-- Art. 7: "La prestación del servicio público del agua es exclusivamente pública o comunitaria". Un
privado solo entra por una de las dos excepciones. -/
def puedePrestar (quien : PrestadorDeAgua) (p : ParticipacionExcepcional) : Bool :=
  puedePrestarServicioDeAgua quien || excepcionValida p

/-- Sin excepción, la ley coincide con el Art. 318 de la Constitución. -/
theorem sin_excepcion_rige_el_318 (quien : PrestadorDeAgua) (p : ParticipacionExcepcional)
    (h : excepcionValida p = false) : puedePrestar quien p = puedePrestarServicioDeAgua quien := by
  simp [puedePrestar, h]

/-- El Art. 318 no trae excepciones y el Art. 7 sí: hay un privado que la ley admite y la regla
constitucional no. -/
theorem la_ley_abre_una_puerta :
    ∃ p, puedePrestar .privado p = true ∧ puedePrestarServicioDeAgua .privado = false :=
  ⟨{ emergenciaDeclarada := true }, by decide⟩

/-- Sin emergencia, ningún contrato con un privado pasa de diez años. -/
theorem sin_emergencia_diez_anios (p : ParticipacionExcepcional) (he : p.emergenciaDeclarada = false)
    (h : puedePrestar .privado p = true) : p.meses ≤ 120 := by
  simp only [puedePrestar, puedePrestarServicioDeAgua, excepcionValida, he, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Art. 6: se prohíbe "La gestión indirecta, delegación o externalización de la prestación de los
servicios públicos relacionados con el ciclo integral del agua por parte de la iniciativa privada".
Las dos excepciones del Art. 7 se leen como la medida de esa prohibición (I-2913). -/
def delegacionProhibida (p : ParticipacionExcepcional) : Bool := !excepcionValida p

/-! ## Art. 19: Consejo Intercultural y Plurinacional del Agua -/

/-- Art. 19: el Consejo "Se reunirá de manera obligatoria por lo menos una vez cada semestre".
`reuniones` son las de cada semestre. -/
def consejoCumple (reuniones : List Nat) : Bool := reuniones.all fun n => decide (1 ≤ n)

theorem al_menos_una_por_semestre (reuniones : List Nat) (h : consejoCumple reuniones = true) :
    reuniones.length ≤ reuniones.sum := by
  induction reuniones with
  | nil => simp
  | cons a as ih =>
    simp only [consejoCumple, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have := ih h.2
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Art. 19: los miembros "serán elegidos por un periodo de dos años y podrán ser reelegidos". En los
cuatro semestres de un período el Consejo se reúne al menos cuatro veces; cuatro reuniones en el mismo
semestre no cumplen. -/
example : consejoCumple [1, 1, 1, 1] = true ∧ consejoCumple [4, 0, 0, 0] = false := by decide

/-! ## Arts. 43, 45 y 46: creación de una junta de agua potable -/

/-- El lugar donde se quiere crear la junta. -/
structure Localidad where
  esRural : Bool
  /-- El municipio presta el servicio de agua potable en esa localidad. -/
  municipioPrestaAhi : Bool
  /-- El municipio cubre los servicios que le corresponden en todo el cantón. -/
  municipioCubreTodoElCanton : Bool
  familias : Nat
  /-- Jefas y jefes de familia que firman, uno por familia. -/
  firmas : Nat
  deriving DecidableEq, Repr

/-- Art. 46: la solicitud va "suscrita por al menos el 60% de las jefas o jefes de familia de la
localidad susceptible a hacer uso del servicio". Se cuenta una firma por familia (I-2914). -/
def firmasSuficientes (l : Localidad) : Bool :=
  decide (0 < l.familias) && decide (l.firmas ≤ l.familias) && alMenos 60 100 l.firmas l.familias

/-- Art. 46: "En la localidad rural en donde el gobierno autónomo descentralizado municipal no preste
el servicio de agua potable que por ley le corresponde, podrá constituirse una junta". Art. 43: si el
municipio presta el servicio y lo cubre "en toda su jurisdicción, no podrán constituirse juntas
administradoras de agua potable y saneamiento". -/
def puedeCrearseJunta (l : Localidad) : Bool :=
  l.esRural && !l.municipioPrestaAhi && !l.municipioCubreTodoElCanton && firmasSuficientes l

/-- Firmas que hacen falta, redondeadas hacia arriba. -/
def firmasMinimas (familias : Nat) : Nat := (familias * 60 + 99) / 100

/-- El 60 % se alcanza exactamente con esas firmas. -/
theorem firmas_minimas_exactas (familias firmas : Nat) :
    alMenos 60 100 firmas familias = true ↔ firmasMinimas familias ≤ firmas := by
  simp only [alMenos, firmasMinimas, decide_eq_true_eq]
  omega

/-- Que el municipio cubra solo una parte del cantón no impide crear la junta donde no llega. -/
example : puedeCrearseJunta ⟨true, false, false, 100, 60⟩ = true ∧
    puedeCrearseJunta ⟨true, false, false, 100, 59⟩ = false ∧
    puedeCrearseJunta ⟨true, true, false, 100, 100⟩ = false ∧
    firmasMinimas 7 = 5 := by decide

/-- Una localidad urbana sin servicio tampoco puede crear una junta con el Art. 46, por muchas firmas
que reúna. -/
theorem sin_junta_en_lo_urbano (l : Localidad) (h : l.esRural = false) :
    puedeCrearseJunta l = false := by simp [puedeCrearseJunta, h]

/-- Art. 45: el servicio comunitario lo prestan solo las juntas de agua potable y saneamiento "y juntas
de riego, las mismas que deberán inscribirse en el registro público del agua". -/
def prestacionComunitariaRegular (esJunta inscrita : Bool) : Bool := esJunta && inscrita

/-- Arts. 44 y 47: una junta gestiona infraestructura nueva, pero "Para el efecto deberá contar con la
respectiva viabilidad técnica emitida por la Autoridad Única del Agua". -/
def puedeConstruirObraNueva (tieneViabilidadTecnica : Bool) : Bool := tieneViabilidadTecnica

/-! ## Art. 51: plan de mejora e intervención -/

/-- Situación de una junta frente a la normativa técnica. -/
structure EstadoDeLaJunta where
  incumpleLaNormativa : Bool
  notificada : Bool
  planAprobado : Bool
  /-- Terminaron los plazos del plan y la Agencia evaluó el servicio. -/
  plazosVencidosYEvaluada : Bool
  cumplioElPlan : Bool
  deriving DecidableEq, Repr

/-- Art. 51: la junta "será notificada para que en el plazo establecido se elabore el plan de mejora";
"una vez finalizados los plazos establecidos en el plan de mejora" la Agencia evalúa; y "En caso de
incumplimiento la junta administradora de agua potable será intervenida por el gobierno autónomo
descentralizado municipal", o por el parroquial si lo delega, "hasta que se cumpla el plan de
mejora". Se interviene por incumplir el plan, no por el primer incumplimiento técnico (I-2915). -/
def procedeIntervenir (e : EstadoDeLaJunta) : Bool :=
  e.incumpleLaNormativa && e.notificada && e.planAprobado && e.plazosVencidosYEvaluada &&
    !e.cumplioElPlan

/-- Antes de que venza el plan no hay intervención. -/
theorem sin_vencer_el_plan_no_se_interviene (e : EstadoDeLaJunta)
    (h : e.plazosVencidosYEvaluada = false) : procedeIntervenir e = false := by
  simp [procedeIntervenir, h]

/-- La intervención termina cuando se cumple el plan. -/
theorem cumplir_termina_la_intervencion (e : EstadoDeLaJunta) :
    procedeIntervenir { e with cumplioElPlan := true } = false := by simp [procedeIntervenir]

/-! ## Arts. 52 y 53: prácticas consuetudinarias -/

/-- A quién se quiere aplicar una práctica consuetudinaria. -/
structure AplicacionDePractica where
  esIntegrante : Bool
  laAutoridadReconocePertinencia : Bool
  elTerceroConsiente : Bool
  /-- Limita el acceso, el consumo humano o el uso doméstico que permite la ley. -/
  limitaElUsoDomestico : Bool
  deriving DecidableEq, Repr

/-- Art. 52: las prácticas "constituyen práctica obligatoria para sus integrantes", pero sobre el
consumo humano y el uso doméstico "no podrán limitar el libre uso de la misma establecido en esta
Ley". Art. 53: frente a terceros se aplica "de forma excepcional", si la Autoridad "reconozca la
pertinencia de su aplicación y el tercero involucrado exprese su consentimiento". -/
def practicaAplicable (a : AplicacionDePractica) : Bool :=
  !a.limitaElUsoDomestico &&
    (a.esIntegrante || (a.laAutoridadReconocePertinencia && a.elTerceroConsiente))

/-- El reconocimiento de la Autoridad no reemplaza el consentimiento del tercero. -/
theorem sin_consentimiento_no_obliga (a : AplicacionDePractica) (hi : a.esIntegrante = false)
    (hc : a.elTerceroConsiente = false) : practicaAplicable a = false := by
  simp [practicaAplicable, hi, hc]

/-- Ni siquiera al integrante se le aplica una práctica que limite el agua de uso doméstico. -/
theorem no_limita_el_uso_domestico (a : AplicacionDePractica) (h : a.limitaElUsoDomestico = true) :
    practicaAplicable a = false := by simp [practicaAplicable, h]

end LeyesEcuador.RecursosHidricos
