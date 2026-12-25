import LeyesEcuador.Basico

/-!
# Evaluación, acreditación y exámenes (Ley Orgánica de Educación Superior, Arts. 94 a 97 y 101 a 104)

Autor: Daniel Sánchez

Desde cuándo se puede evaluar con un estándar nuevo, qué pasa cuando una
institución, carrera o programa no se acredita, cuándo los malos resultados en
el examen de fin de carrera llevan a una intervención parcial y para quién es
obligatorio el examen de habilitación profesional.

El examen del Art. 103 se mira por convocatoria: hacen falta dos seguidas en
las que repruebe más del 40 % de quienes se presentan (I-2420).

Fuente: Ley Orgánica de Educación Superior, texto consolidado de Lexis con
última reforma del 14-VIII-2026. El tercer inciso del Art. 94 lo sustituyó la
ley del R.O.-2S. 261, 9-IV-2026. La sentencia 59-17-IN/22 desestimó la demanda
contra el Art. 104 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.EducacionSuperior

/-! ## Arts. 94 y 95: acreditación y estándares -/

/-- Art. 94: el CACES "reconocerá como equivalentes a la acreditación nacional de
los programas, carreras e institucional las acreditaciones internacionales
otorgadas por agencias acreditadoras extranjeras que hayan sido previamente
reconocidas por el citado Consejo". -/
def cuentaComoAcreditada (acreditacionNacional acreditacionInternacional
    agenciaReconocidaAntes : Bool) : Bool :=
  acreditacionNacional || (acreditacionInternacional && agenciaReconocidaAntes)

/-- Art. 95: los instrumentos "se establecerán con una vigencia de al menos tres
años, período durante el cual no podrán ser modificados". -/
def modificacionDelEstandarPermitida (aniosDeVigencia : Nat) : Bool :=
  decide (3 ≤ aniosDeVigencia)

/-- Art. 95: la acreditación considera "únicamente criterios, estándares y las
ponderaciones que hayan sido puestos en vigencia al menos tres años antes de la
evaluación externa". Los momentos se dan en días desde un origen común y un año
tiene 365 días (I-02). -/
def estandarAplicable (vigenteDesde evaluacion : Nat) : Bool :=
  decide (vigenteDesde + 3 * 365 ≤ evaluacion)

/-- Si dos estándares se suceden respetando los tres años, cuando el segundo
puede usarse el primero ya tuvo al menos seis años desde que entró en
vigencia. -/
theorem relevo_de_estandares (primero segundo evaluacion : Nat)
    (h1 : primero + 3 * 365 ≤ segundo) (h2 : estandarAplicable segundo evaluacion = true) :
    primero + 6 * 365 ≤ evaluacion := by
  simp only [estandarAplicable, decide_eq_true_eq] at h2
  omega

example : estandarAplicable 0 1095 = true ∧ estandarAplicable 0 1094 = false := by decide

/-! ## Art. 96.1: plan de mejoramiento y cierre -/

/-- Lo que sigue a una evaluación externa. -/
inductive ResultadoDeLaEvaluacion where
  | acreditada
  | planDeMejoramiento
  | cierre
  deriving DecidableEq, Repr

/-- Art. 96.1: si no se acredita, el CACES "dispondrá a la institución la
formulación e implementación de un plan de mejoramiento de hasta tres años",
"luego de lo cual se procederá a realizar una nueva evaluación externa. De
persistir el incumplimiento de los criterios y estándares se dispondrá el
cierre de la institución, carrera o programa según corresponda." -/
def resultadoDeLaEvaluacion (cumple yaTuvoPlanDeMejoramiento : Bool) : ResultadoDeLaEvaluacion :=
  if cumple then .acreditada
  else if yaTuvoPlanDeMejoramiento then .cierre
  else .planDeMejoramiento

/-- Art. 96.1: "un plan de mejoramiento de hasta tres años". En meses. -/
def duracionDelPlanValida (meses : Nat) : Bool := decide (0 < meses ∧ meses ≤ 36)

/-- Art. 96.1: "Para la acreditación de carreras se deberá cumplir con los requisitos
establecidos en la evaluación del entorno y de los resultados del aprendizaje."
Las dos partes hacen falta. -/
def carreraCumple (entorno resultadosDelAprendizaje : Bool) : Bool :=
  entorno && resultadosDelAprendizaje

/-- La primera evaluación desfavorable nunca lleva al cierre. -/
theorem primera_vez_no_cierra (cumple : Bool) :
    resultadoDeLaEvaluacion cumple false ≠ .cierre := by
  cases cumple <;> decide

/-- Solo se cierra a quien ya tuvo un plan de mejoramiento y sigue sin
cumplir. -/
theorem cierre_exige_plan_previo (c p : Bool) (h : resultadoDeLaEvaluacion c p = .cierre) :
    c = false ∧ p = true := by
  cases c <;> cases p <;> simp_all [resultadoDeLaEvaluacion]

/-! ## Art. 97: cualificación -/

/-- Art. 97: la cualificación es el resultado de "la evaluación efectuada por el
Consejo de Aseguramiento de la Calidad de la Educación Superior sin fines de
acreditación". Una evaluación sirve para una cosa o para la otra. -/
inductive FinDeLaEvaluacion where
  | acreditacion
  | cualificacion
  deriving DecidableEq, Repr

/-- La evaluación hecha para cualificar no da la acreditación ni lleva al
cierre del Art. 96.1, que supone que "no sea acreditada por no cumplir los
requisitos establecidos". -/
def consecuenciaDeLaEvaluacion (fin : FinDeLaEvaluacion) (cumple yaTuvoPlan : Bool) :
    Option ResultadoDeLaEvaluacion :=
  match fin with
  | .acreditacion => some (resultadoDeLaEvaluacion cumple yaTuvoPlan)
  | .cualificacion => none

/-! ## Arts. 101 y 102: pares evaluadores -/

/-- Art. 101: en cada proceso los evaluadores "suscribirán el acta de cumplimiento
del Código de Ética" y declaran bajo juramento "no tener conflicto de intereses
con la institución, carrera o programa que va a ser evaluada". Se aplica a cada
miembro del equipo: basta uno sin acta o con conflicto para que el equipo no
pueda evaluar. Cada par es (firmó el acta, tiene conflicto de intereses). -/
def equipoEvaluadorHabilitado (equipo : List (Bool × Bool)) : Bool :=
  equipo.all fun m => m.1 && !m.2

example : equipoEvaluadorHabilitado [(true, false), (true, false)] = true ∧
    equipoEvaluadorHabilitado [(true, false), (true, true)] = false := by decide

/-- Art. 102: los pares "deberán acreditar formación académica o profesional,
pudiendo ser nacionales o extranjeros, con grados de Especialista, Maestría o
Doctorado y experiencia en procesos de evaluación de educación superior". La
nacionalidad no cuenta. -/
def puedeSerParEvaluador (gradoDePosgrado experienciaEnEvaluacion : Bool) : Bool :=
  gradoDePosgrado && experienciaEnEvaluacion

/-! ## Art. 103: examen de fin de carrera -/

/-- Una convocatoria del examen: cuántos se presentaron y cuántos reprobaron. -/
structure Convocatoria where
  presentados : Nat
  reprobados : Nat
  deriving DecidableEq, Repr

/-- Art. 103: "un porcentaje mayor al 40% de estudiantes de un programa o
carrera no logre aprobar el examen". El 40 % exacto no basta. -/
def Convocatoria.desfavorable (c : Convocatoria) : Bool :=
  decide (c.presentados * 40 < c.reprobados * 100)

/-- Art. 103: si ocurre "durante dos ocasiones consecutivas, la institución de
educación superior será objeto de intervención parcial en la unidad académica
responsable" (I-2420). Las convocatorias van en orden. -/
def intervencionParcialPorExamen : List Convocatoria → Bool
  | a :: b :: resto => (a.desfavorable && b.desfavorable) || intervencionParcialPorExamen (b :: resto)
  | _ => false

/-- Dos malos resultados separados por uno bueno no llevan a la intervención. -/
example : intervencionParcialPorExamen [⟨100, 41⟩, ⟨100, 41⟩] = true ∧
    intervencionParcialPorExamen [⟨100, 41⟩, ⟨100, 40⟩, ⟨100, 41⟩] = false ∧
    intervencionParcialPorExamen [⟨100, 90⟩] = false := by decide

/-- Si la intervención procede, hubo al menos dos convocatorias. -/
theorem intervencion_exige_dos (l : List Convocatoria)
    (h : intervencionParcialPorExamen l = true) : 2 ≤ l.length := by
  match l with
  | [] => simp [intervencionParcialPorExamen] at h
  | [_] => simp [intervencionParcialPorExamen] at h
  | _ :: _ :: _ => simp

/-! ## Art. 104: examen de habilitación -/

/-- Art. 104: el examen se aplica "en aquellas carreras que pudieran comprometer
el interés público, poniendo en riesgo esencialmente la vida, la salud y la
seguridad de la ciudadanía". Cuando el ejercicio está regulado por norma
específica, el certificado "será un requisito previo a la habilitación que emita
el órgano competente". -/
def puedeHabilitarse (carreraDeInteresPublico aproboElExamen cumpleNormaDelOrgano : Bool) : Bool :=
  (!carreraDeInteresPublico || aproboElExamen) && cumpleNormaDelOrgano

/-- Art. 104: en las carreras de salud "el examen será requisito previo para el
ejercicio del año de práctica determinado en la normativa sanitaria
correspondiente". Se aplica a las que se declararon de interés público. -/
def puedeHacerElAnioDePractica (examenObligatorio aproboElExamen : Bool) : Bool :=
  !examenObligatorio || aproboElExamen

/-- Fuera de las carreras de interés público el examen no condiciona nada. -/
theorem sin_interes_publico_no_hay_examen (cumple : Bool) :
    puedeHabilitarse false false cumple = cumple ∧ puedeHacerElAnioDePractica false false = true := by
  cases cumple <;> decide

end LeyesEcuador.EducacionSuperior
