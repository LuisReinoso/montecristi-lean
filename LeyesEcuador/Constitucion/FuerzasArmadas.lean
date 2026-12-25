import LeyesEcuador.Basico

/-!
# Fuerzas Armadas y Policía Nacional (Constitución, Arts. 5, 159 a 162 y 188)

Autor: Daniel Sánchez

Quién juzga a los miembros de las Fuerzas Armadas y de la Policía Nacional, y
en qué actividades económicas pueden participar las Fuerzas Armadas. Los
Arts. 160 y 188 dicen quién juzga; el modelo los lee juntos (I-39). También las
bases militares que el Art. 5 prohíbe, quién responde por una orden y los
límites del servicio cívico-militar.
-/

namespace LeyesEcuador.Constitucion

/-- Quién juzga una falta de un miembro de las Fuerzas Armadas o la Policía. -/
inductive Jurisdiccion where
  | ordinaria
  | militarPolicial
  | disciplinaria
  deriving Repr, DecidableEq

/-- Art. 160: "Los miembros de las Fuerzas Armadas y de la Policía Nacional serán
juzgados por los órganos de la Función Judicial; en el caso de delitos cometidos
dentro de su misión específica, serán juzgados por salas especializadas en
materia militar y policial". Las infracciones disciplinarias las juzgan "los
órganos competentes establecidos en la ley". -/
def jurisdiccionPenal (delitoEnMision : Bool) : Jurisdiccion :=
  if delitoEnMision then .militarPolicial else .ordinaria

/-- Un mismo hecho puede ser a la vez infracción disciplinaria y delito: cada
vía sigue ante su órgano y ninguna desplaza a la otra (I-36). -/
def jurisdiccionesPara (infraccionDisciplinaria delito delitoEnMision : Bool) :
    List Jurisdiccion :=
  (if infraccionDisciplinaria then [.disciplinaria] else [])
    ++ (if delito then [jurisdiccionPenal delitoEnMision] else [])

/-- Un delito cometido en la misión específica no va a la justicia ordinaria. -/
theorem delito_en_mision_no_es_ordinario : jurisdiccionPenal true = .militarPolicial := rfl

/-- La falta disciplinaria no le quita el delito a la justicia penal. -/
theorem disciplina_no_desplaza_al_juez (d m : Bool) :
    jurisdiccionPenal m ∈ jurisdiccionesPara d true m := by
  cases d <;> simp [jurisdiccionesPara]

example : jurisdiccionesPara true true true = [.disciplinaria, .militarPolicial] := by decide
example : jurisdiccionesPara false true false = [.ordinaria] := by decide

/-- Art. 162: "Las Fuerzas Armadas sólo podrán participar en actividades
económicas relacionadas con la defensa nacional". -/
def puedeActividadEconomica (esFuerzaArmada relacionadaConDefensa : Bool) : Bool :=
  !esFuerzaArmada || relacionadaConDefensa

/-- Art. 162: "podrán aportar su contingente para apoyar el desarrollo nacional,
de acuerdo con la ley". Este aporte no es una actividad económica. -/
def puedeApoyarDesarrollo (previstoEnLaLey : Bool) : Bool := previstoEnLaLey

/-- Art. 188: "los miembros de las Fuerzas Armadas y de la Policía Nacional serán
juzgados por la justicia ordinaria". Las faltas disciplinarias o administrativas
"serán sometidas a sus propias normas de procedimiento" (I-39). -/
def vaAJusticiaOrdinaria (faltaDisciplinaria : Bool) : Bool := !faltaDisciplinaria

theorem faltas_disciplinarias_fuera_de_la_ordinaria :
    vaAJusticiaOrdinaria true = false := rfl

example : vaAJusticiaOrdinaria false = true := by decide

/-- La actividad económica no relacionada con la defensa queda excluida, sin
excepción por ley: el Art. 162 solo agrega la ley al aporte de contingente. -/
theorem economia_fuera_de_defensa_no_permitida :
    puedeActividadEconomica true false = false := rfl

/-- La restricción es de las Fuerzas Armadas: no alcanza a quien no lo es. -/
theorem otros_no_estan_restringidos (relacionada : Bool) :
    puedeActividadEconomica false relacionada = true := rfl

example : puedeApoyarDesarrollo true = true := by decide

/-! ## Art. 5: bases militares -/

/-- Lo que se quiere establecer o ceder en el territorio. -/
inductive InstalacionOCesion where
  | baseMilitarExtranjera
  /-- Instalación extranjera; `true` si tiene propósitos militares. -/
  | instalacionExtranjera (propositoMilitar : Bool)
  /-- Ceder una base nacional; `true` si la recibe una fuerza extranjera. -/
  | cesionDeBaseNacional (aFuerzaExtranjera : Bool)
  deriving Repr, DecidableEq

/-- Art. 5: "No se permitirá el establecimiento de bases militares extranjeras ni de
instalaciones extranjeras con propósitos militares. Se prohíbe ceder bases militares nacionales
a fuerzas armadas o de seguridad extranjeras." La cooperación que no establece una instalación
ni cede una base queda fuera del modelo (I-261). -/
def prohibidoPorArt5 : InstalacionOCesion → Bool
  | .baseMilitarExtranjera => true
  | .instalacionExtranjera propositoMilitar => propositoMilitar
  | .cesionDeBaseNacional aFuerzaExtranjera => aFuerzaExtranjera

/-- La prohibición mira el propósito: una instalación extranjera sin fines militares (una
embajada, una fábrica) no está en el Art. 5. -/
theorem instalacion_civil_no_prohibida :
    prohibidoPorArt5 (.instalacionExtranjera false) = false := rfl

/-- Las dos vías llevan al mismo resultado: ni base extranjera nueva ni base nacional cedida. -/
theorem ni_base_nueva_ni_cedida :
    prohibidoPorArt5 .baseMilitarExtranjera = true
      ∧ prohibidoPorArt5 (.cesionDeBaseNacional true) = true := ⟨rfl, rfl⟩

/-! ## Art. 159: responsabilidad por las órdenes -/

/-- Art. 159: "Las autoridades de las Fuerzas Armadas y de la Policía Nacional serán
responsables por las órdenes que impartan. La obediencia a las órdenes superiores no eximirá de
responsabilidad a quienes las ejecuten." -/
def respondePorLaOrden (laImpartio laEjecuto _obedeciaASuperior : Bool) : Bool :=
  laImpartio || laEjecuto

/-- Haber obedecido no cambia la respuesta. -/
theorem obedecer_no_cambia_la_responsabilidad (i e o o' : Bool) :
    respondePorLaOrden i e o = respondePorLaOrden i e o' := rfl

theorem quien_ejecuta_responde (i o : Bool) : respondePorLaOrden i true o = true := by
  simp [respondePorLaOrden]

/-! ## Art. 161: servicio cívico-militar -/

/-- Art. 161: "El servicio cívico-militar es voluntario." Art. 161: "Se prohíbe toda forma de
reclutamiento forzoso." -/
def incorporacionValida (consiente : Bool) : Bool := consiente

/-- Art. 161: "Quienes participen en este servicio no serán destinados a áreas de alto riesgo
militar." La voluntad de la persona no levanta el límite: el texto no trae excepción. -/
def destinoValido (consiente areaDeAltoRiesgo : Bool) : Bool :=
  incorporacionValida consiente && !areaDeAltoRiesgo

theorem reclutamiento_forzoso_invalido (r : Bool) : destinoValido false r = false := rfl

theorem voluntario_tampoco_va_a_alto_riesgo (c : Bool) : destinoValido c true = false := by
  cases c <;> rfl

example : destinoValido true false = true := by decide

end LeyesEcuador.Constitucion
