import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.AdultosMayores

/-!
# Atención prioritaria y personas con discapacidad (Constitución, Arts. 35, 47 y 330)

Autor: Daniel Sánchez

Quién recibe atención prioritaria, cuándo hay doble vulnerabilidad, los derechos de las
personas con discapacidad que se pueden comprobar, y la prohibición de bajarles la
remuneración por su condición.
-/

namespace LeyesEcuador.Constitucion

/-! ## Art. 35: grupos de atención prioritaria -/

/-- Los grupos que nombra el Art. 35. -/
inductive GrupoPrioritario where
  | adultoMayor
  | ninezYAdolescencia
  | embarazada
  | discapacidad
  | privadoDeLibertad
  | enfermedadCatastrofica
  | situacionDeRiesgo
  | victimaDeViolencia
  | victimaDeDesastre
  deriving Repr, DecidableEq

/-- Art. 35: estos grupos "recibirán atención prioritaria y especializada en los ámbitos
público y privado". Basta pertenecer a un grupo, en cualquiera de los dos ámbitos. -/
def recibeAtencionPrioritaria (grupos : List GrupoPrioritario) (_ambitoPrivado : Bool) : Bool :=
  !grupos.isEmpty

/-- Art. 35: "El Estado prestará especial protección a las personas en condición de doble
vulnerabilidad." Se cuenta como doble vulnerabilidad pertenecer a dos grupos distintos o más
(I-53). -/
def dobleVulnerabilidad (grupos : List GrupoPrioritario) : Bool := 2 ≤ grupos.eraseDups.length

/-- Una persona adulta mayor con discapacidad está en doble vulnerabilidad. -/
example : dobleVulnerabilidad [.adultoMayor, .discapacidad] = true := by decide

/-- Repetir el mismo grupo no cuenta dos veces. -/
example : dobleVulnerabilidad [.embarazada, .embarazada] = false := by decide

/-- Quien está en doble vulnerabilidad también recibe atención prioritaria. -/
theorem doble_implica_prioritaria (gs : List GrupoPrioritario) (p : Bool)
    (h : dobleVulnerabilidad gs = true) : recibeAtencionPrioritaria gs p = true := by
  cases gs with
  | nil => simp [dobleVulnerabilidad, List.eraseDups] at h
  | cons g gs => rfl

/-- El Art. 36 fija quién entra en el primer grupo. -/
def gruposPorEdad (edad : Nat) : List GrupoPrioritario :=
  if esAdultoMayor edad then [.adultoMayor] else []

example : recibeAtencionPrioritaria (gruposPorEdad 70) false = true := by decide

/-! ## Art. 47: derechos de las personas con discapacidad -/

/-- Art. 47, numeral 1: la atención de salud "incluirá la provisión de medicamentos de forma
gratuita, en particular para aquellas personas que requieran tratamiento de por vida". -/
def costoDeMedicamentos (conDiscapacidad : Bool) (precio : Nat) : Nat :=
  if conDiscapacidad then 0 else precio

theorem medicamentos_gratuitos (precio : Nat) : costoDeMedicamentos true precio = 0 := rfl

/-- Art. 47, numeral 3: "Rebajas en los servicios públicos y en servicios privados de
transporte y espectáculos." -/
def tieneRebajaPorDiscapacidad (s : Servicio) : Bool := tieneRebaja s

/-- Las rebajas de las personas con discapacidad (Art. 47.3) cubren los servicios públicos y los
privados de transporte y espectáculos, y no otros servicios privados. Son las mismas que las de las
personas adultas mayores (Art. 37.4): el texto es idéntico. -/
theorem rebajas_por_discapacidad :
    tieneRebajaPorDiscapacidad .publico = true ∧ tieneRebajaPorDiscapacidad .transportePrivado = true ∧
      tieneRebajaPorDiscapacidad .espectaculoPrivado = true ∧
      tieneRebajaPorDiscapacidad .otroPrivado = false := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 47, numeral 6: "Las personas con discapacidad que no puedan ser atendidas por sus
familiares durante el día, o que no tengan donde residir de forma permanente, dispondrán de
centros de acogida para su albergue." -/
def derechoACentroDeAcogida (atendidaPorSuFamilia tieneDondeResidir : Bool) : Bool :=
  !atendidaPorSuFamilia || !tieneDondeResidir

theorem con_familia_y_vivienda_sin_acogida : derechoACentroDeAcogida true true = false := rfl

/-- Tipo de plantel del Art. 47. -/
inductive Plantel where
  | regular
  | especial
  deriving Repr, DecidableEq

/-- Qué plantel garantiza de forma expresa el Art. 47. Numeral 7: "Se garantizará su educación
dentro de la educación regular." El numeral 8 garantiza la educación especializada para la
discapacidad intelectual. Nadie queda excluido del plantel regular (I-54). Un `false` no prohíbe
el plantel de atención especial, que el numeral 7 también menciona. -/
def garantiaExpresaDePlantel (discapacidadIntelectual : Bool) : Plantel → Bool
  | .regular => true
  | .especial => discapacidadIntelectual

theorem plantel_regular_siempre (d : Bool) : garantiaExpresaDePlantel d .regular = true := rfl

/-! ## Art. 330: remuneración de la persona con discapacidad -/

/-- Art. 330: "Se prohíbe disminuir la remuneración del trabajador con discapacidad por
cualquier circunstancia relativa a su condición." Si el empleador propone `propuesta` y la
razón es la discapacidad, rige la remuneración `actual` cuando la propuesta es menor. -/
def remuneracionResultante (actual propuesta : Nat) (motivoEsLaDiscapacidad : Bool) : Nat :=
  if motivoEsLaDiscapacidad && propuesta < actual then actual else propuesta

/-- Por la discapacidad, la remuneración nunca baja. -/
theorem no_baja_por_discapacidad (actual propuesta : Nat) :
    actual ≤ remuneracionResultante actual propuesta true := by
  unfold remuneracionResultante
  split <;> simp_all <;> omega

/-- Los aumentos sí se aplican. -/
theorem aumento_se_aplica (actual propuesta : Nat) (h : actual ≤ propuesta) (m : Bool) :
    remuneracionResultante actual propuesta m = propuesta := by
  unfold remuneracionResultante
  split <;> simp_all <;> omega

end LeyesEcuador.Constitucion
