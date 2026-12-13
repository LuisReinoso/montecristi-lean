import LeyesEcuador.CodigoTrabajo.IndemnizacionRiesgos

/-!
# Privilegio y prelación de los créditos tributarios (Código Tributario, Arts. 57 y 58)

Autor: Daniel Sánchez

El crédito tributario y sus intereses se pagan antes que cualquier otro, salvo
cuatro excepciones: pensiones alimenticias, créditos del Seguro General
Obligatorio, lo que se debe al trabajador y la prenda o hipoteca inscrita antes
de notificarse la determinación (Art. 57). Entre administraciones, cobra
primero el fisco, después los consejos provinciales, las municipalidades y los
organismos autónomos (Art. 58).

El Art. 57 no ordena las cuatro excepciones entre sí; el modelo solo dice cuáles
van antes que el crédito tributario (I-408).
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Art. 57: excepciones al privilegio -/

/-- Créditos que concurren sobre los bienes del deudor. -/
inductive Credito where
  /-- Crédito tributario con sus intereses. -/
  | tributario
  /-- Pensiones alimenticias. -/
  | pensionAlimenticia
  /-- Créditos del Seguro General Obligatorio. -/
  | seguroGeneralObligatorio
  /-- Lo que se debe al trabajador. -/
  | laboral
  /-- Prenda o hipoteca; dice si se inscribió antes de notificarse la
  determinación del crédito tributario. -/
  | prendaOHipoteca (inscritaAntesDeLaNotificacion : Bool)
  /-- Cualquier otro crédito. -/
  | otro
  deriving Repr, DecidableEq

/-- Art. 57: "Los créditos tributarios y sus intereses, gozan de privilegio
general sobre todos los bienes del deudor y tendrán prelación sobre
cualesquiera otros, a excepción de los siguientes":

Art. 57, numeral 1: "Las pensiones alimenticias debidas por la ley".

Art. 57, numeral 2: "En los casos de prelación de créditos, los del Seguro
General Obligatorio por aportes, primas, fondos de reserva, convenios de purga
de mora patronal".

Art. 57, numeral 3: "Lo que se deba al trabajador por salarios o sueldos,
participación en las utilidades; bonificaciones, fondo de reserva,
indemnizaciones y pensiones jubilares".

Art. 57, numeral 4: "Los créditos caucionados con prenda o hipoteca, siempre
que se hubieren inscrito legalmente antes de la notificación con la
determinación del crédito tributario."

El crédito `c` se paga antes que el tributario. -/
def antesQueElTributario : Credito → Bool
  | .pensionAlimenticia | .seguroGeneralObligatorio | .laboral => true
  | .prendaOHipoteca inscritaAntes => inscritaAntes
  | .tributario | .otro => false

/-- El crédito tributario va antes que `c`. -/
def tributarioAntesQue (c : Credito) : Bool :=
  c != .tributario && !antesQueElTributario c

/-- Una hipoteca inscrita después de la notificación cede ante el tributo. -/
example : tributarioAntesQue (.prendaOHipoteca false) = true := by decide

/-- Una hipoteca inscrita antes, no. -/
example : tributarioAntesQue (.prendaOHipoteca true) = false := by decide

/-- Lo que se debe al trabajador nunca cede ante el tributo. -/
theorem laboral_antes_que_tributo : tributarioAntesQue .laboral = false := rfl

/-- Fuera de las cuatro excepciones, el crédito tributario va antes que todos. -/
theorem tributo_antes_que_otros : tributarioAntesQue .otro = true := rfl

/-- La indemnización por riesgos del trabajo es un crédito laboral del numeral
3 y va antes que la hipoteca según el Art. 401 del Código del Trabajo. Con la
hipoteca inscrita antes de la determinación, los dos créditos van antes que el
tributo. -/
theorem riesgos_hipoteca_y_tributo :
    CodigoTrabajo.tienePreferencia .indemnizacionDeRiesgos .hipotecario = true ∧
      antesQueElTributario .laboral = true ∧
      antesQueElTributario (.prendaOHipoteca true) = true :=
  ⟨rfl, rfl, rfl⟩

/-! ## Art. 58: entre administraciones -/

/-- Sujetos activos que pueden concurrir (Art. 58). -/
inductive SujetoActivo where
  | fisco
  | consejoProvincial
  | municipalidad
  | organismoAutonomo
  deriving Repr, DecidableEq

/-- Art. 58: "Cuando distintos sujetos activos sean acreedores de un mismo
sujeto pasivo por diferentes tributos, el orden de prelación entre ellos será:
fisco, consejos provinciales, municipalidades y organismos autónomos."

Lugar en la prelación: 0 cobra primero. -/
def lugarDePrelacion : SujetoActivo → Nat
  | .fisco => 0
  | .consejoProvincial => 1
  | .municipalidad => 2
  | .organismoAutonomo => 3

/-- `a` cobra antes que `b`. -/
def cobraAntes (a b : SujetoActivo) : Bool := decide (lugarDePrelacion a < lugarDePrelacion b)

/-- El fisco cobra antes que cualquier otra administración. -/
theorem fisco_primero (b : SujetoActivo) (h : b ≠ .fisco) : cobraAntes .fisco b = true := by
  cases b <;> simp_all [cobraAntes, lugarDePrelacion]

/-- Dos administraciones distintas nunca empatan: una cobra antes que la
otra. -/
theorem sin_empates (a b : SujetoActivo) (h : a ≠ b) :
    cobraAntes a b = true ∨ cobraAntes b a = true := by
  cases a <;> cases b <;> simp_all [cobraAntes, lugarDePrelacion]

/-- La prelación es transitiva. -/
theorem prelacion_transitiva {a b c : SujetoActivo} (h1 : cobraAntes a b = true)
    (h2 : cobraAntes b c = true) : cobraAntes a c = true := by
  simp only [cobraAntes, decide_eq_true_eq] at *
  omega

end LeyesEcuador.CodigoTributario
