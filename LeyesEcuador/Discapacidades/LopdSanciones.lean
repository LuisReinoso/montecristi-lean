import LeyesEcuador.Basico

/-!
# Infracciones, sanciones y procedimiento administrativo (Ley Orgánica de las Personas con Discapacidad, Arts. 66, 126 a 130, 134, 136 a 138, 140 y 141)

Autor: Daniel Sánchez

El ingreso con animales de asistencia, las tres clases de infracciones con sus
multas en salarios básicos y sus suspensiones, la concurrencia, la
prescripción, los términos del procedimiento especial administrativo y las
multas a la autoridad que deniega justicia o se retrasa.

Las multas se comprueban como rangos: cuál cifra se impone lo decide la
autoridad. El salario básico llega como dato. Los términos se cuentan en días
hábiles y llegan ya contados (I-1604); las horas, en horas.
-/

namespace LeyesEcuador.Discapacidades

/-! ## Art. 66: animales de asistencia -/

/-- Art. 66: "No se podrá impedir el libre ingreso, permanencia ilimitada,
circulación y ejercicio de este derecho con excepción de los establecimientos
de salud." Se puede impedir el ingreso solo en un establecimiento de salud. -/
def puedeImpedirseElIngresoDelAnimal (esEstablecimientoDeSalud : Bool) : Bool :=
  esEstablecimientoDeSalud

/-! ## Arts. 126 a 128: clases de infracciones -/

/-- La gravedad de una infracción. -/
inductive Gravedad where
  | leve
  | grave
  | muyGrave
  deriving DecidableEq, Repr

/-- El orden de gravedad. -/
def Gravedad.rango : Gravedad → Nat
  | .leve => 0
  | .grave => 1
  | .muyGrave => 2

/-- Art. 126: "Se impondrá sanción pecuniaria de uno a cinco salarios básicos
unificados del trabajador en general". Art. 127: "Se impondrá sanción
pecuniaria de seis a diez salarios básicos unificados del trabajador en
general". Art. 128: "Se impondrá sanción pecuniaria de once a quince salarios
básicos unificados del trabajador en general". Mínimo en salarios básicos. -/
def salariosMinimos : Gravedad → Nat
  | .leve => 1
  | .grave => 6
  | .muyGrave => 11

/-- Máximo en salarios básicos, de los mismos Arts. 126 a 128. -/
def salariosMaximos : Gravedad → Nat
  | .leve => 5
  | .grave => 10
  | .muyGrave => 15

/-- La multa cabe en el rango de su gravedad. -/
def multaAdmisible (g : Gravedad) (salarioBasico multa : Nat) : Bool :=
  decide (salariosMinimos g * salarioBasico ≤ multa ∧ multa ≤ salariosMaximos g * salarioBasico)

/-- Los rangos no se cruzan: el mínimo de cada clase supera el máximo de la
anterior. -/
theorem rangos_escalonados :
    salariosMaximos .leve < salariosMinimos .grave ∧
      salariosMaximos .grave < salariosMinimos .muyGrave := by decide

/-- Con el salario de 2026, una multa grave va de US$ 2.892 a US$ 4.820. -/
example : multaAdmisible .grave (usd 482) (usd 2892) = true ∧
    multaAdmisible .grave (usd 482) (usd 2891) = false ∧
    multaAdmisible .grave (usd 482) (usd 4820) = true := by decide

/-- Art. 126: la infracción leve lleva multa "o la suspensión de actividades
hasta por ocho días en caso de reincidencia". Art. 127: "o suspensión de
actividades hasta por quince días, a juicio de la autoridad sancionadora".
Art. 128: "o suspensión de actividades hasta por treinta días, a juicio de la
autoridad sancionadora". Días máximos de suspensión. -/
def diasMaximosDeSuspension : Gravedad → Nat
  | .leve => 8
  | .grave => 15
  | .muyGrave => 30

/-- La suspensión cabe en el artículo. En las leves, solo con reincidencia
(I-1620). -/
def suspensionAdmisible (g : Gravedad) (reincidente : Bool) (dias : Nat) : Bool :=
  (g != .leve || reincidente) && decide (dias ≤ diasMaximosDeSuspension g)

example : suspensionAdmisible .leve false 3 = false ∧ suspensionAdmisible .leve true 8 = true ∧
    suspensionAdmisible .grave false 15 = true ∧ suspensionAdmisible .grave false 16 = false := by
  decide

/-- Art. 126, numeral 2: es infracción leve "Negar o retrasar de manera
injustificada por más de 10 días" la transferencia de información. -/
def retrasoSancionable (diasDesdeLaSolicitud : Nat) : Bool := decide (10 < diasDesdeLaSolicitud)

/-- Art. 128, numeral 1: es muy grave "Impedir la asistencia e ingreso de
animales adiestrados de asistencia debidamente certificados por la autoridad
competente a lugares públicos o privados." Fuera de un establecimiento de
salud (Art. 66), impedir el ingreso es infracción muy grave. -/
def gravedadPorImpedirElIngreso (esEstablecimientoDeSalud : Bool) : Option Gravedad :=
  if puedeImpedirseElIngresoDelAnimal esEstablecimientoDeSalud then none else some .muyGrave

example : gravedadPorImpedirElIngreso false = some .muyGrave ∧
    gravedadPorImpedirElIngreso true = none := by decide

/-! ## Art. 129: concurrencia -/

/-- La más grave de dos. -/
def Gravedad.max (a b : Gravedad) : Gravedad := if a.rango ≤ b.rango then b else a

/-- Art. 129: "En caso de concurrencia de infracciones se impondrá la sanción
por la infracción más grave. De ser todas de igual gravedad se impondrá el
máximo de la sanción." Rango en salarios básicos (mínimo, máximo) para una
infracción `g` que concurre con las de `otras`. Sin otras no hay concurrencia
(I-1620). -/
def rangoPorConcurrencia (g : Gravedad) (otras : List Gravedad) : Nat × Nat :=
  let masGrave := otras.foldl Gravedad.max g
  if !otras.isEmpty && otras.all (fun x => decide (x = g)) then
    (salariosMaximos g, salariosMaximos g)
  else (salariosMinimos masGrave, salariosMaximos masGrave)

/-- Dos leves: cinco salarios, el máximo. Una leve y una grave: el rango de la
grave. Una sola leve: su rango. -/
example : rangoPorConcurrencia .leve [.leve] = (5, 5) ∧
    rangoPorConcurrencia .leve [.grave] = (6, 10) ∧
    rangoPorConcurrencia .leve [] = (1, 5) := by decide

/-! ## Art. 130: prescripción -/

/-- Art. 130: "La acción para sancionar estas infracciones prescribe en ciento
ochenta días luego de cometida la infracción." Días calendario; el día ciento
ochenta todavía cabe (I-1619). -/
def accionSancionadoraVigente (diasDesdeLaInfraccion : Nat) : Bool :=
  decide (diasDesdeLaInfraccion ≤ 180)

example : accionSancionadoraVigente 180 = true ∧ accionSancionadoraVigente 181 = false := by
  decide

/-! ## Arts. 134 y 136 a 138: términos del procedimiento -/

/-- Art. 134: la autoridad examina el reclamo "dentro de las veinticuatro horas
siguientes a su presentación". -/
def calificacionATiempo (horasDesdeLaPresentacion : Nat) : Bool :=
  decide (horasDesdeLaPresentacion ≤ 24)

/-- Art. 134, numeral 2: la audiencia "no podrá fijarse en un término mayor de
tres días desde la fecha en que se calificó la reclamación." Si el reclamo
está incompleto, "se dispondrá que se complete en el término de tres días."
Días hábiles. -/
def dentroDeTresDias (diasHabiles : Nat) : Bool := decide (diasHabiles ≤ 3)

/-- Art. 136: la autoridad "podrá suspender la audiencia, por una sola vez y
señalar una nueva fecha y hora para su continuación, dentro del término máximo
de cinco días". -/
def suspensionDeAudienciaValida (suspensionesPrevias diasHabilesHastaLaContinuacion : Nat) :
    Bool :=
  decide (suspensionesPrevias = 0 ∧ diasHabilesHastaLaContinuacion ≤ 5)

/-- Art. 136: "Si la audiencia se extiende más allá de las dieciocho horas, se
suspenderá para continuarla en el día siguiente". La hora en minutos desde la
medianoche; a las 18h00 en punto todavía no se suspende. -/
def audienciaSeSuspendePorLaHora (minutoDelDia : Nat) : Bool := decide (18 * 60 < minutoDelDia)

/-- Art. 137: la resolución se pronuncia "en la misma audiencia o dentro de los
dos días hábiles siguientes y en este caso se notificará a los intervinientes
en las veinticuatro horas siguientes." -/
def resolucionATiempo (diasHabilesDesdeLaAudiencia horasHastaLaNotificacion : Nat) : Bool :=
  decide (diasHabilesDesdeLaAudiencia ≤ 2) &&
    (diasHabilesDesdeLaAudiencia == 0 || decide (horasHastaLaNotificacion ≤ 24))

/-- Art. 137: los requerimientos urgentes se cumplen "de inmediato o en su
defecto dentro del plazo de cinco días contados desde la notificación de la
resolución correspondiente". Días calendario. -/
def requerimientoUrgenteCumplido (diasDesdeLaNotificacion : Nat) : Bool :=
  decide (diasDesdeLaNotificacion ≤ 5)

/-- Art. 137: ante el incumplimiento, "multas de entre uno y quince salarios
básicos unificados del trabajador en general o clausura de hasta treinta días
del local". -/
def multaPorIncumplimientoAdmisible (salarioBasico multa : Nat) : Bool :=
  decide (salarioBasico ≤ multa ∧ multa ≤ 15 * salarioBasico)

/-- El rango de la multa por incumplimiento cubre los tres rangos de los Arts.
126 a 128. -/
theorem incumplimiento_cubre_las_tres (g : Gravedad) (s m : Nat)
    (h : multaAdmisible g s m = true) : multaPorIncumplimientoAdmisible s m = true := by
  simp only [multaAdmisible, multaPorIncumplimientoAdmisible, decide_eq_true_eq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hmin : 1 ≤ salariosMinimos g := by cases g <;> decide
  have hmax : salariosMaximos g ≤ 15 := by cases g <;> decide
  exact ⟨Nat.le_trans (by simpa using Nat.mul_le_mul_right s hmin) h1,
    Nat.le_trans h2 (Nat.mul_le_mul_right s hmax)⟩

/-- Art. 138: "El recurso de reposición debe proponerse en el término de tres
días, ante el mismo organismo que la pronunció, quien la resolverá en el
término de cuarenta y ocho horas." -/
def reposicionATiempo (diasHabilesParaProponer horasParaResolver : Nat) : Bool :=
  dentroDeTresDias diasHabilesParaProponer && decide (horasParaResolver ≤ 48)

/-! ## Arts. 140 y 141: duración máxima y sanciones a la autoridad -/

/-- Art. 140: "En ningún caso el procedimiento sustanciado ante el organismo
administrativo podrá durar más de treinta días término." -/
def duracionMaxima : Nat := 30

/-- Art. 141: a la autoridad que se niega indebidamente a tramitar un reclamo
"se sancionará a las y los responsables, con multa de uno a cinco salarios
básicos unificados del trabajador en general." Es el rango de una infracción
leve. -/
theorem denegacion_como_leve (s m : Nat) :
    multaAdmisible .leve s m = decide (1 * s ≤ m ∧ m ≤ 5 * s) := rfl

/-- Art. 141: "Cuando excedan los plazos máximos contemplados para la duración
del procedimiento, se sancionará a los responsables del retardo con la multa de
cincuenta dólares por cada día de retardo." Días de retardo sobre los treinta
del Art. 140. -/
def multaPorRetardo (diasHabilesDeDuracion : Nat) : Centavos :=
  usd 50 * (diasHabilesDeDuracion - duracionMaxima)

/-- Un procedimiento de treinta y cuatro días lleva US$ 200 de multa; uno de
treinta, ninguna. -/
example : multaPorRetardo 34 = usd 200 ∧ multaPorRetardo 30 = 0 := by decide

end LeyesEcuador.Discapacidades
