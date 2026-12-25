import LeyesEcuador.COGEP.Recursos

/-!
# Cuantía, calificación de la demanda, contestación y prueba (COGEP, Arts. 144, 146, 150, 151, 156 y 168)

Autor: Daniel Sánchez

Cómo se fija la cuantía en arrendamiento, alimentos y materia laboral, los términos para calificar
y completar la demanda, para anunciar prueba nueva tras la contestación y para aclarar la
contestación, y la suspensión de la audiencia por prueba para mejor resolver.
-/

namespace LeyesEcuador.COGEP

/-! ## Arts. 144 y 150: cuantía -/

/-- Art. 144, numeral 3: "En los procesos provenientes de arrendamiento, la cuantía se determinará
por el importe de la pensión de un año o por lo que valga en el tiempo estipulado, si este es
menor." `mesesEstipulados` es la duración del contrato. -/
def cuantiaDeArrendamiento (pensionMensual : Centavos) (mesesEstipulados : Nat) : Centavos :=
  pensionMensual * min 12 mesesEstipulados

/-- Art. 144, numeral 4: "En los procesos de alimentos se fijará la cuantía atendiendo al máximo de
la pensión reclamada por la o el actor durante un año." Pensiones mensuales reclamadas (I-618). -/
def cuantiaDeAlimentos (pensionesReclamadas : List Centavos) : Centavos :=
  12 * pensionesReclamadas.foldr max 0

/-- Art. 150: "Para efectos de la fijación de la cuantía se considerará solo el monto de la mayor
reclamación individual." -/
def cuantiaLaboralConjunta (reclamaciones : List Centavos) : Centavos :=
  reclamaciones.foldr max 0

/-- Ninguna reclamación individual supera la cuantía de la demanda conjunta. -/
theorem reclamacion_no_supera_la_cuantia {r : Centavos} {l : List Centavos} (h : r ∈ l) :
    r ≤ cuantiaLaboralConjunta l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [cuantiaLaboralConjunta, List.foldr] at *
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

example : cuantiaDeArrendamiento (usd 500) 6 = usd 3000 ∧
    cuantiaDeArrendamiento (usd 500) 24 = usd 6000 := by decide

example : cuantiaDeAlimentos [usd 200, usd 350, usd 300] = usd 4200 := by decide

/-! ## Arts. 146, 151 y 156: calificación y contestación -/

/-- Art. 146: "Presentada la demanda, la o el juzgador, en el término máximo de cinco días,
examinará si cumple los requisitos legales generales y especiales que sean aplicables al caso." -/
def terminoParaCalificar : Nat := 5

/-- Art. 146: "la o el juzgador dispondrá que la o el actor la complete o aclare en el término de
cinco días, determinando explícitamente el o los defectos." -/
def terminoParaCompletarLaDemanda : Nat := 5

/-- Art. 146: si el actor no completa, "ordenará el archivo". Y: "No se ordenará el archivo de la
demanda si el actor aclaró o completó en el término legal previsto en este artículo." Completar el mismo día de la notificación es a tiempo. -/
def demandaSeArchiva (cal : Calendario) (notificacion : Nat) (completo : Option Nat) : Bool :=
  match completo with
  | some d => !(d == notificacion || enTermino cal terminoParaCompletarLaDemanda notificacion d)
  | none => true

example : demandaSeArchiva (semanaHabil []) 0 (some 0) = false := by decide

theorem completar_a_tiempo_evita_archivo (cal : Calendario) {n d : Nat}
    (h : enTermino cal terminoParaCompletarLaDemanda n d = true) :
    demandaSeArchiva cal n (some d) = false := by
  simp [demandaSeArchiva, h]

/-- Art. 151: "En el término de tres días de calificada la contestación se notificará con su
contenido a la parte actora, quien en el término de diez días, podrá anunciar nueva prueba que se
referirá a los hechos expuestos en la contestación." Art. 151: "En materia de niñez y adolescencia,
en el término de un día de calificada la contestación, se notificará con su contenido a la parte
actora, quien en el término de tres días podrá anunciar nueva prueba". -/
def terminoParaNotificarLaContestacion : Materia → Nat
  | .general => 3
  | .ninez => 1

/-- Art. 151: término para anunciar prueba nueva tras la contestación. -/
def terminoParaAnunciarPruebaNueva : Materia → Nat
  | .general => 10
  | .ninez => 3

/-- Art. 151: tras una reforma de excepciones, "se le concederá un término de diez días para
anunciar prueba nueva. En materia de niñez y adolescencia ese término será de cinco días." -/
def terminoPruebaTrasReformaDeExcepciones : Materia → Nat
  | .general => 10
  | .ninez => 5

/-- Días hábiles, como máximo, desde la calificación de la contestación hasta el fin del término
para anunciar prueba nueva. -/
def maximoHastaLaPruebaNueva (m : Materia) : Nat :=
  terminoParaNotificarLaContestacion m + terminoParaAnunciarPruebaNueva m

example : maximoHastaLaPruebaNueva .general = 13 ∧ maximoHastaLaPruebaNueva .ninez = 4 := by
  decide

/-- En niñez y adolescencia todos los términos del Art. 151 son más cortos. -/
theorem ninez_contesta_mas_rapido :
    terminoParaNotificarLaContestacion .ninez < terminoParaNotificarLaContestacion .general ∧
    terminoParaAnunciarPruebaNueva .ninez < terminoParaAnunciarPruebaNueva .general ∧
    terminoPruebaTrasReformaDeExcepciones .ninez <
      terminoPruebaTrasReformaDeExcepciones .general := by decide

/-- Art. 156: el juzgador califica la contestación "en el mismo término previsto para la
calificación de la demanda". Y "ordenará que la contestación o la reconvención se aclaren o
completen en el término de tres días, con la advertencia de tenerlas por no presentadas." -/
def terminoParaCalificarLaContestacion : Nat := terminoParaCalificar

/-- Art. 156: término para aclarar o completar la contestación. -/
def terminoParaCompletarLaContestacion : Nat := 3

/-- La contestación tiene menos tiempo para completarse que la demanda. -/
theorem contestacion_se_completa_antes :
    terminoParaCompletarLaContestacion < terminoParaCompletarLaDemanda := by decide

/-! ## Art. 168: prueba para mejor resolver -/

/-- Art. 168: por la prueba para mejor resolver, "la audiencia se podrá suspender hasta por el
término de quince días." -/
def suspensionPorPruebaParaMejorResolver (dias : Nat) : Bool := decide (dias ≤ 15)

example : suspensionPorPruebaParaMejorResolver 15 = true ∧
    suspensionPorPruebaParaMejorResolver 16 = false := by decide

end LeyesEcuador.COGEP
