import LeyesEcuador.COIP.MedidasCautelares

/-!
# Investigación previa e instrucción (COIP, Arts. 585 a 587, 592 a 594, 596, 600 y 602)

Autor: Daniel Sánchez

Los plazos del procedimiento ordinario hasta la audiencia de evaluación y preparatoria de juicio:
cuánto puede durar la investigación previa, cuánto la instrucción con sus ampliaciones, y en
cuántos días se convocan y celebran las audiencias.

Los plazos se cuentan en días desde el hecho que nombra cada artículo, y un plazo de N días se
cumple hasta el día N inclusive (I-95). La investigación previa usa el mismo corte de cinco años
que la clase de delito del Art. 541, numeral 4.
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 585 a 587: investigación previa y archivo -/

/-- Art. 585, numeral 1: "En los delitos sancionados con pena privativa de libertad de hasta cinco
años durará hasta un año."

Art. 585, numeral 2: "En los delitos sancionados con pena privativa de libertad de más de cinco
años durará hasta dos años."

Art. 585, numeral 3: "En los casos de desaparición de personas, no se podrá concluir la
investigación hasta que la persona aparezca o se cuente con los elementos necesarios para formular
una imputación por el delito correspondiente".

Plazo máximo en días, contado desde el inicio de la investigación; `none` cuando no hay plazo. -/
def plazoInvestigacionPrevia (penaMaximaDias : Nat) (desaparicion : Bool) : Option Nat :=
  if desaparicion then none
  else if penaMaximaDias ≤ anios 5 then some (anios 1) else some (anios 2)

/-- El corte es el de la caducidad: los delitos de prisión se investigan un año, los de reclusión
dos (Art. 541, numeral 4). -/
theorem investigacion_segun_clase (d : Nat) :
    plazoInvestigacionPrevia d false =
      some (match claseDelito d with
        | .prision => anios 1
        | .reclusion => anios 2) := by
  unfold plazoInvestigacionPrevia claseDelito
  by_cases h : d ≤ anios 5
  · have h' : ¬anios 5 < d := by omega
    simp [h, h']
  · have h' : anios 5 < d := by omega
    simp [h, h']

example : plazoInvestigacionPrevia homicidio.max false = some (anios 2) := by decide

/-- Art. 586: "Transcurridos los plazos señalados, de no contar con los elementos necesarios para
formular cargos, la o el fiscal, en el plazo de diez días, solicitará el archivo del caso". Último
día para pedir el archivo, contado desde el inicio de la investigación. -/
def ultimoDiaParaPedirArchivo (plazoInvestigacion : Nat) : Nat := plazoInvestigacion + 10

/-- Art. 587, numeral 1: el juez comunica el pedido de archivo a la víctima y al denunciado "para
que se pronuncien en el plazo de tres días." -/
def plazoParaPronunciarseSobreElArchivo : Nat := 3

/-! ## Arts. 592, 593 y 596: duración de la instrucción -/

/-- Las tres clases de instrucción con plazo propio en el Art. 592. -/
inductive ClaseInstruccion where
  | ordinaria
  | transito
  | flagrante
  deriving Repr, DecidableEq

/-- Art. 592: la instrucción "no podrá exceder del plazo máximo de noventa días."

Art. 592, numeral 1: "En delitos de tránsito la instrucción concluirá dentro del plazo máximo de
cuarenta y cinco días."

Art. 592, numeral 2: "En todo delito flagrante la instrucción durará hasta treinta días." -/
def plazoBaseInstruccion : ClaseInstruccion → Nat
  | .ordinaria => 90
  | .transito => 45
  | .flagrante => 30

/-- Art. 592: "En ningún caso una instrucción fiscal podrá durar más de ciento veinte días. En
delitos de tránsito no podrá durar más de setenta y cinco días y en delitos flagrantes más de
sesenta días." -/
def topeInstruccion : ClaseInstruccion → Nat
  | .ordinaria => 120
  | .transito => 75
  | .flagrante => 60

/-- Art. 593: "Realizada la o las vinculaciones, el plazo de la instrucción se ampliará en treinta
días improrrogables." Una ampliación, sean una o varias las personas vinculadas (I-514).

Art. 596: realizada la reformulación de cargos, "el plazo de la instrucción se incrementará en
treinta días improrrogables, sin que la o el fiscal pueda solicitar una nueva reformulación."

`fijadoPorElFiscal` es el plazo que el fiscal fija en la audiencia de formulación de cargos. -/
def plazoInstruccion (c : ClaseInstruccion) (fijadoPorElFiscal : Nat)
    (huboVinculacion huboReformulacion : Bool) : Nat :=
  min (min fijadoPorElFiscal (plazoBaseInstruccion c) + (if huboVinculacion then 30 else 0) +
    (if huboReformulacion then 30 else 0)) (topeInstruccion c)

/-- Ninguna instrucción pasa del tope de su clase. -/
theorem instruccion_hasta_el_tope (c : ClaseInstruccion) (f : Nat) (v r : Bool) :
    plazoInstruccion c f v r ≤ topeInstruccion c := by
  simp only [plazoInstruccion]
  omega

/-- Cada tope es el plazo base más una ampliación de treinta días: con una sola ampliación el tope
nunca corta, con las dos siempre corta. -/
theorem tope_es_base_mas_treinta (c : ClaseInstruccion) :
    topeInstruccion c = plazoBaseInstruccion c + 30 := by
  cases c <;> rfl

theorem una_ampliacion_cabe (c : ClaseInstruccion) :
    plazoInstruccion c (plazoBaseInstruccion c) true false = topeInstruccion c := by
  cases c <;> rfl

theorem dos_ampliaciones_topan (c : ClaseInstruccion) :
    plazoInstruccion c (plazoBaseInstruccion c) true true = topeInstruccion c := by
  cases c <;> rfl

/-- Art. 592: "No tendrá valor alguno las diligencias practicadas después de los plazos previstos."
-/
def diligenciaValida (diaDeLaDiligencia plazo : Nat) : Bool := decide (diaDeLaDiligencia ≤ plazo)

/-- Una instrucción flagrante fijada en treinta días, con reformulación: sesenta días; la
diligencia del día 61 no vale. -/
example : diligenciaValida 61 (plazoInstruccion .flagrante 30 false true) = false := by decide

/-! ## Arts. 593, 594, 600 y 602: audiencias -/

/-- Art. 593: la audiencia de vinculación "se llevará a cabo en un plazo no mayor a cinco días". -/
def plazoAudienciaVinculacion : Nat := 5

/-- Art. 594, numeral 2: "La o el juzgador, dentro de veinticuatro horas, señalará día y hora para
la audiencia, que deberá realizarse dentro de los cinco días posteriores a la solicitud, salvo los
casos de flagrancia". -/
def formulacionDeCargosATiempo (horasHastaElSenalamiento diasHastaLaAudiencia : Nat) : Bool :=
  decide (horasHastaElSenalamiento ≤ 24) && decide (diasHastaLaAudiencia ≤ 5)

/-- Art. 600: la audiencia de evaluación y preparatoria de juicio "será convocada en un plazo no
mayor a cinco días y se efectuará en un plazo no mayor a quince días."

Art. 602, numeral 2: "El señalamiento de día y hora para la audiencia, se hará dentro de los cinco
días siguientes a la petición fiscal. La audiencia se efectuará en un plazo no mayor a los quince
días siguientes a la notificación." -/
def audienciaPreparatoriaATiempo (diasHastaLaConvocatoria diasHastaLaAudiencia : Nat) : Bool :=
  decide (diasHastaLaConvocatoria ≤ 5) && decide (diasHastaLaAudiencia ≤ 15)

/-- Art. 600: "Cuando se trate de un delito sancionado con pena privativa de libertad de más de
quince años o a pedido del acusador particular, la o el fiscal elevará la abstención en consulta a
la o al fiscal superior, para que la ratifique o revoque, en un plazo máximo de treinta días". -/
def abstencionEnConsulta (penaMaximaDias : Nat) (pedidoDelAcusadorParticular : Bool) : Bool :=
  decide (anios 15 < penaMaximaDias) || pedidoDelAcusadorParticular

/-- Plazo del fiscal superior para absolver la consulta. -/
def plazoConsultaAbstencion : Nat := 30

/-- Art. 600: ratificada la abstención, el juez dicta el sobreseimiento "en el plazo máximo de tres
días cuando exista una persona privada de libertad, caso contrario lo dictará en el plazo de hasta
diez días." -/
def plazoSobreseimiento (personaPrivadaDeLibertad : Bool) : Nat :=
  if personaPrivadaDeLibertad then 3 else 10

/-- El asesinato va siempre en consulta; el homicidio (diez a trece
años) solo si lo pide el acusador particular. -/
example : abstencionEnConsulta asesinato.max false = true := by decide
example : abstencionEnConsulta homicidio.max false = false := by decide

/-- Con una persona presa, el sobreseimiento llega antes. -/
theorem preso_sobreseimiento_antes : plazoSobreseimiento true < plazoSobreseimiento false := by
  decide

end LeyesEcuador.COIP
