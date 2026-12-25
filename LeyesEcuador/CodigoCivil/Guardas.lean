import LeyesEcuador.CodigoCivil.Personas

/-!
# Tutores y curadores: edad, excusas, plazos y remuneración (Código Civil, Arts. 520, 532 a 535, 537, 539 y 545)

Autor: Daniel Sánchez

Art. 545:

> El tutor o curador tendrá, en general, en recompensa de su trabajo, la
> décima parte de los frutos de los bienes pupilares que administre.

Los montos están en centavos y se redondean hacia abajo (I-01). Los plazos de
días se cuentan como en el Art. 33 (I-1503) y los de años en meses completos
(I-1505).

Lean prueba que la edad para ser guardador es la mayoría de edad del Art. 21 y
que la décima repartida entre varios guardadores nunca pasa de la décima.

Los Arts. 525 a 531, 536 y 538 tratan de incapacidades y excusas sin
cifras que calcular.
-/

namespace LeyesEcuador.CodigoCivil

/-! ## Art. 520: edad del guardador -/

/-- Art. 520: "No pueden ser tutores o curadores los que no hayan cumplido
dieciocho años." -/
def puedeSerGuardador (edad : Nat) : Bool := decide (18 ≤ edad)

theorem guardador_es_mayor (e : Nat) : puedeSerGuardador e = esMayorDeEdad e := rfl

/-- Art. 520: al ascendiente, descendiente o testamentario menor de edad "se
aguardará que los cumpla para conferirle el cargo". "Pero será inválido el
nombramiento del tutor o curador menor, cuando, llegando a los dieciocho, sólo
tendría que ejercer la tutela o curaduría por menos de dos años." Meses que
duraría la guarda desde que cumpla dieciocho años. -/
def nombramientoValido (edad : Nat) (parienteOTestamentario : Bool) (mesesDesdeLosDieciocho : Nat) :
    Bool :=
  puedeSerGuardador edad || (parienteOTestamentario && decide (24 ≤ mesesDesdeLosDieciocho))

example : nombramientoValido 17 true 23 = false ∧ nombramientoValido 17 true 24 = true := by decide
example : nombramientoValido 17 false 60 = false := by decide

/-! ## Arts. 533, 535 y 537: excusas -/

/-- Lo que las excusas con cifras necesitan saber del guardador nombrado. -/
structure Nombrado where
  edad : Nat
  /-- Guardas que ya ejerce, sin las curadurías especiales; el juez puede contar
  una como dos (dato). -/
  guardasQueEjerce : Nat := 0
  casadoOConHijosBajoPatriaPotestad : Bool := false
  /-- Hijos bajo patria potestad, más los muertos en acción de guerra. -/
  hijos : Nat := 0
  /-- Meses continuos sirviendo la guarda del mismo pupilo. -/
  mesesConElMismoPupilo : Nat := 0
  /-- Es cónyuge, ascendiente o descendiente del pupilo. -/
  conyugeAscendienteODescendiente : Bool := false
  /-- El pupilo es hijo suyo. -/
  pupiloEsHijo : Bool := false
  /-- El pupilo es descendiente suyo. -/
  pupiloEsDescendiente : Bool := false

/-- Art. 533, numeral 5: los que "han cumplido sesenta y cinco años". Numeral 7:
"Los que ejercen ya dos guardas; y los que, estando casados o teniendo hijos bajo
patria potestad, ejercen ya una guarda". Numeral 8: "Los que tienen bajo su
patria potestad cinco o más hijos". Art. 535: "La excusa del numeral 8., del
Art. 533, no podrá alegarse para no servir la tutela o curaduría de un
descendiente." Art. 537: "El que por diez o más años continuos haya servido la
guarda de un mismo pupilo" podrá excusarse, "pero no podrán alegar esta excusa
el cónyuge, ni un ascendiente o descendiente."

Art. 534, para la guarda de un hijo propio: quien ya ejerce dos guardas puede pedir
"que se le exonere de una de ellas, a fin de encargarse de la guarda de un hijo suyo,
pero no podrá excusarse de ésta." -/
def puedeExcusarse (n : Nombrado) : Bool :=
  decide (65 ≤ n.edad) ||
    (decide (2 ≤ n.guardasQueEjerce) && !n.pupiloEsHijo) ||
    (n.casadoOConHijosBajoPatriaPotestad && decide (n.guardasQueEjerce = 1)) ||
    (decide (5 ≤ n.hijos) && !n.pupiloEsDescendiente) ||
    (decide (120 ≤ n.mesesConElMismoPupilo) && !n.conyugeAscendienteODescendiente)

example : puedeExcusarse { edad := 65 } = true ∧ puedeExcusarse { edad := 64 } = false := by decide

/-- Cinco hijos excusan de una guarda ajena, no de la de un nieto. -/
example : puedeExcusarse { edad := 40, hijos := 5 } = true := by decide
example : puedeExcusarse { edad := 40, hijos := 5, pupiloEsDescendiente := true } = false := by decide

/-- Dos guardas excusan de una tercera, no de la de un hijo propio (Art. 534). -/
example : puedeExcusarse { edad := 40, guardasQueEjerce := 2 } = true := by decide
example : puedeExcusarse { edad := 40, guardasQueEjerce := 2, pupiloEsHijo := true } = false := by decide

/-- Diez años con el mismo pupilo excusan, salvo al abuelo. -/
example : puedeExcusarse { edad := 50, mesesConElMismoPupilo := 120 } = true := by decide
example :
    puedeExcusarse
      { edad := 50, mesesConElMismoPupilo := 120, conyugeAscendienteODescendiente := true } =
      false := by
  decide

/-! ## Arts. 532 y 539: plazos para alegar -/

/-- Art. 539: "las alegará dentro de los treinta días subsiguientes a aquel en
que se le ha hecho saber su nombramiento; y si no se halla en dicha provincia,
pero sí en el territorio de la República, se ampliará este plazo cuatro días por
cada cincuenta kilómetros de distancia". Solo cuentan los tramos completos de
cincuenta kilómetros (I-1519). -/
def ampliacionPorDistancia (kilometros : Nat) : Nat := 4 * (kilometros / 50)

/-- Plazo para alegar las excusas, en días. -/
def plazoParaExcusas (fueraDeLaProvincia : Bool) (kilometros : Nat) : Nat :=
  30 + if fueraDeLaProvincia then ampliacionPorDistancia kilometros else 0

/-- Art. 532: la incapacidad sobreviniente se denuncia "dentro de los tres días
subsiguientes a aquel en que dicha incapacidad haya empezado a existir o
hubiere llegado a su conocimiento; y se ampliará este plazo de la misma manera
que el de treinta días que en el Art. 539 se prescribe." -/
def plazoParaDenunciarIncapacidad (fueraDeLaProvincia : Bool) (kilometros : Nat) : Nat :=
  3 + if fueraDeLaProvincia then ampliacionPorDistancia kilometros else 0

/-- Los dos plazos se amplían igual: siempre los separan veintisiete días. -/
theorem plazos_separados (f : Bool) (k : Nat) :
    plazoParaExcusas f k = plazoParaDenunciarIncapacidad f k + 27 := by
  simp only [plazoParaExcusas, plazoParaDenunciarIncapacidad]
  omega

/-- A 420 km, fuera de la provincia: 30 días más 8 tramos de 50 km, 62 días. -/
example : plazoParaExcusas true 420 = 62 := by decide

/-! ## Art. 545: la décima -/

/-- Art. 545: "la décima parte de los frutos de los bienes pupilares que
administre." "Si hubiere varios tutores o curadores que administren
conjuntamente, se dividirá entre ellos la décima, por partes iguales." Los
ajustes que puede hacer el juez quedan fuera del modelo. -/
def decimaDeCadaGuardador (frutos guardadores : Nat) : Nat := frutos / 10 / guardadores

/-- Entre todos los guardadores nunca reciben más que la décima. -/
theorem decima_no_excede (f g : Nat) : g * decimaDeCadaGuardador f g ≤ f / 10 := by
  simp only [decimaDeCadaGuardador]
  exact Nat.mul_div_le (f / 10) g

/-- Frutos por US$ 24.000 y dos curadores: US$ 1.200 cada uno. -/
example : decimaDeCadaGuardador (usd 24000) 2 = usd 1200 := by decide

end LeyesEcuador.CodigoCivil
