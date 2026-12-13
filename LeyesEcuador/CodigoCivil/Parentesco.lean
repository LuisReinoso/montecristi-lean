import LeyesEcuador.CodigoCivil.Personas

/-!
# Parentesco (Código Civil, Arts. 22, 23, 26 y 27)

Autor: Daniel Sánchez

> Los grados de consanguinidad entre dos personas se cuentan por el número de
> generaciones. Así, el nieto está en segundo grado de consanguinidad con el
> abuelo; y dos primos hermanos, en cuarto grado de consanguinidad entre sí.

Dos parientes consanguíneos se describen por las generaciones que separan a
cada uno de su ascendiente común más cercano. Si uno de ellos es ese
ascendiente, su cuenta es cero. El grado es la suma de las dos cuentas.

Los Arts. 24 y 25 (filiación) y 28 (representantes legales) no tienen una
cifra que calcular.
-/

namespace LeyesEcuador.CodigoCivil

/-! ## Art. 22: consanguinidad -/

/-- Dos personas unidas por un ascendiente común: cuántas generaciones separan a
cada una de él. -/
structure Consanguinidad where
  generacionesA : Nat
  generacionesB : Nat
  deriving Repr, DecidableEq

/-- Línea del parentesco. -/
inductive Linea where
  | recta
  | colateral
  deriving Repr, DecidableEq

/-- Art. 22: "Los grados de consanguinidad entre dos personas se cuentan por el
número de generaciones." -/
def Consanguinidad.grado (c : Consanguinidad) : Nat := c.generacionesA + c.generacionesB

/-- Art. 22: "Cuando una de las dos personas es ascendiente de la otra, la
consanguinidad es en línea recta; y cuando las dos personas proceden de un
ascendiente común, y una de ellas no es ascendiente de la otra, la
consanguinidad es en línea colateral o transversal." -/
def Consanguinidad.linea (c : Consanguinidad) : Linea :=
  if c.generacionesA = 0 ∨ c.generacionesB = 0 then .recta else .colateral

/-- El mismo parentesco visto desde la otra persona. -/
def Consanguinidad.inverso (c : Consanguinidad) : Consanguinidad :=
  ⟨c.generacionesB, c.generacionesA⟩

/-- El grado y la línea no dependen de desde quién se mire. -/
theorem grado_simetrico (c : Consanguinidad) : c.inverso.grado = c.grado := by
  simp [Consanguinidad.inverso, Consanguinidad.grado, Nat.add_comm]

theorem linea_simetrica (c : Consanguinidad) : c.inverso.linea = c.linea := by
  simp only [Consanguinidad.inverso, Consanguinidad.linea]
  by_cases h1 : c.generacionesA = 0 <;> by_cases h2 : c.generacionesB = 0 <;> simp [h1, h2]

/-- No hay parientes colaterales en primer grado: el más cercano es el
hermano, en segundo grado. -/
theorem colateral_desde_segundo_grado (c : Consanguinidad) (h : c.linea = .colateral) :
    2 ≤ c.grado := by
  simp only [Consanguinidad.linea] at h
  simp only [Consanguinidad.grado]
  split at h
  · simp at h
  · omega

/-- Art. 22: "el nieto está en segundo grado de consanguinidad con el abuelo; y
dos primos hermanos, en cuarto grado de consanguinidad entre sí." -/
def nietoYAbuelo : Consanguinidad := ⟨2, 0⟩
def primosHermanos : Consanguinidad := ⟨2, 2⟩
def hermanos : Consanguinidad := ⟨1, 1⟩
def tioYSobrino : Consanguinidad := ⟨2, 1⟩

example : nietoYAbuelo.grado = 2 ∧ nietoYAbuelo.linea = .recta := by decide
example : primosHermanos.grado = 4 ∧ primosHermanos.linea = .colateral := by decide
example : hermanos.grado = 2 ∧ tioYSobrino.grado = 3 := by decide

/-! ## Art. 23: afinidad -/

/-- Art. 23: "La línea y grado de afinidad entre dos personas se determina por
la línea y grado de consanguinidad respectivos". La afinidad de una persona con
un pariente de su cónyuge (o del otro progenitor de su hijo) es el parentesco
de consanguinidad de este con ese pariente. -/
def afinidad (consanguinidadDelConyuge : Consanguinidad) : Linea × Nat :=
  (consanguinidadDelConyuge.linea, consanguinidadDelConyuge.grado)

/-- Art. 23: "así, entre suegros y yernos hay línea recta o directa de afinidad
en primer grado, y entre cuñados, línea colateral de afinidad en segundo
grado." -/
example : afinidad ⟨1, 0⟩ = (.recta, 1) := by decide
example : afinidad hermanos = (.colateral, 2) := by decide

/-! ## Art. 26: hermanos carnales y medios hermanos -/

/-- Clase de hermanos. -/
inductive ClaseDeHermano where
  | carnal
  | medioHermano
  deriving Repr, DecidableEq

/-- Art. 26: "Se denominan carnales los hermanos que lo son por parte de padre
y por parte de madre; y medios hermanos, los que son simplemente paternos o
maternos." Sin padre ni madre en común no son hermanos. -/
def claseDeHermano (mismoPadre mismaMadre : Bool) : Option ClaseDeHermano :=
  if mismoPadre && mismaMadre then some .carnal
  else if mismoPadre || mismaMadre then some .medioHermano
  else none

theorem carnales_iff (p m : Bool) :
    claseDeHermano p m = some .carnal ↔ p = true ∧ m = true := by
  cases p <;> cases m <;> decide

/-! ## Art. 27: parientes que deben ser oídos -/

/-- Lo que el Art. 27 necesita saber de una persona respecto de otra. -/
structure Allegado where
  esConyuge : Bool := false
  gradoDeConsanguinidad : Option Nat := none
  gradoDeAfinidad : Option Nat := none
  edad : Nat

/-- Art. 27: "se entenderán comprendidos en esta denominación el cónyuge de
dicha persona y sus consanguíneos, hasta el cuarto grado, de uno y otro sexo,
mayores de edad. A falta de consanguíneos en suficiente número, serán oídos los
afines hasta el segundo grado." Si faltan consanguíneos llega como dato y a los
afines también se les pide mayoría de edad (I-1507). -/
def esOidoComoPariente (a : Allegado) (faltanConsanguineos : Bool) : Bool :=
  a.esConyuge ||
    (esMayorDeEdad a.edad &&
      ((match a.gradoDeConsanguinidad with
        | some g => decide (g ≤ 4)
        | none => false) ||
       (faltanConsanguineos &&
        match a.gradoDeAfinidad with
        | some g => decide (g ≤ 2)
        | none => false)))

/-- Un primo hermano mayor de edad es oído; un primo segundo (sexto grado), no. -/
example : esOidoComoPariente { gradoDeConsanguinidad := some 4, edad := 30 } false = true := by
  decide

example : esOidoComoPariente { gradoDeConsanguinidad := some 6, edad := 30 } false = false := by
  decide

/-- Un sobrino de diecisiete años no es oído. -/
example : esOidoComoPariente { gradoDeConsanguinidad := some 3, edad := 17 } false = false := by
  decide

/-- Un cuñado solo es oído si faltan consanguíneos. -/
example : esOidoComoPariente { gradoDeAfinidad := some 2, edad := 40 } false = false := by decide
example : esOidoComoPariente { gradoDeAfinidad := some 2, edad := 40 } true = true := by decide

/-- Un menor de edad solo es oído si es el cónyuge. -/
theorem menor_solo_si_conyuge (a : Allegado) (f : Bool) (h : esMenorDeEdad a.edad = true)
    (ho : esOidoComoPariente a f = true) : a.esConyuge = true := by
  simp only [esMenorDeEdad, Bool.not_eq_true'] at h
  simpa [esOidoComoPariente, h] using ho

/-- Art. 27: "Serán preferidos los descendientes y ascendientes a los
colaterales, y entre éstos los de más cercano parentesco." Entre dos
parientes de la misma línea se prefiere al de grado menor (I-1507). -/
def preferido (x y : Consanguinidad) : Bool :=
  (x.linea == .recta && y.linea == .colateral) ||
    (x.linea == y.linea && decide (x.grado < y.grado))

/-- La preferencia nunca va en los dos sentidos. -/
theorem preferido_asimetrico (x y : Consanguinidad) (h : preferido x y = true) :
    preferido y x = false := by
  simp only [preferido] at h ⊢
  cases hx : x.linea <;> cases hy : y.linea <;> simp_all <;> omega

/-- Un hermano se prefiere a un primo; un nieto, a un hermano. -/
example : preferido hermanos primosHermanos = true := by decide
example : preferido nietoYAbuelo hermanos = true := by decide

end LeyesEcuador.CodigoCivil
