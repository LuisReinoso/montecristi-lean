import LeyesEcuador.CodigoTrabajo.Terminacion

/-!
# Prueba de conformidad de una reforma (ejemplo; Código del Trabajo, Art. 188)

Autor: Daniel Sánchez

Este módulo es un prototipo. La reforma que prueba es inventada: no corresponde
a ningún proyecto de ley real. Sirve para mostrar el método: una reforma se
escribe como una regla más, y su conformidad con la Constitución es un
enunciado que Lean prueba o refuta con un caso concreto.

Un conflicto no se cuenta: se exhibe. Si la reforma deja a una persona con menos
de lo que le daba la norma vigente, el teorema `*_no_conforme` da los días de
servicio donde ocurre.

La lectura de qué exige la Constitución está decidida en I-259.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-- Una reforma hipotética al Art. 188: el tope de la escala baja o sube de
veinticinco meses a `tope` meses. La parte de hasta tres años no cambia. -/
def mesesReformados (tope diasServicio : Nat) : Nat :=
  if aniosArt188 diasServicio ≤ 3 then 3 else min (aniosArt188 diasServicio) tope

/-- Art. 326, numeral 2: "Los derechos laborales son irrenunciables e
intangibles." Se lee como que una reforma no puede pagar menos que la norma
vigente a nadie (I-259). La reforma es conforme si, para todo tiempo de
servicio, no baja los meses de indemnización. -/
def ReformaConforme (tope : Nat) : Prop :=
  ∀ dias : Nat, mesesIndemnizacion dias ≤ mesesReformados tope dias

/-- Un tope de veinticinco meses o más es conforme. -/
theorem tope_alto_conforme {tope : Nat} (h : 25 ≤ tope) : ReformaConforme tope := by
  intro dias
  simp only [mesesIndemnizacion, mesesReformados]
  by_cases hd : aniosArt188 dias ≤ 3 <;> simp only [hd, ↓reduceIte] <;> omega

/-- Con trece años de servicio la norma vigente paga trece meses y una reforma
con tope de doce paga doce. Ese es el conflicto con el Art. 326.2. -/
theorem tope_doce_no_conforme : ¬ ReformaConforme 12 := by
  intro h
  exact absurd (h (13 * 365)) (by decide)

/-- Recuerda la jerarquía (Arts. 424 y 425): en un conflicto entre la Constitución y una
norma con el rango del Código, se aplica la Constitución. Que haya conflicto lo prueba
`tope_doce_no_conforme`; este teorema no depende de la reforma. -/
theorem la_constitucion_prevalece_sobre_la_reforma :
    prevaleciente constitucion codigoTrabajo = some constitucion :=
  constitucion_prevalece_codigo

example : mesesIndemnizacion (13 * 365) = 13 ∧ mesesReformados 12 (13 * 365) = 12 := by
  decide

end LeyesEcuador.CodigoTrabajo
