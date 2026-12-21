import LeyesEcuador.COIP.Multas

/-!
# Herramientas para los tipos penales (COIP, Arts. 59 y 70)

Autor: Daniel Sánchez

Los módulos de tipos penales (`COIPGravesViolaciones.lean` y los que siguen) guardan el rango de
pena de cada delito en días (I-501). Aquí están los atajos para escribir esos rangos y las dos
comprobaciones que se hacen sobre cada lista: que el rango esté bien formado y quepa en los cuarenta
años del Art. 59, y que tenga su numeral en la tabla de multas del Art. 70 (I-506).
-/

namespace LeyesEcuador.COIP

/-- Un rango de `a` a `b` años, en días. -/
def rangoAnios (a b : Nat) : Rango := ⟨anios a, anios b⟩

/-- Un rango de `a` a `b` meses, en días. -/
def rangoMeses (a b : Nat) : Rango := ⟨meses a, meses b⟩

/-- Una multa fijada en el tipo, de `a` a `b` salarios básicos unificados, en porcentaje de un
salario básico, como `EscalaMulta.porcentajeSBU`. -/
def multaSBU (a b : Nat) : Rango := ⟨100 * a, 100 * b⟩

/-- La multa en centavos para un salario básico `sbu` en centavos (I-01). -/
def multaSBU.enCentavos (r : Rango) (sbu : Nat) : Rango :=
  ⟨porcentaje r.min sbu, porcentaje r.max sbu⟩

/-- Todos los rangos de la lista están bien formados y su máximo cabe en el Art. 59. -/
def rangosValidos (l : List Rango) : Bool :=
  l.all (fun r => r.bienFormado && penaValida r.max)

/-- Todos los rangos de la lista tienen un numeral en la tabla del Art. 70. -/
def rangosConMulta (l : List Rango) : Bool :=
  l.all (fun r => (escalaDe r).isSome)

end LeyesEcuador.COIP
