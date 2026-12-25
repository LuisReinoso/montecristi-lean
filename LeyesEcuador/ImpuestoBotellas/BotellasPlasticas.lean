import LeyesEcuador.Basico

/-!
# Impuesto redimible a las botellas plásticas no retornables (Decreto-Ley 877, Arts. 3, 6 a 9)

Autor: Daniel Sánchez

Qué botellas pagan, cuánto, cuándo se declara y a quién se devuelve.

Este decreto-ley (R.O.-5S. 401, 21-IX-2023) volvió a crear el impuesto que la Ley de Fomento
Ambiental había puesto en la LRTI. La Corte Constitucional declaró inconstitucional esa ley
(58-11-IN/22) y no amplió su vigencia más allá del 31 de diciembre de 2024 (auto 58-11-IN/24).
El texto anterior decía "hasta" dos centavos y daba un mes más para declarar.

Los montos van en centavos.
-/

namespace LeyesEcuador.ImpuestoBotellas

/-! ## Arts. 3 y 8: qué está gravado -/

/-- Art. 8: "Se encuentra exento del pago de este impuesto el embotellamiento o importación bajo el
régimen de consumo de productos lácteos y medicamentos en botellas de plástico PET no
retornables." -/
inductive Contenido where
  | lacteo
  | medicamento
  | otraBebida
  deriving Repr, DecidableEq

/-- Un lote de envases embotellados o importados. -/
structure Lote where
  contenido : Contenido
  /-- Plástico PET. -/
  esPet : Bool
  retornable : Bool
  unidades : Nat
  deriving Repr

/-- Art. 3: "El hecho generador será embotellar bebidas en botellas plásticas PET no retornables que
se utilicen para contener bebidas alcohólicas, no alcohólicas, gaseosas, no gaseosas y agua." Para
las bebidas importadas es la desaduanización. Con la exención del Art. 8. -/
def gravado (l : Lote) : Bool :=
  l.esPet && !l.retornable && decide (l.contenido = .otraBebida)

/-! ## Arts. 6, 7 y 9: cuánto se paga -/

/-- Art. 7: "Por cada botella plástica PET no retornable gravada con este impuesto, se aplicará la
tarifa de dos centavos de dólar de los Estados Unidos de América (0,02 USD)." -/
def tarifaPorBotella : Centavos := 2

/-- Art. 6: "La base imponible del presente impuesto será el número de unidades embotelladas o
importadas, según corresponda."

Art. 9: "el contribuyente multiplicará el número de unidades embotelladas o importadas, según
corresponda, por la tarifa establecida." -/
def impuesto (l : Lote) : Centavos :=
  if gravado l then l.unidades * tarifaPorBotella else 0

/-- Los lácteos y los medicamentos no pagan, sea cual sea la cantidad. -/
theorem exentos_no_pagan (l : Lote) (h : l.contenido ≠ .otraBebida) : impuesto l = 0 := by
  simp [impuesto, gravado, h]

/-- Una botella retornable no paga. -/
theorem retornable_no_paga (l : Lote) (h : l.retornable = true) : impuesto l = 0 := by
  simp [impuesto, gravado, h]

/-- El impuesto depende del número de botellas, no del precio ni del tamaño: el doble de botellas
paga el doble. -/
theorem doble_de_botellas (l : Lote) :
    impuesto { l with unidades := 2 * l.unidades } = 2 * impuesto l := by
  have h : gravado { l with unidades := 2 * l.unidades } = gravado l := rfl
  simp only [impuesto, h]
  cases gravado l
  · rfl
  · exact Nat.mul_assoc 2 l.unidades tarifaPorBotella

example : impuesto ⟨.otraBebida, true, false, 10000⟩ = usd 200 := by decide
example : impuesto ⟨.lacteo, true, false, 10000⟩ = 0 := by decide
example : impuesto ⟨.otraBebida, false, false, 10000⟩ = 0 := by decide

/-! ## Art. 7: a quién se devuelve -/

/-- Art. 7: "El valor del impuesto se devolverá en su totalidad únicamente a quien sea considerado
reciclador transformador, conforme lo disponga la certificación emitida en conjunto entre el ente
rector de la producción y el ente rector en materia ambiental." Los límites que ponga el reglamento
quedan fuera. -/
def devolucion (recicladorCertificado : Bool) (botellasRecuperadas : Nat) : Centavos :=
  if recicladorCertificado then botellasRecuperadas * tarifaPorBotella else 0

/-- Recuperar todas las botellas gravadas devuelve todo el impuesto. -/
theorem devolucion_total (l : Lote) (h : gravado l = true) :
    devolucion true l.unidades = impuesto l := by
  simp [devolucion, impuesto, h]

/-- Quien recoge botellas sin la certificación no recibe la devolución. -/
theorem sin_certificado_no_hay_devolucion (n : Nat) : devolucion false n = 0 := rfl

/-! ## Art. 9: cuándo se declara -/

/-- Art. 9: los sujetos pasivos "declararán las operaciones gravadas con el mismo, dentro del mes
siguiente al que las efectuó". El Art. 9 manda pagar en el mismo plazo. En las importaciones se
liquida en la declaración de importación y se paga antes del despacho. -/
def mesDeDeclaracion (mesDeLaOperacion : Nat) : Nat := mesDeLaOperacion + 1

end LeyesEcuador.ImpuestoBotellas
