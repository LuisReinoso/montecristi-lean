import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.FinanzasPublicas

/-!
# Mutuo e intereses (Código Civil, Arts. 2103, 2107, 2109, 2110, 2111, 2113 y 2115)

Autor: Daniel Sánchez

> El interés convencional, civil o mercantil, no podrá exceder de los tipos
> máximos que se fijaren de acuerdo con la ley; y en lo que excediere, lo
> reducirán los tribunales aún sin solicitud del deudor.

El Código no fija el interés máximo: lo fija la autoridad monetaria según la
ley, y el modelo lo recibe como dato. Las tasas se expresan en centésimas de
punto porcentual (1.250 es 12,5 % al año). Los montos están en centavos y las
divisiones se redondean hacia abajo (I-01).

Lean prueba que la prohibición de intereses de intereses (Art. 2113) coincide
con la del anatocismo en el Art. 308 de la Constitución.
-/

namespace LeyesEcuador.CodigoCivil

open Constitucion

/-! ## Arts. 2103 y 2107: cuándo se paga -/

/-- Art. 2103: "Si no se hubiere fijado término para el pago, no habrá derecho
de exigirlo sino después de los diez días subsiguientes a la entrega." Días
contados desde la entrega, sin contar el de la entrega (I-1503). -/
def pagoExigibleSinTermino (diasDesdeLaEntrega : Nat) : Bool := decide (10 < diasDesdeLaEntrega)

example : pagoExigibleSinTermino 10 = false ∧ pagoExigibleSinTermino 11 = true := by decide

/-- Art. 2107: "Podrá el mutuario pagar toda la cantidad prestada, aún antes del
término estipulado, salvo que se hayan pactado intereses." -/
def puedePagarAntes (seHanPactadoIntereses : Bool) : Bool := !seHanPactadoIntereses

/-! ## Arts. 2109 y 2110: tasa que se cobra -/

/-- Qué dice el contrato sobre los intereses. -/
inductive Estipulacion where
  | sinIntereses
  /-- Art. 2110: "Si se estipulan en general intereses, sin determinar la
  cuota, se entenderán los intereses legales." -/
  | sinCuota
  /-- Tasa anual pactada, en centésimas de punto porcentual. -/
  | tasa (centesimas : Nat)
  deriving Repr, DecidableEq

/-- Tasa anual que se debe. Art. 2109: el exceso sobre el máximo "lo reducirán
los tribunales aún sin solicitud del deudor." Art. 2110: "Interés legal es el
que determine el organismo competente del Estado." El modelo también limita el
interés legal al máximo (I-1515). -/
def tasaDebida (e : Estipulacion) (legal maximo : Nat) : Nat :=
  match e with
  | .sinIntereses => 0
  | .sinCuota => min legal maximo
  | .tasa t => min t maximo

/-- Ninguna estipulación hace deber más que el máximo. -/
theorem tasa_debida_tope (e : Estipulacion) (l m : Nat) : tasaDebida e l m ≤ m := by
  cases e <;> simp [tasaDebida, Nat.min_le_right]

/-- Una tasa dentro del máximo se respeta. -/
theorem tasa_dentro_del_maximo {t m : Nat} (l : Nat) (h : t ≤ m) :
    tasaDebida (.tasa t) l m = t := by
  simp [tasaDebida, Nat.min_eq_left h]

/-- Pactado el 20 % con un máximo de 16,77 %, se debe el 16,77 %. -/
example : tasaDebida (.tasa 2000) 900 1677 = 1677 := by decide

/-- Art. 2111: "Si se han pagado intereses no estipulados, podrán repetirse o
imputarse al capital." Lo que se puede repetir: lo pagado por intereses sobre
lo que se debía. -/
def interesesRepetibles (pagado debido : Nat) : Nat := pagado - debido

/-! ## Art. 2113: sin intereses de intereses -/

/-- Art. 2113: "Se prohíbe estipular intereses de intereses." El interés de
`anios` años se calcula solo sobre el capital. -/
def interesSimple (capital tasa anios : Nat) : Nat := capital * tasa * anios / 10000

/-- Sin capitalizar, el interés de varios años no es menor que la suma del de
cada año: lo que se pierde es solo el redondeo. -/
theorem interes_simple_aditivo (c t a b : Nat) :
    interesSimple c t a + interesSimple c t b ≤ interesSimple c t (a + b) := by
  simp only [interesSimple, Nat.mul_add]
  exact div_add_div_le _ _ _

/-- US$ 10.000 al 12 % durante tres años: US$ 3.600. -/
example : interesSimple (usd 10000) 1200 3 = usd 3600 := by decide

/-- Una estipulación de intereses es válida si no capitaliza intereses (Art.
2113) y no pasa del máximo (Art. 2109). -/
def estipulacionValida (interesesDeIntereses : Bool) (tasa maximo : Nat) : Bool :=
  !interesesDeIntereses && decide (tasa ≤ maximo)

/-- Constitución, Art. 308: lo que el Código Civil permite estipular no es
anatocismo. -/
theorem valida_no_es_anatocismo (a : Bool) (t m : Nat) (h : estipulacionValida a t m = true) :
    cobroPermitido a = true := by
  cases a <;> simp_all [estipulacionValida, cobroPermitido]

/-! ## Art. 2115: usura -/

/-- Art. 2115: "El acreedor que pactare o percibiere intereses superiores al
máximo permitido con arreglo a la ley, aún cuando fuere en concepto de cláusula
penal, perderá el veinte por ciento de su crédito que será entregado al
Instituto Ecuatoriano de Seguridad Social, para el Seguro Social Campesino". -/
def perdidaPorUsura (credito tasaPactada tasaPercibida maximo : Nat) : Nat :=
  if maximo < max tasaPactada tasaPercibida then porcentaje 20 credito else 0

/-- Lo que el acreedor conserva de su crédito. -/
def creditoConservado (credito tasaPactada tasaPercibida maximo : Nat) : Nat :=
  credito - perdidaPorUsura credito tasaPactada tasaPercibida maximo

/-- El acreedor usurero conserva al menos el 80 % de su crédito. -/
theorem conserva_ochenta (c t p m : Nat) : c * 80 / 100 ≤ creditoConservado c t p m := by
  simp only [creditoConservado, perdidaPorUsura, porcentaje]
  split <;> omega

/-- Sin usura, ni pactada ni percibida, no pierde nada. -/
theorem sin_usura_no_pierde {t p m : Nat} (c : Nat) (h : t ≤ m) (h' : p ≤ m) :
    creditoConservado c t p m = c := by
  have : ¬ m < max t p := by omega
  simp [creditoConservado, perdidaPorUsura, this]

/-- Un crédito de US$ 50.000 pactado sobre el máximo: el acreedor pierde
US$ 10.000, que van al Seguro Social Campesino. -/
example : perdidaPorUsura (usd 50000) 2500 2500 1677 = usd 10000 := by decide

/-- Pactar dentro del máximo y cobrar más también se sanciona. -/
example : perdidaPorUsura (usd 50000) 1000 2500 1677 = usd 10000 := by decide

end LeyesEcuador.CodigoCivil
