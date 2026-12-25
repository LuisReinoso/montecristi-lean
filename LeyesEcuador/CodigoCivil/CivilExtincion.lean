import LeyesEcuador.CodigoCivil.CivilObligaciones

/-!
# Novación, compensación, confusión, pérdida de la cosa y prueba (Código Civil, Arts. 1661 a 1731)

Autor: Daniel Sánchez

> Deberán constar por escrito los actos o contratos que contienen la entrega o
> promesa de una cosa que valga más de ochenta dólares de los Estados Unidos de
> América.

Los montos están en centavos y se redondean hacia abajo (I-01).

Lean prueba que la compensación deja siempre en cero una de las dos deudas (Art.
1672), que en la confusión con un deudor solidario se cobra a cada codeudor lo
mismo que en el pago del Art. 1538 (Art. 1684) y que el umbral de la prueba de
testigos no cuenta los intereses (Arts. 1726 y 1727).
-/

namespace LeyesEcuador.CodigoCivil.Extincion

open LeyesEcuador.CodigoCivil

/-! ## Arts. 1662, 1663, 1665 y 1666: novación y garantías -/

/-- Art. 1662: "Cuando la segunda obligación consiste simplemente en añadir o
quitar una especie, género o cantidad a la primera, los codeudores subsidiarios
y solidarios podrán ser obligados hasta aquello en que ambas obligaciones
convienen." -/
def obligadoAlCodeudor (primera segunda : Nat) : Nat := min primera segunda

/-- Art. 1663: si son exigibles juntamente la obligación y la pena, "los
privilegios, fianzas, prendas e hipotecas subsistirán hasta el valor de la
deuda principal, sin la pena." -/
def coberturaDeLasGarantias (principal _pena : Nat) : Nat := principal

/-- Art. 1665: "La mera ampliación del plazo de una deuda no constituye
novación; pero pone fin a la responsabilidad de los fiadores". Salvo que
"accedan expresamente a la ampliación." -/
def fiadorSigueObligado (seAmplioElPlazo accedio : Bool) : Bool := !seAmplioElPlazo || accedio

/-- Art. 1666: "La mera reducción del plazo tampoco constituye novación; pero no
podrá reconvenirse a los deudores solidarios o subsidiarios, sino cuando expire
el plazo primitivamente estipulado." Días desde el contrato. -/
def puedeReconvenirAlCodeudor (dias plazoPrimitivo _plazoReducido : Nat) : Bool :=
  decide (plazoPrimitivo < dias)

/-- El último día del plazo primitivo todavía no se puede. -/
example : puedeReconvenirAlCodeudor 90 90 60 = false ∧ puedeReconvenirAlCodeudor 91 90 60 = true := by
  decide

/-! ## Art. 1672: compensación -/

/-- Art. 1672: las deudas "se extinguen recíprocamente en sus respectivos
valores, desde que una y otra reúnen las calidades siguientes". Numeral 1: "Que
sean ambas de dinero o de cosas fungibles o indeterminadas, de igual género y
calidad"; numeral 2: "Que ambas deudas sean líquidas; y,"; numeral 3: "Que ambas
sean actualmente exigibles." -/
def compensar (a b : Nat) (fungiblesLiquidasYExigibles : Bool) : Nat × Nat :=
  if fungiblesLiquidasYExigibles then (a - min a b, b - min a b) else (a, b)

theorem una_queda_en_cero (a b : Nat) : (compensar a b true).1 = 0 ∨ (compensar a b true).2 = 0 := by
  simp only [compensar, ite_true]
  omega

/-- US$ 1.000 contra US$ 300: quedan US$ 700 y nada. -/
example : compensar (usd 1000) (usd 300) true = (usd 700, 0) := by decide

/-! ## Arts. 1683 y 1684: confusión -/

/-- Art. 1683: "Si el concurso de las dos calidades se verifica solamente en una
parte de la deuda, no hay lugar a la confusión, ni se extingue la deuda, sino en
esa parte." Saldo que subsiste. -/
def saldoTrasConfusion (deuda parteConfundida : Nat) : Nat := deuda - parteConfundida

/-- Art. 1684: "Si hay confusión entre uno de varios deudores solidarios y el
acreedor, podrá el primero repetir contra cada uno de sus codeudores, por la
parte o cuota que respectivamente les corresponda en la deuda." Cuotas iguales,
sin insolventes. -/
def repeticionTrasConfusion (deuda deudores : Nat) : Nat := deuda / deudores

theorem confusion_como_pago (d n : Nat) :
    repeticionTrasConfusion d n = Obligaciones.cobroAlCodeudor d n 0 :=
  (Obligaciones.sin_insolventes_cobra_la_cuota d n).symm

/-! ## Arts. 1688 y 1694: pérdida de la cosa -/

/-- Cómo pereció el cuerpo cierto. -/
inductive Perdida where
  /-- Art. 1686: "Cuando el cuerpo cierto que se debe perece, o porque se
  destruye, o porque deja de estar en el comercio, o porque desaparece y se ignora
  si existe, se extingue la obligación". Sin culpa ni mora del deudor. -/
  | sinCulpaNiMora
  /-- Art. 1688: "por culpa o durante la mora del deudor" -/
  | culpaOMora
  /-- Art. 1688: en mora, "por caso fortuito que habría sobrevenido igualmente a
  dicho cuerpo en poder del acreedor" -/
  | moraYCasoQueIgualHabriaOcurrido
  /-- Art. 1694: "por hecho voluntario del deudor, que inculpablemente ignoraba la
  obligación" -/
  | hechoDelDeudorQueIgnoraba
  deriving DecidableEq, Repr

/-- Lo que debe el deudor, dado el precio de la cosa y los perjuicios. Art.
1686: si perece sin culpa "se extingue la obligación". Art. 1688: "el deudor
está obligado al precio de la cosa y a indemnizar al acreedor"; en el caso
fortuito que igual habría ocurrido "sólo se deberá la indemnización de los
perjuicios de la mora." Art. 1694: "se deberá solamente el precio, sin otra
indemnización de perjuicios." -/
def debeTrasLaPerdida (p : Perdida) (precio perjuicios perjuiciosDeLaMora : Nat) : Nat :=
  match p with
  | .sinCulpaNiMora => 0
  | .culpaOMora => precio + perjuicios
  | .moraYCasoQueIgualHabriaOcurrido => perjuiciosDeLaMora
  | .hechoDelDeudorQueIgnoraba => precio

/-! ## Arts. 1726 y 1727: prueba de testigos -/

/-- Art. 1726: "No se incluirán en esta cantidad los frutos, intereses u otros
accesorios de la especie o cantidad debida." Valor que cuenta. -/
def valorQueCuenta (principal _accesorios : Nat) : Nat := principal

/-- Art. 1726: deben constar por escrito los que contienen la entrega o promesa
"de una cosa que valga más de ochenta dólares". -/
def debeConstarPorEscrito (principal accesorios : Nat) : Bool :=
  decide (usd 80 < valorQueCuenta principal accesorios)

/-- Art. 1727: "Al que demanda una cosa de más de ochenta dólares de los Estados
Unidos de América de valor no se le admitirá la prueba de testigos, aunque limite
a ese valor la demanda." "Tampoco es admisible la prueba de testigos en las
demandas de menos de ochenta dólares de los Estados Unidos de América, cuando se
declara que lo que se demanda es parte o resto de un crédito que debió ser
consignado por escrito y no lo fue." Art. 1728: salvo principio de prueba por
escrito u otra excepción. -/
def admiteTestigos (valorDeLaCosa : Nat) (parteDeCreditoQueDebioEscribirse excepcion : Bool) :
    Bool :=
  excepcion || (decide (valorDeLaCosa ≤ usd 80) && !parteDeCreditoQueDebioEscribirse)

theorem intereses_no_cuentan (p a b : Nat) :
    debeConstarPorEscrito p a = debeConstarPorEscrito p b := rfl

example : debeConstarPorEscrito (usd 80) (usd 50) = false := by decide
example : admiteTestigos (usd 81) false false = false := by decide
example : admiteTestigos (usd 50) true false = false := by decide

end LeyesEcuador.CodigoCivil.Extincion
