import LeyesEcuador.CodigoCivil.CivilPago

/-!
# Depósito, juego, renta vitalicia y agencia oficiosa (Código Civil, Arts. 2116 a 2190)

Autor: Daniel Sánchez

> Las partes podrán estipular que el depositario responda de toda especie de
> culpa.

Los montos están en centavos y se redondean hacia abajo (I-01). Los plazos de
años se cuentan en meses completos (I-1505) y los de días excluyen el día
inicial (I-1503).

Lean prueba que la culpa grave de que responde el depositario sin
estipulación (Art. 2127) es la del contrato útil solo al acreedor del Art. 1563,
y que con interés propio pasa a la del contrato de beneficio recíproco.
-/

namespace LeyesEcuador.CodigoCivil.Deposito

open LeyesEcuador.CodigoCivil
open LeyesEcuador.CodigoCivil.Pago

/-! ## Arts. 2124, 2127 y 2144: culpa del depositario -/

/-- Art. 2127: "A falta de estipulación, responderá solamente de la culpa grave.
Pero será responsable de la leve en los casos siguientes". Numeral 1: "Si se ha
ofrecido espontáneamente, o ha pretendido que se le prefiera a otra persona para
depositarlo"; numeral 2: "Si tiene algún interés personal en el depósito". Art.
2124: con remuneración "es responsable hasta de la culpa leve". Art. 2144: en el
depósito necesario "La responsabilidad del depositario se extiende hasta la
culpa leve." La culpa grave es la lata (Art. 29). -/
def culpaDelDepositario (estipulada : Option Culpa) (seOfrecio interesPersonal necesario : Bool) :
    Culpa :=
  match estipulada with
  | some c => c
  | none => if seOfrecio || interesPersonal || necesario then .leve else .lata

/-- Sin estipulación ni interés, el depósito solo aprovecha al depositante, que
es el acreedor de la restitución: culpa lata, como en el Art. 1563. -/
theorem deposito_gratuito_como_regla_general :
    culpaDelDepositario none false false false = culpaDeQueResponde .soloAlAcreedor := rfl

/-- Con interés personal el depósito aprovecha a ambos: culpa leve. -/
theorem deposito_con_interes_como_regla_general :
    culpaDelDepositario none false true false = culpaDeQueResponde .reciproca := rfl

/-! ## Arts. 2165, 2167 y 2168: juego y apuesta -/

/-- Art. 2165: "El juego y la apuesta no producen acción, sino solamente
excepción." Art. 2168: "producirán acción los juegos de fuerza o destreza
corporal", si no contravienen las leyes. -/
def produceAccion (fuerzaODestrezaCorporal contravieneLaLey : Bool) : Bool :=
  fuerzaODestrezaCorporal && !contravieneLaLey

/-- Art. 2165: "si paga el que pierde, no puede repetir lo pagado, a menos que se
haya ganado con dolo." Art. 2167: "Lo pagado por personas que no tienen la libre
administración de sus bienes, podrá repetirse en todo caso". -/
def puedeRepetir (ganadoConDolo sinLibreAdministracion : Bool) : Bool :=
  ganadoConDolo || sinLibreAdministracion

/-! ## Arts. 2175, 2181 y 2182: renta vitalicia -/

/-- Art. 2175: "Es nulo el contrato, si antes de perfeccionarse muere la persona
de cuya existencia pende la duración de la renta, o si al tiempo del contrato
adolecía de una enfermedad que la haya causado la muerte dentro de los treinta
días siguientes." Días desde el contrato hasta la muerte por esa enfermedad. -/
def rentaNula (murioAntesDePerfeccionarse : Bool) (diasHastaLaMuertePorLaEnfermedad : Option Nat) :
    Bool :=
  murioAntesDePerfeccionarse ||
    match diasHastaLaMuertePorLaEnfermedad with
    | none => false
    | some d => decide (d ≤ 30)

example : rentaNula false (some 30) = true ∧ rentaNula false (some 31) = false := by decide

/-- Art. 2181: muerta la persona, "se deberá la de todo el año corriente, si en el
contrato se ha estipulado que se pagase con anticipación; y a falta de esta
estipulación, se deberá solamente la parte que corresponda al número de días
corridos." Pensión anual; días corridos del año y días que tiene ese año. -/
def rentaDelUltimoAnio (pensionAnual diasCorridos diasDelAnio : Nat) (anticipada : Bool) : Nat :=
  if anticipada then pensionAnual else pensionAnual * min diasCorridos diasDelAnio / diasDelAnio

theorem anticipada_no_menos (p d n : Nat) :
    rentaDelUltimoAnio p d n false ≤ rentaDelUltimoAnio p d n true := by
  simp only [rentaDelUltimoAnio, Bool.false_eq_true, ite_true, ite_false]
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm n p]
    exact Nat.mul_le_mul_left p (Nat.min_le_right d n)

/-- US$ 3.650 al año, muerte a los 100 días de un año de 365: US$ 1.000. -/
example : rentaDelUltimoAnio (usd 3650) 100 365 false = usd 1000 := by decide

/-- Art. 2182: "La renta vitalicia no se extingue por prescripción alguna; salvo
que haya dejado de percibirse y demandarse por más de quince años
continuos." -/
def rentaPrescrita (mesesSinPercibirNiDemandar : Nat) : Bool :=
  decide (180 < mesesSinPercibirNiDemandar)

/-! ## Art. 2188: culpa del agente oficioso -/

/-- Por qué tomó la gestión el agente oficioso (Art. 2188). -/
inductive Gestion where
  /-- Art. 2188: "para salvar de un peligro inminente los intereses ajenos" -/
  | peligroInminente
  /-- Art. 2188: "si ha tomado voluntariamente la gestión" -/
  | voluntaria
  /-- Art. 2188: "se haya ofrecido a tomarla, impidiendo que otros la tomasen" -/
  | impidiendoAOtros
  deriving DecidableEq, Repr

/-- Art. 2188: en el peligro inminente "sólo es responsable del dolo o de la culpa
grave"; en la gestión voluntaria "es responsable hasta de la culpa leve"; y si
impidió a otros "responderá de toda culpa." -/
def culpaDelAgente : Gestion → Culpa
  | .peligroInminente => .lata
  | .voluntaria => .leve
  | .impidiendoAOtros => .levisima

end LeyesEcuador.CodigoCivil.Deposito
