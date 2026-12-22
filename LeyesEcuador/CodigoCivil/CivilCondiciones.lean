import LeyesEcuador.CodigoCivil.CivilExtincion

/-!
# Consentimiento, obligaciones naturales y condicionales (Código Civil, Arts. 1466 a 1509)

Autor: Daniel Sánchez

> La condición suspensiva que no se cumpliere en el lapso de quince años, se
> entenderá fallida; y la condición resolutoria que no se cumpliere en el mismo
> tiempo, se entenderá no escrita, a menos que, en uno y otro caso, sea la
> muerte de una persona uno de los elementos de la condición.

Los montos están en centavos (I-01). Los quince años del Art. 1498 se cuentan en meses
completos (I-1505).

Lean prueba que la pérdida de la cosa antes de cumplirse la condición (Art.
1502) se rige igual que la pérdida del cuerpo cierto de los Arts. 1686 y 1688.
-/

namespace LeyesEcuador.CodigoCivil.Condiciones

open LeyesEcuador.CodigoCivil

/-! ## Art. 1474: dolo de un tercero -/

/-- Art. 1474: el dolo que no vicia el consentimiento da acción de perjuicios
"contra las primeras por el valor total de los perjuicios, y contra las
segundas, hasta el valor del provecho que han reportado del dolo." Las primeras
lo fraguaron; las segundas se aprovecharon. -/
def respondeDelDolo (perjuicios provecho : Nat) (loFraguo : Bool) : Nat :=
  if loFraguo then perjuicios else min perjuicios provecho

theorem aprovechado_no_mas_que_el_autor (p v : Nat) :
    respondeDelDolo p v false ≤ respondeDelDolo p v true := by
  simp only [respondeDelDolo, Bool.false_eq_true, ite_true, ite_false]
  omega

/-! ## Art. 1486: obligaciones naturales -/

/-- Art. 1486: las naturales "no confieren derecho para exigir su cumplimiento;
pero que, cumplidas autorizan para retener lo que se ha dado o pagado en razón
de ellas." "Para que no pueda pedirse la restitución en virtud de estas cuatro
clases de obligaciones, es necesario que el pago se haya hecho voluntariamente
por el que tenía la libre administración de sus bienes." -/
def puedeRetener (natural voluntario libreAdministracion : Bool) : Bool :=
  !natural || (voluntario && libreAdministracion)

/-- Art. 1486: solo la obligación civil es exigible. -/
def exigible (civil : Bool) : Bool := civil

/-! ## Arts. 1494, 1496 y 1498: validez y caducidad de las condiciones -/

/-- Art. 1494: "Son nulas las obligaciones contraídas bajo una condición
potestativa que consista en la mera voluntad de la persona que se obliga." -/
def obligacionNula (potestativaDeLaMeraVoluntadDelDeudor : Bool) : Bool :=
  potestativaDeLaMeraVoluntadDelDeudor

/-- Clase de condición. -/
inductive Clase where
  | suspensiva
  | resolutoria
  deriving DecidableEq, Repr

/-- Qué queda de una condición que no puede cumplirse. -/
inductive Efecto where
  /-- Art. 1496: "se tendrá por fallida." -/
  | fallida
  /-- Art. 1496: "se tendrá por no escrita." -/
  | noEscrita
  | pendiente
  deriving DecidableEq, Repr

/-- Art. 1496: "Si la condición suspensiva es o se hace imposible, se tendrá por
fallida." La resolutoria imposible o ilícita "se tendrá por no escrita." Art.
1498: lo mismo pasa a los quince años, salvo que la muerte de una persona sea
elemento de la condición. -/
def efecto (c : Clase) (imposibleOIlicita : Bool) (mesesSinCumplirse : Nat) (incluyeMuerte : Bool) :
    Efecto :=
  if imposibleOIlicita || (decide (180 ≤ mesesSinCumplirse) && !incluyeMuerte) then
    match c with
    | .suspensiva => .fallida
    | .resolutoria => .noEscrita
  else .pendiente

example : efecto .suspensiva false 180 false = .fallida := by decide
example : efecto .resolutoria false 180 false = .noEscrita := by decide
example : efecto .suspensiva false 180 true = .pendiente := by decide

/-! ## Arts. 1501 y 1502: pendiente la condición -/

/-- Art. 1501: "Todo lo que se hubiere pagado antes de efectuarse la condición
suspensiva, podrá repetirse mientras no se hubiere cumplido." -/
def repetible (pagado : Nat) (condicionCumplida : Bool) : Nat :=
  if condicionCumplida then 0 else pagado

/-- Art. 1502: "Si antes del cumplimiento de la condición la cosa prometida
perece sin culpa del deudor, se extingue la obligación; y si por culpa del
deudor, éste se halla obligado a pagar el precio, y a la indemnización de
perjuicios." -/
def debeSiPerece (culpa : Bool) (precio perjuicios : Nat) : Nat :=
  if culpa then precio + perjuicios else 0

theorem como_la_perdida_del_cuerpo_cierto (c : Bool) (p j m : Nat) :
    debeSiPerece c p j =
      Extincion.debeTrasLaPerdida (if c then .culpaOMora else .sinCulpaNiMora) p j m := by
  cases c <;> rfl

/-! ## Art. 1505: condición resolutoria tácita -/

/-- Lo que puede pedir el contratante cumplido. -/
inductive Pedido where
  | resolucion
  | cumplimiento
  deriving DecidableEq, Repr

/-- Art. 1505: "En los contratos bilaterales va envuelta la condición resolutoria
de no cumplirse por uno de los contratantes lo pactado." "Pero, en tal caso,
podrá el otro contratante pedir, a su arbitrio, o la resolución o el
cumplimiento del contrato, con indemnización de perjuicios." Puede pedir lo
elegido si el contrato es bilateral y el otro no cumplió; los perjuicios van en
ambos casos. -/
def puedePedir (bilateral otroIncumplio : Bool) (_p : Pedido) : Bool := bilateral && otroIncumplio

end LeyesEcuador.CodigoCivil.Condiciones
