import LeyesEcuador.CodigoCivil.CivilPago
import LeyesEcuador.CodigoCivil.CivilObligaciones

/-!
# Fianza y prenda (Código Civil, Arts. 2238 a 2308)

Autor: Daniel Sánchez

> El fiador no puede obligarse a más de lo que debe el deudor principal, pero
> puede obligarse a menos.

Los montos están en centavos y se redondean hacia abajo (I-01). Los plazos de
años del Art. 2271 se cuentan en meses completos (I-1505).

Lean prueba que la fianza se reduce a la obligación principal (Arts. 2245 y
2246), que la división entre cofiadores es la de los deudores no solidarios del
Art. 1527 (Art. 2269), que lo que paga el fiador tras una excusión parcial nunca
pasa del saldo (Art. 2266) y que la imputación del producto de la prenda es la
del Art. 1611 (Art. 2304).
-/

namespace LeyesEcuador.CodigoCivil.Fianza

open LeyesEcuador.CodigoCivil

/-! ## Arts. 2245 y 2246: cuantía de la fianza -/

/-- Art. 2246: "La fianza que excede bajo cualquiera de los respectos indicados
en el inciso primero, deberá reducirse a los términos de la obligación
principal." -/
def fianzaReducida (afianzado principal : Nat) : Nat := min afianzado principal

theorem no_mas_que_el_principal (a p : Nat) : fianzaReducida a p ≤ p := Nat.min_le_right a p

theorem puede_ser_menos (a p : Nat) (h : a ≤ p) : fianzaReducida a p = a := Nat.min_eq_left h

/-! ## Arts. 2266, 2267 y 2269: beneficios de excusión y división -/

/-- Art. 2266: si la excusión produce solo pago parcial, el acreedor "no podrá
reconvenir al fiador sino por la parte no pagada." -/
def trasLaExcusion (deuda obtenido : Nat) : Nat := deuda - obtenido

/-- Art. 2267: "Si el acreedor es omiso o negligente en la excusión, y el deudor
cae entre tanto en insolvencia, no será responsable el fiador sino en lo que
exceda al valor de los bienes que para la excusión hubiere señalado." -/
def trasLaNegligencia (deuda valorSenalado : Nat) : Nat := deuda - valorSenalado

theorem excusion_no_aumenta (d o : Nat) : trasLaExcusion d o ≤ d := Nat.sub_le d o

/-- Art. 2269: "Si hubiere dos o más fiadores de una misma deuda, que no se
hayan obligado solidariamente al pago, se entenderá dividida la deuda entre
ellos, por partes iguales; y no podrá el acreedor exigir a ninguno sino la cuota
que le quepa." "La insolvencia de un fiador gravará a los otros". "El fiador que
inequívocamente haya limitado su responsabilidad a una cantidad o cuota
determinada, no será responsable sino por dicha cantidad o cuota." -/
def cuotaDelCofiador (deuda fiadoresSolventes : Nat) (limite : Option Nat) : Nat :=
  let cuota := deuda / fiadoresSolventes
  match limite with
  | none => cuota
  | some l => min cuota l

theorem cofiadores_como_deudores_simplemente_conjuntos (d n : Nat) :
    cuotaDelCofiador d n none = Obligaciones.exigibleAUnDeudor d n false := rfl

/-- Tres fiadores de US$ 9.000, uno insolvente: US$ 4.500 a cada uno de los otros. -/
example : cuotaDelCofiador (usd 9000) 2 none = usd 4500 := by decide

/-! ## Arts. 2271 y 2280: fiador frente al deudor y a los cofiadores -/

/-- Art. 2271, numeral 4: el fiador puede pedir el relevo "Si hubieren
transcurrido diez años desde el otorgamiento de la fianza, a menos que la
obligación principal se haya contraído por un tiempo determinado más largo, o
sea de las que no están sujetas a extinguirse en tiempo determinado". -/
def puedePedirRelevo (mesesDesdeLaFianza : Nat) (plazoPrincipalMasLargo sinTiempoDeterminado : Bool) :
    Bool :=
  decide (120 ≤ mesesDesdeLaFianza) && !plazoPrincipalMasLargo && !sinTiempoDeterminado

/-- Art. 2280: "El fiador que paga más de lo que proporcionalmente le corresponde,
es subrogado, por el exceso, en los derechos del acreedor contra los
cofiadores." -/
def excesoSubrogado (pagado deuda cofiadores : Nat) : Nat := pagado - deuda / cofiadores

example : excesoSubrogado (usd 9000) (usd 9000) 3 = usd 6000 := by decide

/-! ## Arts. 2302 y 2304: realización de la prenda -/

/-- Art. 2302: "Si el valor de la cosa empeñada no excediere de ochenta dólares
de los Estados Unidos de América, podrá el juez, a petición del acreedor,
adjudicársela por la tasación, sin que se proceda a subastarla." -/
def adjudicableSinSubasta (valor : Nat) : Bool := decide (valor ≤ usd 80)

/-- Art. 2304: "Si vendida o adjudicada la prenda no alcanzare su precio a cubrir
la totalidad de la deuda, se imputará primero a los costos e intereses". Se
imputa como el pago del Art. 1611, con los costos sumados a los intereses. -/
def imputarProducto (producto costosEIntereses capital : Nat) : Nat × Nat :=
  Pago.imputar producto costosEIntereses capital false

theorem producto_primero_a_intereses (p i k : Nat) (h : p ≤ i) : (imputarProducto p i k).2 = 0 :=
  Pago.primero_los_intereses p i k h

/-- Art. 2303: el acreedor puede retener la prenda por otros créditos si
reúnen los requisitos. Numeral 1: "Que sean ciertos y líquidos"; numeral 2:
"Que se hayan contraído después que la obligación para la cual se ha
constituido la prenda; y,"; numeral 3: "Que se hayan hecho exigibles antes del
pago de la obligación anterior." -/
def puedeRetener (ciertosYLiquidos posteriores exigiblesAntesDelPago : Bool) : Bool :=
  ciertosYLiquidos && posteriores && exigiblesAntesDelPago

end LeyesEcuador.CodigoCivil.Fianza
