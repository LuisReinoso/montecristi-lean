import LeyesEcuador.CodigoCivil.Personas

/-!
# Prueba del estado civil y alimentos (Código Civil, Arts. 340 a 370)

Autor: Daniel Sánchez

> Art. 340: "Para que la posesión notoria del estado civil se reciba como
> prueba de tal estado, deberá haber durado diez años continuos."

Los montos están en centavos y cada división se redondea hacia abajo (I-01).
Los plazos de años se cuentan en meses completos (I-1505).

Lean prueba, entre otras cosas, que el orden de los títulos de alimentos del
Art. 354 pone siempre al cónyuge antes que a los hermanos, que los alimentos
nunca pasan de lo que le falta al alimentario (Art. 358) y que la edad media
del Art. 342 queda entre las dos edades compatibles.
-/

namespace LeyesEcuador.CodigoCivil.Alimentos

open LeyesEcuador.CodigoCivil

/-! ## Arts. 340, 342 y 347: prueba del estado civil -/

/-- Art. 340: la posesión notoria prueba el estado civil si ha "durado diez
años continuos." Meses continuos. -/
def posesionNotoriaPrueba (mesesContinuos : Nat) : Bool := decide (120 ≤ mesesContinuos)

/-- Art. 342: si no hay documentos, "se le atribuirá una edad media entre la
mayor y la menor que parecieren compatibles con el desarrollo y aspecto físico
del individuo." En años cumplidos, redondeada hacia abajo. -/
def edadMedia (menor mayor : Nat) : Nat := (menor + mayor) / 2

theorem edad_media_entre (a b : Nat) (h : a ≤ b) : a ≤ edadMedia a b ∧ edadMedia a b ≤ b := by
  simp only [edadMedia]
  omega

/-- Art. 347: "La prueba de colusión en el juicio no es admisible sino dentro
de los cinco años subsiguientes a la sentencia." -/
def colusionAdmisible (mesesDesdeLaSentencia : Nat) : Bool := decide (mesesDesdeLaSentencia < 60)

/-! ## Arts. 349, 352 y 354: quiénes reciben alimentos y de qué clase -/

/-- Art. 349: "Se deben alimentos: 1. Al cónyuge; 2. A los hijos; 3. A los
descendientes; 4. A los padres; 5. A los ascendientes; 6. A los hermanos; y, 7.
Al que hizo una donación cuantiosa, si no hubiere sido rescindida o
revocada." -/
inductive Titulo where
  | conyuge
  | hijo
  | descendiente
  | padre
  | ascendiente
  | hermano
  | donante
  deriving Repr, DecidableEq

/-- Injuria del alimentario contra quien le debe alimentos (Art. 352). -/
inductive Injuria where
  | ninguna
  | graveNoCalumniosa
  | calumniosa
  deriving Repr, DecidableEq

/-- Art. 352: "Se deben alimentos congruos a las personas designadas en los
cuatro primeros numerales y en el último del Art. 349". A los demás, los
necesarios. También se limitan a lo necesario "en los casos en que el alimentario se
haya hecho culpado de injuria no calumniosa grave contra la persona que le debía
alimentos." -/
def congruos (t : Titulo) (i : Injuria) : Bool :=
  i == .ninguna && match t with
    | .ascendiente | .hermano => false
    | _ => true

/-- Art. 354: se prefiere "en primer lugar, al que tenga según los numerales
1. y 7.;" "En segundo lugar, al que tenga según los numerales 4. y 5.;" "En
tercer lugar, el de los numerales 2. y 3." "El del numeral 6. no tendrá lugar
sino a falta de todos los demás." Rango: menor es preferido. -/
def rango : Titulo → Nat
  | .conyuge | .donante => 1
  | .padre | .ascendiente => 2
  | .hijo | .descendiente => 3
  | .hermano => 4

/-- El título de hermano es siempre el último. -/
theorem hermano_ultimo (t : Titulo) : rango t ≤ rango .hermano := by
  cases t <;> decide

/-- El título que se usa entre varios: el de menor rango. -/
def tituloPreferido (ts : List Titulo) : Option Titulo :=
  ts.foldl (fun acc t => match acc with
    | none => some t
    | some a => if rango t < rango a then some t else some a) none

example : tituloPreferido [.hermano, .hijo, .padre] = some .padre := by decide

/-! ## Arts. 351, 358, 359 y 360: cuantía y duración -/

/-- Art. 351: los alimentos "comprenden la obligación de proporcionar al
alimentario menor de dieciocho años, cuando menos, la enseñanza primaria." -/
def incluyeEnsenanzaPrimaria (edad : Nat) : Bool := esMenorDeEdad edad

/-- Art. 358: los alimentos "no se deben sino en la parte en que los medios de
subsistencia del alimentario no le alcancen para subsistir de un modo
correspondiente a su posición social, o para sustentar la vida." Lo que se
debe, con la necesidad (congrua o necesaria) y los medios propios. -/
def alimentosDebidos (necesidad mediosPropios : Nat) : Nat := necesidad - mediosPropios

/-- Los alimentos completan la necesidad, sin pasarse. -/
theorem no_mas_de_lo_que_falta {n m : Nat} (h : m ≤ n) : alimentosDebidos n m + m = n := by
  simp only [alimentosDebidos]
  omega

theorem con_medios_suficientes_no_se_deben {n m : Nat} (h : n ≤ m) : alimentosDebidos n m = 0 := by
  simp only [alimentosDebidos]
  omega

/-- Art. 359: "Los alimentos se deben desde la primera demanda, y se pagarán por
mesadas anticipadas." Mesadas debidas tras `m` meses completos desde la
demanda: la del mes en curso se paga por adelantado (I-1522). -/
def mesadasExigibles (mesesDesdeLaDemanda : Nat) : Nat := mesesDesdeLaDemanda + 1

/-- Art. 360: "ningún varón de aquellos a quienes sólo se deben alimentos
necesarios, podrá pedirlos después que haya cumplido dieciocho años, salvo
que por algún impedimento corporal o mental, se haya inhabilitado para
subsistir de su trabajo". El modelo aplica el texto; su compatibilidad con la
igualdad de la Constitución queda fuera del modelo (I-1521). Art. 352: "En caso de
injuria calumniosa cesará enteramente la obligación de prestar alimentos." -/
def puedePedirAlimentos (t : Titulo) (i : Injuria) (varon : Bool) (edad : Nat)
    (inhabilitado : Bool) : Bool :=
  i != .calumniosa && (congruos t i || !varon || esMenorDeEdad edad || inhabilitado)

example : puedePedirAlimentos .hijo .ninguna true 30 false = true ∧
    puedePedirAlimentos .hijo .graveNoCalumniosa true 30 false = false ∧
    puedePedirAlimentos .hijo .calumniosa true 10 false = false := by decide

/-! ## Art. 370: tutela -/

/-- Art. 370: "Están sujetos a tutela los menores." Art. 367: si no están bajo
potestad de padre o madre. -/
def sujetoATutela (edad : Nat) (bajoPatriaPotestad : Bool) : Bool :=
  esMenorDeEdad edad && !bajoPatriaPotestad

end LeyesEcuador.CodigoCivil.Alimentos
