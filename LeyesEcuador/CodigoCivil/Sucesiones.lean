import LeyesEcuador.CodigoCivil.Parentesco

/-!
# Sucesión intestada y asignaciones forzosas (Código Civil, Arts. 1017, 1019, 1023, 1025, 1028, 1029, 1030, 1031, 1032, 1033, 1194, 1199, 1201, 1205, 1207, 1209 y 1212)

Autor: Daniel Sánchez

> Son llamados a la sucesión intestada los hijos del difunto, sus
> ascendientes, sus padres, sus hermanos, el cónyuge sobreviviente y el Estado.

Los montos están en centavos y cada división se redondea hacia abajo (I-01).
El acervo es el líquido del Art. 1001, ya descontada la porción conyugal, o el
acervo imaginario de los Arts. 1208 y 1209 cuando se calculan las cuartas.

Lean prueba, entre otras cosas, que con uno, dos o tres sobrinos el Estado
recibe lo mismo que cada sobrino (Art. 1032), que un hermano carnal recibe el
doble que un medio hermano (Art. 1031) y que las cuartas del Art. 1207 nunca
reparten más que el acervo.
-/

namespace LeyesEcuador.CodigoCivil

/-! ## Arts. 1017 y 1019: indignidad -/

/-- Art. 1017: "La indignidad se purga en cinco años de posesión de la herencia
o legado." Art. 1019: el heredero del indigno la recibe "con el mismo vicio de
indignidad de éste, por todo el tiempo que falte para completar los cinco
años." Meses de posesión del indigno y de sus herederos (I-1505). -/
def indignidadPurgada (mesesDelIndigno mesesDeSusHerederos : Nat) : Bool :=
  decide (60 ≤ mesesDelIndigno + mesesDeSusHerederos)

/-- Lo que le falta al heredero del indigno para purgar la indignidad. -/
def mesesQueFaltan (mesesDelIndigno : Nat) : Nat := 60 - mesesDelIndigno

theorem purgada_iff_completa (a b : Nat) :
    indignidadPurgada a b = true ↔ mesesQueFaltan a ≤ b := by
  simp only [indignidadPurgada, mesesQueFaltan, decide_eq_true_eq]
  omega

example : indignidadPurgada 36 24 = true ∧ indignidadPurgada 36 23 = false := by decide

/-! ## Arts. 1023 y 1028 a 1033: órdenes de la sucesión intestada -/

/-- Quiénes sobreviven al difunto. Art. 1025: "Los que suceden por
representación heredan en todos los casos por estirpes". Los hijos se cuentan
por estirpes: un hijo muerto con descendencia cuenta como uno. -/
structure Sobrevivientes where
  hijos : Nat := 0
  ascendientesDeGradoMasProximo : Nat := 0
  conyuge : Bool := false
  hermanosCarnales : Nat := 0
  mediosHermanos : Nat := 0
  deriving Repr

/-- Los órdenes de la sucesión intestada. -/
inductive Orden where
  /-- Art. 1028: "Los hijos excluyen a los demás herederos, sin perjuicio de la
  porción conyugal." -/
  | hijos
  /-- Art. 1030: ascendientes y cónyuge. -/
  | ascendientesYConyuge
  /-- Art. 1031: hermanos. -/
  | hermanos
  /-- Art. 1033: "A falta de todos los herederos abintestato designados en los
  artículos precedentes, sucederá el Estado." -/
  | estado
  deriving Repr, DecidableEq

/-- El orden que hereda. -/
def orden (s : Sobrevivientes) : Orden :=
  if 0 < s.hijos then .hijos
  else if 0 < s.ascendientesDeGradoMasProximo || s.conyuge then .ascendientesYConyuge
  else if 0 < s.hermanosCarnales + s.mediosHermanos then .hermanos
  else .estado

/-- Lo que recibe cada heredero. -/
structure Reparto where
  porHijo : Nat := 0
  porAscendiente : Nat := 0
  conyuge : Nat := 0
  porHermanoCarnal : Nat := 0
  porMedioHermano : Nat := 0
  estado : Nat := 0
  deriving Repr, DecidableEq

/-- Art. 1029: "Si el difunto hubiere dejado más de un hijo, la herencia se
dividirá entre ellos, por partes iguales." Art. 1030: "La herencia se dividirá
en dos partes, una para los ascendientes y otra para el cónyuge." "No habiendo
padres o ascendientes, toda la herencia corresponderá al cónyuge." "No habiendo
cónyuge, toda la herencia corresponderá a los padres o ascendientes." Art.
1031, numeral 2: "cada uno de los primeros recibirá una cuota igual al doble de
la de cada uno de los segundos." -/
def reparto (s : Sobrevivientes) (acervo : Nat) : Reparto :=
  match orden s with
  | .hijos => { porHijo := acervo / s.hijos }
  | .ascendientesYConyuge =>
    if s.conyuge && 0 < s.ascendientesDeGradoMasProximo then
      { porAscendiente := acervo / 2 / s.ascendientesDeGradoMasProximo, conyuge := acervo / 2 }
    else if s.conyuge then { conyuge := acervo }
    else { porAscendiente := acervo / s.ascendientesDeGradoMasProximo }
  | .hermanos =>
    let partes := 2 * s.hermanosCarnales + s.mediosHermanos
    { porHermanoCarnal := 2 * (acervo / partes), porMedioHermano := acervo / partes }
  | .estado => { estado := acervo }

/-- Con hijos, el cónyuge no hereda abintestato; le queda la porción conyugal
(Art. 1028). -/
theorem hijos_excluyen (s : Sobrevivientes) (a : Nat) (h : 0 < s.hijos) :
    (reparto s a).conyuge = 0 ∧ (reparto s a).porAscendiente = 0 ∧
      (reparto s a).porHermanoCarnal = 0 ∧ (reparto s a).estado = 0 := by
  simp [reparto, orden, h]

/-- Lo que reciben los hijos no pasa del acervo. -/
theorem hijos_no_reparten_mas (s : Sobrevivientes) (a : Nat) (h : 0 < s.hijos) :
    s.hijos * (reparto s a).porHijo ≤ a := by
  simp only [reparto, orden, h, ↓reduceIte]
  exact Nat.mul_div_le a s.hijos

/-- Art. 1031: el hermano carnal recibe el doble que el medio hermano. -/
theorem carnal_doble (s : Sobrevivientes) (a : Nat) (h : orden s = .hermanos) :
    (reparto s a).porHermanoCarnal = 2 * (reparto s a).porMedioHermano := by
  simp [reparto, h]

/-- Lo que reciben los hermanos no pasa del acervo. -/
theorem hermanos_no_reparten_mas (s : Sobrevivientes) (a : Nat) (h : orden s = .hermanos) :
    s.hermanosCarnales * (reparto s a).porHermanoCarnal +
      s.mediosHermanos * (reparto s a).porMedioHermano ≤ a := by
  simp only [reparto, h]
  have := Nat.mul_div_le a (2 * s.hermanosCarnales + s.mediosHermanos)
  rw [← Nat.mul_assoc, Nat.mul_comm s.hermanosCarnales 2, ← Nat.add_mul]
  exact this

/-- Un hijo y un nieto que representa a otro hijo: dos estirpes, mitad para
cada una. -/
example : reparto { hijos := 2, conyuge := true } (usd 100000) = { porHijo := usd 50000 } := by
  decide

/-- Sin hijos: la mitad para el cónyuge y la otra mitad, por partes iguales,
para los dos padres. -/
example : reparto { ascendientesDeGradoMasProximo := 2, conyuge := true } (usd 100000) =
    { porAscendiente := usd 25000, conyuge := usd 50000 } := by decide

/-- Dos hermanos carnales y un medio hermano: cinco partes, dos para cada
carnal y una para el medio hermano. -/
example : reparto { hermanosCarnales := 2, mediosHermanos := 1 } (usd 100000) =
    { porHermanoCarnal := usd 40000, porMedioHermano := usd 20000 } := by decide

example : orden {} = .estado := by decide

/-! ## Art. 1032: el Estado en concurrencia con sobrinos -/

/-- Art. 1032: "La cuota del Estado será la mitad de esa porción, si hubiere un
solo sobrino; un tercio, si hubiere dos; y un cuarto, si hubiere tres o más." -/
def cuotaDelEstado (porcionDeLosSobrinos sobrinos : Nat) : Nat :=
  if sobrinos = 0 then 0
  else if sobrinos = 1 then porcionDeLosSobrinos / 2
  else if sobrinos = 2 then porcionDeLosSobrinos / 3
  else porcionDeLosSobrinos / 4

/-- Art. 1032: "hecha esta deducción el resto constituirá un nuevo acervo
divisible entre los sobrinos, de acuerdo con las reglas generales." Partes
iguales entre los sobrinos (I-1512). -/
def cuotaDeCadaSobrino (porcion sobrinos : Nat) : Nat :=
  (porcion - cuotaDelEstado porcion sobrinos) / sobrinos

/-- Con uno, dos o tres sobrinos, el Estado recibe lo mismo que cada sobrino. Se
prueba con una porción divisible entre 12. -/
theorem estado_como_un_sobrino (k : Nat) :
    cuotaDeCadaSobrino (12 * k) 1 = cuotaDelEstado (12 * k) 1 ∧
      cuotaDeCadaSobrino (12 * k) 2 = cuotaDelEstado (12 * k) 2 ∧
      cuotaDeCadaSobrino (12 * k) 3 = cuotaDelEstado (12 * k) 3 := by
  simp only [cuotaDeCadaSobrino, cuotaDelEstado]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega

/-- Con cuatro o más sobrinos, cada uno recibe menos que el Estado. -/
theorem con_cuatro_sobrinos_menos_que_el_estado (k n : Nat) (hk : 0 < k) (hn : 4 ≤ n) :
    cuotaDeCadaSobrino (12 * k) n < cuotaDelEstado (12 * k) n := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  simp only [cuotaDeCadaSobrino, cuotaDelEstado, h0, h1, h2, ite_false]
  have h3 : 12 * k / 4 = 3 * k := by omega
  rw [h3, Nat.div_lt_iff_lt_mul (by omega)]
  have : 3 * k * 4 ≤ 3 * k * n := Nat.mul_le_mul_left _ hn
  omega

/-- Más sobrinos nunca dan al Estado una cuota mayor. -/
theorem cuota_estado_decrece (p : Nat) {n m : Nat} (hn : 0 < n) (h : n ≤ m) :
    cuotaDelEstado p m ≤ cuotaDelEstado p n := by
  simp only [cuotaDelEstado]
  repeat' split
  all_goals omega

example : cuotaDeCadaSobrino (usd 120000) 4 < cuotaDelEstado (usd 120000) 4 := by decide

/-! ## Arts. 1194 y 1201: asignaciones forzosas y porción conyugal -/

/-- Art. 1194: "Asignaciones forzosas son: 1. La porción conyugal; 2. Las
legítimas; y, 3. La cuarta de mejoras, en las sucesiones de los
descendientes." -/
inductive AsignacionForzosa where
  | porcionConyugal
  | legitimas
  | cuartaDeMejoras
  deriving Repr, DecidableEq

/-- Las asignaciones forzosas de una sucesión. -/
def asignacionesForzosas (hayDescendientes : Bool) : List AsignacionForzosa :=
  [.porcionConyugal, .legitimas] ++ (if hayDescendientes then [.cuartaDeMejoras] else [])

/-- Art. 1201: "La porción conyugal es la cuarta parte de los bienes de la
persona difunta, en todos los órdenes de sucesión." Art. 1199: si el cónyuge
"tuviere bienes, pero no de tanto valor como la porción conyugal, sólo tendrá
derecho al complemento", y se imputa a la porción lo que reciba "a cualquier
otro título en la sucesión del difunto". Si carece de lo necesario llega como
dato (Art. 1196). -/
def porcionConyugal (bienesDelDifunto bienesDelConyuge recibeAOtroTitulo : Nat)
    (careceDeLoNecesario : Bool) : Nat :=
  if careceDeLoNecesario then bienesDelDifunto / 4 - (bienesDelConyuge + recibeAOtroTitulo)
  else 0

/-- La porción conyugal nunca pasa de la cuarta parte. -/
theorem porcion_conyugal_tope (b c r : Nat) (k : Bool) : porcionConyugal b c r k ≤ b / 4 := by
  simp only [porcionConyugal]
  split <;> omega

/-- En el segundo orden el cónyuge hereda la mitad; como esa mitad se imputa a
la porción conyugal, no le queda complemento que pedir. -/
theorem segundo_orden_sin_porcion (b c : Nat) (k : Bool) :
    porcionConyugal b c (b / 2) k = 0 := by
  simp only [porcionConyugal]
  split <;> omega

/-! ## Arts. 1205, 1207, 1209 y 1212: legítimas, mejoras y libre disposición -/

/-- Art. 1205: "Son legitimarios: 1. Los hijos; y, 2. Los padres." -/
inductive Legitimario where
  | hijo
  | padre
  deriving Repr, DecidableEq

/-- Art. 1207: "La mitad de los bienes, previas las deducciones y agregaciones
indicadas en el Art. 1001 y las que enseguida se expresan, se dividirá por
cabezas o estirpes entre los respectivos legitimarios". -/
def mitadLegitimaria (acervo : Nat) : Nat := acervo / 2

/-- Art. 1207: "Lo que cupiere a cada uno en esa división será su legítima
rigorosa." -/
def legitimaRigorosa (acervo cabezasOEstirpes : Nat) : Nat :=
  mitadLegitimaria acervo / cabezasOEstirpes

/-- Art. 1207: habiendo descendientes, "una cuarta, para las mejoras con que el
difunto haya querido favorecer a uno o más de sus descendientes, sean o no
legitimarios". -/
def cuartaDeMejoras (acervo : Nat) (hayDescendientes : Bool) : Nat :=
  if hayDescendientes then acervo / 4 else 0

/-- Art. 1207: "No habiendo descendientes con derecho de suceder, la mitad
restante es la porción de bienes de que el difunto ha podido disponer a su
arbitrio." Habiéndolos, "otra cuarta, de que ha podido disponer a su
arbitrio." -/
def libreDisposicion (acervo : Nat) (hayDescendientes : Bool) : Nat :=
  if hayDescendientes then acervo / 4 else acervo - mitadLegitimaria acervo

/-- Las tres partes nunca suman más que el acervo. -/
theorem cuartas_no_exceden (a : Nat) (d : Bool) :
    mitadLegitimaria a + cuartaDeMejoras a d + libreDisposicion a d ≤ a := by
  simp only [mitadLegitimaria, cuartaDeMejoras, libreDisposicion]
  cases d <;> simp <;> omega

/-- Con un acervo divisible entre cuatro, las tres partes lo agotan. -/
theorem cuartas_exactas (k : Nat) (d : Bool) :
    mitadLegitimaria (4 * k) + cuartaDeMejoras (4 * k) d + libreDisposicion (4 * k) d = 4 * k := by
  simp only [mitadLegitimaria, cuartaDeMejoras, libreDisposicion]
  cases d <;> simp <;> omega

/-- Sin descendientes se puede disponer libremente de más. -/
theorem sin_descendientes_mas_libre (a : Nat) : libreDisposicion a true ≤ libreDisposicion a false := by
  simp only [libreDisposicion, mitadLegitimaria]
  simp
  omega

/-- Acervo imaginario de US$ 400.000 y tres hijos: legítima rigorosa de
US$ 66.666,66 cada uno, cuarta de mejoras y de libre disposición de
US$ 100.000. -/
example : legitimaRigorosa (usd 400000) 3 = 6666666 ∧ cuartaDeMejoras (usd 400000) true = usd 100000 ∧
    libreDisposicion (usd 400000) true = usd 100000 := by decide

/-- Sin hijos, con los dos padres vivos: legítima de US$ 100.000 para cada uno
y US$ 200.000 de libre disposición. -/
example : legitimaRigorosa (usd 400000) 2 = usd 100000 ∧ libreDisposicion (usd 400000) false = usd 200000 := by
  decide

/-- Art. 1209: si las donaciones a extraños "excediere a la cuarta parte de la
suma formada por este valor y el del acervo imaginario, tendrán derecho los
legitimarios para que este exceso se agregue también imaginariamente al
acervo". -/
def excesoDeDonaciones (donacionesAExtranos acervoImaginario : Nat) : Nat :=
  donacionesAExtranos - (donacionesAExtranos + acervoImaginario) / 4

/-- Donaciones que no pasan de la cuarta parte no se agregan. -/
theorem sin_exceso (d a : Nat) (h : 4 * d ≤ d + a) : excesoDeDonaciones d a = 0 := by
  simp only [excesoDeDonaciones]
  omega

/-- Donaciones por US$ 300.000 con un acervo de US$ 500.000: la cuarta parte de
US$ 800.000 es US$ 200.000 y el exceso, US$ 100.000. -/
example : excesoDeDonaciones (usd 300000) (usd 500000) = usd 100000 := by decide

/-- Art. 1212: "Si la suma de lo que se ha dado en razón de legítimas no
alcanzare a la mitad del acervo imaginario, el déficit se sacará de los bienes,
con preferencia a cualquiera otra inversión." -/
def deficitDeLegitimas (dadoEnRazonDeLegitimas acervoImaginario : Nat) : Nat :=
  mitadLegitimaria acervoImaginario - dadoEnRazonDeLegitimas

/-- Con el déficit, lo dado alcanza la mitad legitimaria. -/
theorem deficit_completa (d a : Nat) (h : d ≤ mitadLegitimaria a) :
    d + deficitDeLegitimas d a = mitadLegitimaria a := by
  simp only [deficitDeLegitimas]
  omega

end LeyesEcuador.CodigoCivil
