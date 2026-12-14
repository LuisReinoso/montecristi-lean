import LeyesEcuador.Constitucion.Elecciones

/-!
# Quién gana y cómo se reparten los escaños (Código de la Democracia, Arts. 89, 120, 121, 153 a 155, 159 y 161 a 165)

Autor: Daniel Sánchez

Las elecciones unipersonales las gana quien tiene más votos, salvo la del
binomio presidencial, que repite la regla de segunda vuelta del Art. 143 de la
Constitución. En las pluripersonales el voto es por lista cerrada y los escaños
se reparten con el método de divisores 1, 2, 3, 4 del Art. 164 (el que se
conoce como D'Hondt). El literal b del Art. 164 lo sustituyó la reforma del
R.O.-2S. 88, 24-VII-2025.

En un empate de cocientes el modelo da el escaño a la lista que aparece primero
(I-1005); el Art. 165 resuelve el empate del último escaño por el sexo de los
candidatos y por sorteo, y se modela aparte.
-/

namespace LeyesEcuador.CodigoDemocracia

open Constitucion

/-! ## Arts. 89 y 161: binomio presidencial -/

/-- Art. 161: "El binomio será elegido por la mayoría absoluta de votos
válidos emitidos o si el binomio que consiguió el primer lugar obtiene al menos
el cuarenta por ciento de los votos válidos y una diferencia mayor a diez
puntos porcentuales sobre la votación lograda por el binomio ubicado en el
segundo lugar."

Art. 161: "Se entenderá por mayoría absoluta la mitad más un voto de los
sufragios válidos emitidos." Se lee como más de la mitad, igual que la mitad
más uno de los Arts. 442 y 444 de la Constitución (I-17). -/
def ganaEnPrimeraVuelta (v : PrimeraVuelta) : Bool :=
  mayoriaAbsoluta v.primero v.validos || ganaConCuarenta v

/-- El Art. 161 es la misma regla que el Art. 143 de la Constitución. -/
theorem art161_es_art143 (v : PrimeraVuelta) :
    ganaEnPrimeraVuelta v = sinSegundaVuelta v := rfl

/-- Art. 89: "No será necesaria la segunda votación si el binomio que consiguió
el primer lugar obtiene al menos el cuarenta por ciento de los votos válidos y
una diferencia mayor de diez puntos porcentuales sobre la votación lograda por
el binomio ubicado en el segundo lugar." El Art. 89 repite la regla con las
mismas palabras que el Art. 143 de la Constitución. -/
theorem art89_es_art161 (v : PrimeraVuelta) :
    (mayoriaAbsoluta v.primero v.validos || ganaConCuarenta v) = ganaEnPrimeraVuelta v := rfl

/-- Art. 161: "se realizará una segunda vuelta electoral dentro de los
siguientes cuarenta y cinco días contados desde la proclamación de resultados".
Día límite, contado desde el día de la proclamación. -/
def diaLimiteSegundaVuelta (diaProclamacion : Nat) : Nat := diaProclamacion + 45

/-- En la segunda vuelta "participarán los dos binomios más votados en la
primera vuelta" (Art. 161). Con dos binomios gana quien tiene más votos. -/
def ganaSegundaVuelta (votosA votosB : Nat) : Bool := votosB < votosA

/-- En la segunda vuelta los votos de los dos binomios son todos los válidos, así
que ganar es tener mayoría absoluta. -/
theorem segunda_vuelta_es_mayoria (a b : Nat) :
    ganaSegundaVuelta a b = mayoriaAbsoluta a (a + b) := by
  simp only [ganaSegundaVuelta, mayoriaAbsoluta]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- Con 45 % contra 34 % de los válidos no hay segunda vuelta: pasa del 40 % y
la diferencia es de once puntos. -/
example : ganaEnPrimeraVuelta ⟨450, 340, 1000⟩ = true := by decide

/-- Con 45 % contra 35 % sí la hay: diez puntos exactos no bastan. -/
example : ganaEnPrimeraVuelta ⟨450, 350, 1000⟩ = false := by decide

/-! ## Arts. 121, 153, 154, 155, 159, 162 y 163: elecciones de una sola persona -/

/-- Arts. 153, 154 y 155: se proclama electo a quien "hubiere alcanzado el
mayor número de votos". Art. 162: "se proclamará ganador al candidato o
candidata que hubiese obtenido el mayor número de votos". Art. 163: "se
proclamará ganadores a quienes hubiesen obtenido el mayor número de votos".
Art. 121: "Cuando en una circunscripción deba elegirse una sola concejala o
concejal, el ganador será quien obtenga la más alta votación." Art. 159:
"Cuando en una circunscripción debe elegirse una sola consejera o consejero
regional, concejala o concejal, se proclamará ganador a quien obtenga la más
alta votación."

Gana la candidatura `i` si nadie tiene más votos. Los empates no los
resuelven estos artículos. -/
def ganaPorMayoriaSimple (votos : List Nat) (i : Nat) : Bool :=
  i < votos.length && votos.all (· ≤ votos.getD i 0)

/-- Una alcaldía se gana con el 30 % si nadie tiene más: no hay segunda vuelta. -/
example : ganaPorMayoriaSimple [300, 290, 250, 160] 0 = true := by decide

example : ganaPorMayoriaSimple [300, 290, 250, 160] 1 = false := by decide

/-! ## Arts. 120 y 164: listas cerradas y método de divisores -/

/-- `a` votos con `b` escaños ya asignados tienen un cociente siguiente mayor
que `c` votos con `d` escaños: `a / (b + 1) > c / (d + 1)`, comparado en cruz
para no redondear. -/
def cocienteMayor (a b c d : Nat) : Bool := c * (b + 1) < a * (d + 1)

/-- Posición de la lista con el mayor cociente siguiente. Cada par es (votos,
escaños ya asignados). En empate gana la primera (I-1005). -/
def mejorLista : List (Nat × Nat) → Nat
  | [] => 0
  | p :: r =>
    if r.isEmpty then 0
    else
      let i := mejorLista r
      let q := r.getD i (0, 0)
      if cocienteMayor q.1 q.2 p.1 p.2 then i + 1 else 0

theorem mejorLista_lt (l : List (Nat × Nat)) (h : l ≠ []) : mejorLista l < l.length := by
  induction l with
  | nil => exact absurd rfl h
  | cons p r ih =>
    simp only [mejorLista, List.length_cons]
    split
    · omega
    · rename_i hr
      have : r ≠ [] := by
        intro e
        simp [e] at hr
      have := ih this
      split <;> omega

/-- Suma un escaño a la lista en la posición `i`. -/
def sumarEscano : List Nat → Nat → List Nat
  | [], _ => []
  | x :: r, 0 => (x + 1) :: r
  | x :: r, i + 1 => x :: sumarEscano r i

theorem length_sumarEscano (l : List Nat) (i : Nat) : (sumarEscano l i).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons x r ih => cases i <;> simp [sumarEscano, ih]

theorem sum_sumarEscano (l : List Nat) (i : Nat) (h : i < l.length) :
    (sumarEscano l i).sum = l.sum + 1 := by
  induction l generalizing i with
  | nil => simp at h
  | cons x r ih =>
    cases i with
    | zero => simp [sumarEscano]; omega
    | succ i =>
      simp only [List.length_cons] at h
      simp [sumarEscano, ih i (by omega)]
      omega

theorem getD_sumarEscano_ge (l : List Nat) (i j : Nat) :
    l.getD j 0 ≤ (sumarEscano l i).getD j 0 := by
  induction l generalizing i j with
  | nil => simp [sumarEscano]
  | cons x r ih =>
    cases i <;> cases j <;>
      simp only [sumarEscano, List.getD_cons_zero, List.getD_cons_succ, Nat.le_refl,
        Nat.le_succ, ih]

/-- Art. 164:

> b) La votación total de cada lista se dividirá para la serie de números 1, 2,
> 3, 4, y así sucesivamente en la proporción aritmética de la serie, hasta
> obtener tantos cocientes como número de escaños a asignarse;
> c) Los cocientes obtenidos se ordenan de mayor a menor y, de acuerdo a los
> más altos cocientes, se asignarán a cada lista los escaños que les
> correspondan

Se asigna un escaño por vez a la lista con el mayor cociente siguiente: es lo
mismo que ordenar todos los cocientes y tomar los más altos. -/
def escanosPorLista (votos : List Nat) : Nat → List Nat
  | 0 => votos.map fun _ => 0
  | n + 1 =>
    let e := escanosPorLista votos n
    sumarEscano e (mejorLista (votos.zip e))

theorem length_escanosPorLista (votos : List Nat) (n : Nat) :
    (escanosPorLista votos n).length = votos.length := by
  induction n with
  | zero => simp [escanosPorLista]
  | succ n ih => simp [escanosPorLista, length_sumarEscano, ih]

/-- Se asignan todos los escaños, ni uno más ni uno menos. -/
theorem escanos_completos (votos : List Nat) (h : votos ≠ []) (n : Nat) :
    (escanosPorLista votos n).sum = n := by
  induction n with
  | zero =>
    simp only [escanosPorLista]
    clear h
    induction votos with
    | nil => rfl
    | cons x r ih => simp only [List.map_cons, List.sum_cons, ih]
  | succ n ih =>
    simp only [escanosPorLista]
    have hl := length_escanosPorLista votos n
    have hz : votos.zip (escanosPorLista votos n) ≠ [] := by
      intro e
      have := congrArg List.length e
      simp only [List.length_zip, hl, Nat.min_self, List.length_nil] at this
      exact h (List.eq_nil_of_length_eq_zero this)
    have hlt := mejorLista_lt _ hz
    simp only [List.length_zip, hl, Nat.min_self] at hlt
    rw [sum_sumarEscano _ _ (by omega), ih]

/-- Repartir un escaño más nunca le quita escaños a una lista. -/
theorem mas_escanos_ninguna_pierde (votos : List Nat) (n j : Nat) :
    (escanosPorLista votos n).getD j 0 ≤ (escanosPorLista votos (n + 1)).getD j 0 :=
  getD_sumarEscano_ge _ _ _

/-- Una sola lista se lleva todos los escaños. -/
theorem lista_unica (v n : Nat) : escanosPorLista [v] n = [n] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [escanosPorLista, ih, mejorLista, sumarEscano]

/-- Cinco listas con 340, 280, 160, 60 y 15 mil votos se reparten siete
escaños: 3, 3, 1, 0 y 0. Los siete cocientes más altos son 340, 280, 170,
160, 140, 113,3 y 93,3 mil. -/
example : escanosPorLista [340000, 280000, 160000, 60000, 15000] 7 = [3, 3, 1, 0, 0] := by
  decide

/-- Una lista con más de la mitad de los votos se lleva más de la mitad de los
escaños en este ejemplo: 51 % de los votos da 3 de 5. -/
example : escanosPorLista [51, 30, 19] 5 = [3, 1, 1] := by decide

/-- Con votos iguales, el empate de cocientes lo gana la lista que aparece
primero (I-1005). -/
example : escanosPorLista [100, 100] 3 = [2, 1] := by decide

/-- Art. 164: "d) La asignación de los escaños de la lista corresponderá a los
candidatos en estricto orden de posición en la lista." Art. 120: "el voto será
en lista cerradas y bloqueadas". Electos de una lista que obtuvo `k`
escaños. -/
def electosDeLista {α : Type} (lista : List α) (k : Nat) : List α := lista.take k

/-- Nadie de más abajo en la lista entra antes que alguien de más arriba: los
electos son siempre un prefijo de la lista. -/
theorem electos_son_prefijo {α : Type} (lista : List α) (k : Nat) :
    electosDeLista lista k <+: lista := List.take_prefix k lista

/-! ## Art. 165: empate en el último escaño -/

/-- Lo que decide el Art. 165 en un empate por el último escaño. -/
inductive Desempate where
  | candidata
  | sorteo
  deriving Repr, DecidableEq

/-- Art. 165: "en caso de tratarse el empate entre candidatos del mismo sexo se
procederá a sorteo y se adjudicará al ganador o ganadora; en caso de empate
entre candidatos de diferente sexo, la candidata tendrá preferencia en la
adjudicación". -/
def desempateUltimoEscano (a b : Sexo) : Desempate :=
  if a = b then .sorteo else .candidata

/-- Entre una mujer y un hombre, el escaño es de la mujer, sin importar el orden. -/
theorem empate_mixto_para_la_candidata (a b : Sexo) (h : a ≠ b) :
    desempateUltimoEscano a b = .candidata := by
  simp [desempateUltimoEscano, h]

theorem empate_mismo_sexo_sorteo (a : Sexo) : desempateUltimoEscano a a = .sorteo := by
  simp [desempateUltimoEscano]

end LeyesEcuador.CodigoDemocracia
