import LeyesEcuador.Constitucion.Escanos2025
import LeyesEcuador.Constitucion.Jerarquia

/-!
# Cuántos se eligen en cada circunscripción (Código de la Democracia, Arts. 150, 151, 152, 156, 157 y 158)

Autor: Daniel Sánchez

Cuántos asambleístas elige cada provincia y distrito metropolitano, cuándo una
circunscripción se parte en varias, y cuántos integrantes tienen los concejos
metropolitanos, los concejos municipales y las juntas parroquiales.

El Art. 150 repite la fórmula del Art. 118 de la Constitución y la aplica
también a los distritos metropolitanos. Este módulo prueba que es la misma
fórmula y la aplica a los datos del Censo 2022 de `Escanos2025.lean`.

Fuente: Ley Orgánica Electoral y de Organizaciones Políticas de la República
del Ecuador, Código de la Democracia, R.O.-S. 578, 27-IV-2009, texto
consolidado de Lexis con última reforma del 24-VII-2025 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.CodigoDemocracia

open Constitucion

/-- El Código de la Democracia es una ley orgánica: regula el ejercicio de los
derechos de participación y la organización de la Función Electoral (Art. 133
de la Constitución). -/
def codigoDemocracia : Norma :=
  { nombre := "Código de la Democracia (R.O.-S. 578, 2009)"
    rango := .leyOrganica }

/-- Si el Código choca con la Constitución, se aplica la Constitución. -/
theorem constitucion_prevalece_codigo_democracia :
    prevaleciente constitucion codigoDemocracia = some constitucion :=
  constitucion_prevalece codigoDemocracia (by decide) rfl

/-! ## Art. 150: Asamblea Nacional -/

/-- Art. 150, numeral 1: "Quince asambleístas elegidos en circunscripción
nacional". -/
def asambleistasNacionalesArt150 : Nat := 15

/-- Es el mismo número del Art. 118 de la Constitución. -/
theorem nacionales_como_art118 : asambleistasNacionalesArt150 = asambleistasNacionales := rfl

/-- Art. 150, numeral 2:

> Dos asambleístas elegidos por cada provincia o distrito metropolitano, y uno
> más por cada doscientos mil habitantes o fracción que supere los ciento
> cincuenta mil, de acuerdo al último censo nacional de población.

La fracción es lo que sobra después de contar los grupos completos de
doscientos mil, como en el Art. 118 de la Constitución (I-16). -/
def asambleistasArt150 (habitantes : Nat) : Nat :=
  2 + habitantes / 200000 + (if 150000 < habitantes % 200000 then 1 else 0)

/-- El Art. 150 es la misma regla que el Art. 118, numeral 2, de la
Constitución. -/
theorem art150_es_art118 (habitantes : Nat) :
    asambleistasArt150 habitantes = asambleistasProvinciales habitantes := rfl

/-- Art. 150, numeral 2: "En el caso en que una provincia cuente con un
distrito metropolitano, el número de asambleístas a elegir por tal
circunscripción provincial se determinará sin contar la población del distrito
metropolitano." Asambleístas de una provincia con su distrito: los del distrito
más los del resto de la provincia. -/
def asambleistasConDistrito (provincia distrito : Nat) : Nat :=
  asambleistasArt150 distrito + asambleistasArt150 (provincia - distrito)

/-- Con el Censo 2022, Pichincha y Quito eligen 19: quince el distrito y
cuatro el resto de la provincia. Es lo que asignó el Consejo Nacional
Electoral en 2025 (`cne2025`). -/
theorem pichincha_2025 : asambleistasConDistrito 3089473 quito2022 = 19 := by decide

/-- Separar el distrito nunca da menos asambleístas que contar la provincia
entera: es `partir_no_resta` de `Escanos2025.lean`. -/
theorem distrito_no_resta (provincia distrito : Nat) (h : distrito ≤ provincia) :
    asambleistasArt150 provincia ≤ asambleistasConDistrito provincia distrito := by
  have := partir_no_resta distrito (provincia - distrito)
  have e : distrito + (provincia - distrito) = provincia := by omega
  rw [e] at this
  exact this

/-- Art. 150, numeral 3: "Las circunscripciones especiales del exterior
elegirán un total de seis asambleístas distribuidos así: dos por Europa,
Oceanía y Asia, dos por Canadá y Estados Unidos y dos por Latinoamérica, el
Caribe y África". -/
def asambleistasExterior : List Nat := [2, 2, 2]

theorem seis_del_exterior : asambleistasExterior.sum = 6 := rfl

/-- Art. 150, numeral 4: "Cada una de las Regiones elegirá dos representantes
a la Asamblea." -/
def asambleistasPorRegion : Nat := 2

/-- Integrantes de la Asamblea según el Art. 150: nacionales, los de cada
provincia o distrito, los del exterior y dos por región. -/
def integrantesArt150 (circunscripciones : List Nat) (regiones : Nat) : Nat :=
  asambleistasNacionalesArt150 + circunscripciones.sum + asambleistasExterior.sum
    + asambleistasPorRegion * regiones

/-- Con los 130 asambleístas provinciales que asignó el Consejo Nacional
Electoral en 2025 y sin regiones, la Asamblea tiene 151 integrantes. -/
theorem asamblea_2025 : integrantesArt150 (cne2025.map (·.2)) 0 = 151 := by decide

/-! ## Art. 150: subdivisión de circunscripciones -/

/-- Art. 150, numeral 2: "En las circunscripciones electorales que elijan
entre ocho y doce representantes se subdividirán a su vez en dos
circunscripciones, aquellas que pasen de trece y hasta diez y ocho se
subdividirán en tres y las que pasen de diez y ocho lo harán en cuatro
circunscripciones".

Número de circunscripciones en que se parte una que elige `n`. Con trece no
aplica ningún tramo: el primero acaba en doce y el segundo empieza después de
trece. El modelo devuelve `none` en ese caso (I-1001). -/
def subdivisiones (n : Nat) : Option Nat :=
  if n < 8 then some 1
  else if n ≤ 12 then some 2
  else if n = 13 then none
  else if n ≤ 18 then some 3
  else some 4

/-- Trece representantes no caen en ningún tramo. -/
theorem trece_sin_tramo : subdivisiones 13 = none := rfl

/-- Fuera del trece, siempre hay una respuesta, y nunca más de cuatro partes. -/
theorem subdivisiones_definidas (n : Nat) (h : n ≠ 13) :
    ∃ k, subdivisiones n = some k ∧ 1 ≤ k ∧ k ≤ 4 := by
  unfold subdivisiones
  repeat' split
  all_goals first | omega | exact ⟨_, rfl, by omega, by omega⟩

/-- En 2025 ninguna circunscripción elige trece: el vacío no se activó. -/
theorem sin_trece_en_2025 :
    (cne2025.map (·.2)).all (· != 13) ∧ asambleistasArt150 quito2022 ≠ 13 := by decide

/-- Guayas (24) se parte en cuatro, Manabí (10) en dos y Quito (15) en tres. -/
example : subdivisiones 24 = some 4 := rfl
example : subdivisiones 10 = some 2 := rfl
example : subdivisiones (asambleistasArt150 quito2022) = some 3 := by decide

/-- Art. 150, numeral 2: el Consejo Nacional Electoral delimita las nuevas
circunscripciones "garantizando que la diferencia entre asambleístas a elegir
en cada nueva circunscripción no sea superior a uno". -/
def diferenciaMaximaUno (partes : List Nat) : Bool :=
  partes.all fun a => partes.all fun b => b ≤ a + 1

/-- Reparto más parejo de `n` escaños en `k` partes: las primeras `n % k`
partes llevan uno más. -/
def repartoParejo (n k : Nat) : List Nat :=
  (List.range k).map fun i => n / k + if i < n % k then 1 else 0

/-- Guayas en cuatro partes de seis, Quito en tres de cinco y Manabí en dos de
cinco. Las tres cumplen la diferencia máxima de uno. -/
example : repartoParejo 24 4 = [6, 6, 6, 6] := by decide
example : repartoParejo 15 3 = [5, 5, 5] := by decide
example : repartoParejo 10 2 = [5, 5] := by decide

/-- Con 17 escaños en tres partes quedan 6, 6 y 5: diferencia de uno. -/
example : repartoParejo 17 3 = [6, 6, 5] ∧ diferenciaMaximaUno [6, 6, 5] = true := by decide

/-- Un reparto de 7 y 5 no cumple. -/
example : diferenciaMaximaUno [7, 5] = false := by decide

/-! ## Art. 151: binomio presidencial y parlamentos -/

/-- Art. 151: "Los representantes al Parlamento Andino serán electos en número
de cinco principales y cinco suplentes y los del Parlamento Latinoamericano en
número de seis principales y seis suplentes." -/
def parlamentariosAndinos : Nat := 5

def parlamentariosLatinoamericanos : Nat := 6

/-! ## Art. 152: concejos distritales metropolitanos y consejos regionales -/

/-- Art. 152: "Los Consejos Regionales y los Concejos Distritales
Metropolitanos Autónomos se integrarán de la siguiente manera: 1. Con menos de
un millón de habitantes, quince representantes; 2. Con más de un millón de
habitantes, diecinueve representantes; 3. Con más de dos millones de
habitantes, veintiún representantes; y, 4. Con más de tres millones de
habitantes, veinte y cinco representantes."

Con un millón exacto no aplica ningún numeral ("menos de" y "más de"); el
modelo devuelve `none` (I-1002). -/
def representantesMetropolitanos (habitantes : Nat) : Option Nat :=
  if habitantes < 1000000 then some 15
  else if habitantes = 1000000 then none
  else if habitantes ≤ 2000000 then some 19
  else if habitantes ≤ 3000000 then some 21
  else some 25

/-- Quito, con 2.679.722 habitantes en el Censo 2022, tiene un concejo de
veintiún representantes. -/
example : representantesMetropolitanos quito2022 = some 21 := by decide

theorem un_millon_sin_numeral : representantesMetropolitanos 1000000 = none := rfl

/-- Fuera del millón exacto, más habitantes nunca dan menos representantes. -/
theorem metropolitanos_monotono {a b : Nat} (hab : a ≤ b) (ha : a ≠ 1000000)
    (hb : b ≠ 1000000) :
    ((representantesMetropolitanos a).getD 0) ≤ (representantesMetropolitanos b).getD 0 := by
  unfold representantesMetropolitanos
  repeat' split
  all_goals (try simp_all)
  all_goals omega

/-! ## Art. 156: concejos municipales -/

/-- Art. 156: "Los Concejos Municipales estarán integrados por concejales de
acuerdo con el número siguiente: 1. Los municipios con más de cuatrocientos mil
un habitantes, quince concejales; 2. Los municipios con más de trescientos mil
un habitantes, trece concejales; 3. Los municipios con más de doscientos mil un
habitantes, once concejales; 4. Los municipios con más de cien mil un
habitantes, nueve concejales; 5. Los municipios con más de cincuenta mil un
habitantes, siete concejales; y, 6. Los municipios con menos de cincuenta mil
habitantes, cinco concejales."

"Más de cuatrocientos mil un" se lee como "desde cuatrocientos mil un", es
decir, más de cuatrocientos mil. El numeral 6 recoge todo lo que no cae en los
anteriores, incluidos los municipios de cincuenta mil exactos, que ningún
numeral nombra (I-1003). -/
def concejales (habitantes : Nat) : Nat :=
  if 400000 < habitantes then 15
  else if 300000 < habitantes then 13
  else if 200000 < habitantes then 11
  else if 100000 < habitantes then 9
  else if 50000 < habitantes then 7
  else 5

/-- Todo concejo tiene entre cinco y quince concejales, y siempre un número
impar. -/
theorem concejales_entre_5_y_15 (h : Nat) :
    5 ≤ concejales h ∧ concejales h ≤ 15 ∧ concejales h % 2 = 1 := by
  unfold concejales
  repeat' split
  all_goals decide

/-- Más habitantes nunca dan menos concejales. -/
theorem concejales_monotono {a b : Nat} (h : a ≤ b) : concejales a ≤ concejales b := by
  unfold concejales
  repeat' split
  all_goals omega

example : concejales 400000 = 13 := by decide
example : concejales 400001 = 15 := by decide
example : concejales 50000 = 5 := by decide
example : concejales 50001 = 7 := by decide

/-! ## Arts. 152 y 157: concejales urbanos y rurales -/

/-- Art. 157: "En cada circunscripción se elegirá el número que resulte de
multiplicar el total de concejales del cantón por el porcentaje de la población
de la circunscripción correspondiente. El resultado se aproximará al entero más
cercano. Cuando el valor no alcance la unidad en la circunscripción se elegirá
un concejal."

La mitad exacta se aproxima hacia arriba (I-1004). -/
def concejalesCircunscripcion (total poblacion poblacionCanton : Nat) : Nat :=
  max 1 ((2 * total * poblacion + poblacionCanton) / (2 * poblacionCanton))

/-- Ninguna circunscripción se queda sin concejal. -/
theorem al_menos_un_concejal (t p c : Nat) : 1 ≤ concejalesCircunscripcion t p c := by
  unfold concejalesCircunscripcion
  omega

/-- Un cantón de cinco concejales con 95 % de población urbana y 5 % rural:
la zona urbana elige cinco (4,75 se aproxima a 5) y la rural uno (0,25 no
alcanza la unidad). Suman seis, uno más que los cinco del Art. 156: el
redondeo y el mínimo de uno pueden pasar del total (I-1004). -/
example : concejalesCircunscripcion 5 95 100 = 5 := by decide
example : concejalesCircunscripcion 5 5 100 = 1 := by decide

theorem redondeo_puede_pasar_del_total :
    concejalesCircunscripcion 5 95 100 + concejalesCircunscripcion 5 5 100 = 6 := by decide

/-- Art. 157: "Las circunscripciones urbanas que elijan entre ocho y doce
representantes se subdividirán a su vez en dos circunscripciones." -/
def subdivisionesUrbanas (n : Nat) : Nat := if 8 ≤ n ∧ n ≤ 12 then 2 else 1

/-! ## Art. 158: juntas parroquiales -/

/-- Art. 158: "Cada circunscripción que corresponde a una parroquia rural
tendrá una Junta Parroquial conformada por cinco vocales electos en su
jurisdicción, salvo en aquellas en que su población sobrepase los cincuenta mil
habitantes, en cuyo caso se elegirán siete vocales." -/
def vocalesJuntaParroquial (habitantes : Nat) : Nat :=
  if 50000 < habitantes then 7 else 5

example : vocalesJuntaParroquial 50000 = 5 := by decide
example : vocalesJuntaParroquial 50001 = 7 := by decide

/-- Una parroquia rural de más de cincuenta mil habitantes tiene tantos vocales
como concejales tiene un municipio de su tamaño hasta cien mil. -/
theorem parroquia_grande_como_municipio (h : Nat) (h1 : 50000 < h) (h2 : h ≤ 100000) :
    vocalesJuntaParroquial h = concejales h := by
  unfold vocalesJuntaParroquial concejales
  repeat' split
  all_goals omega

end LeyesEcuador.CodigoDemocracia
