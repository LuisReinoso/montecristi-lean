import LeyesEcuador.CodigoCivil.Mutuo

/-!
# Accesión: aluvión, islas, adjunción, especificación, mezcla y edificación (Código Civil, Arts. 613 y 666 a 685)

Autor: Daniel Sánchez

> Art. 659: "La accesión es un modo de adquirir por el cual el dueño de una cosa pasa a serlo
> de lo que ella produce, o de lo que se junta a ella."

Los montos están en centavos y cada división se redondea hacia abajo (I-01). Las áreas y
distancias son números en cualquier unidad, la misma para todas. Lo que el Código deja a la
apreciación ("mucho más", "considerablemente superior", "notablemente") llega como dato.

Lean prueba que las dos riberas se reparten entero el cauce seco (Art. 670), que toda isla de
río accede a alguna ribera (Art. 672), que en la obra hecha con materia de dos dueños las partes
no suman más que su valor (Art. 678) y que obrar a sabiendas nunca mejora la posición de quien usó
materia ajena (Art. 683).
-/

namespace LeyesEcuador.CodigoCivil.Accesion

open LeyesEcuador.CodigoCivil

/-! ## Arts. 666 a 671: aluvión y cambio de curso -/

/-- A quién accede un terreno que deja el agua. -/
inductive Accede where
  | heredadesRiberenas
  | estado
  /-- Sigue siendo ribera o cauce. -/
  | nadie
  deriving DecidableEq, Repr

/-- Art. 666: "El terreno de aluvión accede a las heredades ribereñas", "pero, en puertos habilitados,
pertenecerá al Estado. El suelo que el agua ocupa y desocupa alternativamente en sus creces y bajas
periódicas, forma parte de la ribera o del cauce, y no accede, mientras tanto, a las heredades
contiguas." -/
def aluvion (enPuertoHabilitado seInundaPeriodicamente : Bool) : Accede :=
  if seInundaPeriodicamente then .nadie
  else if enPuertoHabilitado then .estado
  else .heredadesRiberenas

/-- Art. 667: cuando las líneas de demarcación se cortan antes del agua, "Una línea recta que lo divida en
dos partes iguales" separa las dos heredades. Art. 670: del cauce que queda en seco, "una línea
longitudinal dividirá el nuevo terreno en dos partes iguales" entre las dos riberas. -/
def mitadDeCadaLado (area : Nat) : Nat × Nat := (area / 2, area - area / 2)

theorem las_mitades_agotan (a : Nat) : (mitadDeCadaLado a).1 + (mitadDeCadaLado a).2 = a := by
  simp only [mitadDeCadaLado]
  omega

/-- Art. 668: el dueño del suelo transportado por una avenida conserva su dominio "para el solo efecto de
llevársela; pero si no la reclama dentro del subsiguiente año, la hará suya el dueño del sitio a que fue
transportada." ¿Ya es del dueño del sitio? -/
def esDelDueñoDelSitio (mesesDesdeLaAvenida : Nat) (reclamada : Bool) : Bool :=
  !reclamada && decide (12 ≤ mesesDesdeLaAvenida)

example : esDelDueñoDelSitio 11 false = false ∧ esDelDueñoDelSitio 12 false = true := by decide

/-! ## Arts. 613 y 672: islas nuevas -/

/-- Art. 613: "Pertenecerán al Estado las nuevas islas que se formen en las aguas interiores, mar
territorial, zona económica exclusiva y en los ríos o lagos de dominio público." Las reglas del Art. 672
son para las demás. -/
def islaDelEstado (enElMar aguaDeDominioPublico : Bool) : Bool := enElMar || aguaDeDominioPublico

/-- Riberas de un río a las que accede una isla. -/
inductive Riberas where
  | izquierda
  | derecha
  | ambas
  deriving DecidableEq, Repr

/-- Art. 672, regla 3: la isla accede a las heredades de la ribera "a que estuviere más cercana toda la
isla". "Si toda la isla no estuviere más cercana a una de las dos riberas que a la otra, accederá a las
heredades de ambas riberas". La isla son sus puntos, cada uno con su distancia a la ribera izquierda y a la
derecha. -/
def riberaDeLaIsla (puntos : List (Nat × Nat)) : Riberas :=
  if puntos.all fun p => p.1 < p.2 then .izquierda
  else if puntos.all fun p => p.2 < p.1 then .derecha
  else .ambas

/-- Una isla que cruza el eje del río se reparte entre las dos riberas. -/
example : riberaDeLaIsla [(10, 30), (15, 25)] = .izquierda ∧
    riberaDeLaIsla [(15, 25), (22, 18)] = .ambas ∧ riberaDeLaIsla [(20, 20)] = .ambas := by decide

/-- Art. 672, regla 3: las partes que correspondieren a dos o más heredades "se dividirán, en partes
iguales, entre las heredades comuneras". -/
def parteDeCadaHeredad (area heredades : Nat) : Nat := area / heredades

/-- Art. 672, regla 6: en la isla de un lago no tienen parte "las heredades cuya menor distancia de la isla
exceda a la mitad del diámetro de ésta, medido en la dirección de esa misma distancia." -/
def participaEnLaIslaDelLago (menorDistancia diametro : Nat) : Bool :=
  decide (2 * menorDistancia ≤ diametro)

example : participaEnLaIslaDelLago 50 100 = true ∧ participaEnLaIslaDelLago 51 100 = false := by decide

/-! ## Arts. 674 a 677: adjunción -/

/-- Una de las dos cosas unidas. -/
inductive Parte where
  | primera
  | segunda
  deriving DecidableEq, Repr

/-- Qué cosa es la principal. Art. 675: "Si de las dos cosas unidas, la una es de mucho más estimación que
la otra, la primera se mirará como lo principal". Art. 676: si no hay tanta diferencia, la que sirva "para
el uso, ornato o complemento de la otra, se tendrá por accesoria." Art. 677: "En los casos a que no pudiere
aplicarse ninguna de las reglas precedentes, se mirará como principal lo de mayor volumen." A igual
volumen el artículo no decide (I-1530). -/
def principal (deMuchaMasEstimacion principalPorElUso : Option Parte) (volumen1 volumen2 : Nat) :
    Option Parte :=
  match deMuchaMasEstimacion, principalPorElUso with
  | some p, _ => some p
  | none, some p => some p
  | none, none =>
    if volumen2 < volumen1 then some .primera
    else if volumen1 < volumen2 then some .segunda
    else none

/-- La estimación manda sobre el uso y el uso sobre el volumen: el diamante es lo principal aunque adorne
un anillo de oro más grande. -/
example : principal (some .primera) (some .segunda) 1 10 = some .primera ∧
    principal none (some .primera) 1 10 = some .primera ∧ principal none none 1 10 = some .segunda ∧
    principal none none 5 5 = none := by decide

/-- Art. 674: sin conocimiento del hecho ni mala fe, "el dominio de lo accesorio accederá al dominio de lo
principal, con el gravamen de pagar su valor al dueño de la parte accesoria." Pago del dueño de lo
principal. -/
def pagoPorLoAccesorio (p : Parte) (valor1 valor2 : Nat) : Nat :=
  match p with
  | .primera => valor2
  | .segunda => valor1

/-! ## Arts. 678 y 679: especificación y mezcla -/

/-- A quién pertenece la obra hecha con materia ajena. -/
inductive DueñoDeLaObra where
  | dueñoDeLaMateria
  | especificante
  deriving DecidableEq, Repr

/-- Art. 678: "el dueño de la materia tendrá derecho a reclamar la nueva especie, pagando la hechura. A menos
que en la obra o artefacto el precio de la nueva especie valga mucho más que el de la materia"; entonces
"la nueva especie pertenecerá al especificante". Que valga mucho más llega como dato. -/
def dueñoDeLaNuevaEspecie (valeMuchoMasQueLaMateria : Bool) : DueñoDeLaObra :=
  if valeMuchoMasQueLaMateria then .especificante else .dueñoDeLaMateria

/-- Art. 678: si la materia es de los dos y no se separa sin inconveniente, la especie es común "al uno a
prorrata del valor de su materia, y al otro a prorrata del valor de la suya y de la hechura." -/
def parteDelDueñoDeLaMateria (valorDeLaObra materiaAjena materiaPropia hechura : Nat) : Nat :=
  valorDeLaObra * materiaAjena / (materiaAjena + materiaPropia + hechura)

def parteDelQueLaHizo (valorDeLaObra materiaAjena materiaPropia hechura : Nat) : Nat :=
  valorDeLaObra * (materiaPropia + hechura) / (materiaAjena + materiaPropia + hechura)

theorem las_partes_caben_en_la_obra (v a p h : Nat) :
    parteDelDueñoDeLaMateria v a p h + parteDelQueLaHizo v a p h ≤ v := by
  simp only [parteDelDueñoDeLaMateria, parteDelQueLaHizo]
  refine Nat.le_trans (div_add_div_le _ _ _) ?_
  rw [← Nat.mul_add, ← Nat.add_assoc]
  exact Nat.div_le_of_le_mul (Nat.le_of_eq (Nat.mul_comm _ _))

/-- Plata ajena por US$ 100, plata propia por US$ 100 y hechura de US$ 200: al dueño de la plata le toca la
cuarta parte. -/
example : parteDelDueñoDeLaMateria (usd 400) (usd 100) (usd 100) (usd 200) = usd 100 := by decide

/-- Art. 679: la mezcla pertenece a los dueños "proindiviso, a prorrata del valor de la materia que a cada
uno pertenezca." -/
def parteEnLaMezcla (valorDeLaMezcla materia totalDeMaterias : Nat) : Nat :=
  valorDeLaMezcla * materia / totalDeMaterias

/-- Art. 679: "Cuando el valor de la materia perteneciente a uno de ellos fuere considerablemente superior",
su dueño puede reclamar la cosa "pagando el precio de la materia restante." -/
def precioParaReclamarLaMezcla (considerablementeSuperior : Bool) (materia totalDeMaterias : Nat) :
    Option Nat :=
  if considerablementeSuperior then some (totalDeMaterias - materia) else none

/-! ## Arts. 680, 682 y 683: uso de materia ajena -/

/-- Art. 680: el dueño que no puede reemplazar fácilmente su materia pide la separación si puede "separarse
sin deterioro de lo demás" y la unión se hizo sin su conocimiento, "a costa del que hizo uso de ella." -/
def puedePedirSeparacion (facilDeReemplazar separableSinDeterioro conociaLaUnion : Bool) : Bool :=
  !facilDeReemplazar && separableSinDeterioro && !conociaLaUnion

/-- Lo que arriesga quien usó materia ajena. -/
structure Consecuencia where
  pierdeLoSuyo : Bool
  indemnizaPerjuicios : Bool
  accionPenal : Bool
  deriving DecidableEq, Repr

/-- Art. 682: el dueño que conocía el uso "se presumirá haberlo consentido, y sólo tendrá derecho a su
valor." Art. 683: quien la usó sin conocimiento del dueño "y sin justa causa de error, estará sujeto, en
todos los casos, a perder lo suyo y a pagar lo que a más de esto valieren los perjuicios", con acción penal
"cuando ha procedido a sabiendas. Si el valor de la obra excediere notablemente al de la materia, no tendrá
lugar lo prevenido en el precedente inciso; salvo que se haya procedido a sabiendas." -/
def consecuencia (dueñoConocia justaCausaDeError aSabiendas obraValeNotablementeMas : Bool) : Consecuencia :=
  let responde := !dueñoConocia && (aSabiendas || (!justaCausaDeError && !obraValeNotablementeMas))
  ⟨responde, responde, !dueñoConocia && aSabiendas⟩

/-- Proceder a sabiendas nunca mejora la posición. -/
theorem a_sabiendas_no_mejora (c j v : Bool) :
    (consecuencia c j false v).pierdeLoSuyo = true → (consecuencia c j true v).pierdeLoSuyo = true := by
  cases c <;> cases j <;> cases v <;> decide

/-- La estatua que vale mucho más que el mármol salva al escultor descuidado, no al que sabía. -/
example : (consecuencia false false false true).pierdeLoSuyo = false ∧
    (consecuencia false false true true).pierdeLoSuyo = true := by decide

/-! ## Arts. 684 y 685: edificación, plantación y siembra -/

/-- Art. 684: quien edifica en suelo propio con materiales ajenos debe "pagar al dueño de los materiales su
justo precio"; "Si por su parte no hubo justa causa de error, estará obligado al resarcimiento de
perjuicios". Si el dueño de los materiales conocía el uso, solo se le debe el precio. -/
def debeAlDueñoDeLosMateriales (precio perjuicios : Nat) (justaCausaDeError dueñoConocia : Bool) : Nat :=
  if justaCausaDeError || dueñoConocia then precio else precio + perjuicios

example : debeAlDueñoDeLosMateriales (usd 100) (usd 40) false false = usd 140 ∧
    debeAlDueñoDeLosMateriales (usd 100) (usd 40) false true = usd 100 := by decide

/-- Art. 685: el dueño del terreno edificado o plantado sin su conocimiento hace suyo el edificio con las
indemnizaciones de la reivindicación, u obliga al que edificó "a pagarle el justo precio del terreno, con los
intereses legales por todo el tiempo que lo haya tenido en su poder". Lo que cobra si elige vender el
terreno; la tasa legal es un dato. -/
def precioDelTerreno (justoPrecio tasaLegal anios : Nat) : Nat :=
  justoPrecio + interesSimple justoPrecio tasaLegal anios

/-- Art. 685: "Si se ha edificado, plantado o sembrado a ciencia y paciencia del dueño del terreno, quedará
éste obligado, para recobrarlo, a pagar el valor del edificio, plantación o sementera." La opción de
venderle el terreno al que edificó es solo del dueño que no lo supo. -/
def puedeObligarAComprar (edificoOPlanto dueñoLoSabia : Bool) : Bool := edificoOPlanto && !dueñoLoSabia

example : precioDelTerreno (usd 10000) 900 2 = usd 11800 := by decide

end LeyesEcuador.CodigoCivil.Accesion
