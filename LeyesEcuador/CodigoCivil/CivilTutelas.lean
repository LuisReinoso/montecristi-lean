import LeyesEcuador.CodigoCivil.Guardas

/-!
# Tutelas y curadurías: guarda legítima, fianza, inventario y administración (Código Civil, Arts. 393 a 461)

Autor: Daniel Sánchez

> El tutor o curador está obligado a inventariar los bienes del pupilo en los
> noventa días subsiguientes al discernimiento, sin poder antes tomar parte
> alguna en la administración, sino en cuanto fuere absolutamente necesario.

Los montos están en centavos (I-01). Los noventa días del Art. 403 se cuentan como en el
Art. 33 (I-1503) y los de años en meses completos (I-1505).

Lean prueba, entre otras cosas, que el arriendo que obliga al pupilo nunca pasa
de ocho años (Art. 432), que el apunte privado del Art. 405 exige firmantes
mayores de edad según el Art. 21 y que un pariente exento de fianza (Art. 400)
puede ser tutor solo si cumple la edad del Art. 520.
-/

namespace LeyesEcuador.CodigoCivil.Tutelas

open LeyesEcuador.CodigoCivil

/-! ## Art. 393: orden de la guarda legítima -/

/-- Art. 393: "Los llamados a la guarda legítima son". -/
inductive Llamado where
  /-- Art. 393: "En primer lugar, el padre del menor;" -/
  | padre
  /-- Art. 393: "En segundo lugar, la madre;" -/
  | madre
  /-- Art. 393: "En tercer lugar, los demás ascendientes;" -/
  | ascendiente
  /-- Art. 393: "En cuarto lugar, los hermanos del pupilo y los hermanos de los
  ascendientes del pupilo." -/
  | colateral
  deriving DecidableEq, Repr

/-- Art. 393: lugar de cada llamado, del primero al cuarto. -/
def Llamado.lugar : Llamado → Nat
  | .padre => 1
  | .madre => 2
  | .ascendiente => 3
  | .colateral => 4

/-- Art. 393: el llamado de lugar anterior excluye al posterior. Entre varios
ascendientes o colaterales elige el juez, lo que queda fuera del modelo. -/
def prefiere (a b : Llamado) : Bool := decide (a.lugar < b.lugar)

theorem padre_antes_que_todos (b : Llamado) (h : b ≠ .padre) : prefiere .padre b = true := by
  cases b <;> simp_all [prefiere, Llamado.lugar]

theorem colateral_nunca_prefiere (b : Llamado) : prefiere .colateral b = false := by
  cases b <;> decide

/-! ## Art. 400: fianza -/

/-- Lo que el Art. 400 mira del guardador. -/
structure Guardador where
  edad : Nat
  /-- Art. 400, numeral 1: "El cónyuge y los ascendientes y descendientes;" -/
  conyugeAscendienteODescendiente : Bool := false
  /-- Art. 400, numeral 2: "Los interinos, llamados por poco tiempo a servir el
  cargo;" -/
  interino : Bool := false
  /-- Art. 400, numeral 3: "Los que se dan para un negocio particular, sin
  administración de bienes; y," -/
  sinAdministracion : Bool := false
  /-- Art. 400, numeral 4: relevado por el juez "cuando el pupilo tuviere pocos
  bienes". Es decisión judicial (dato). -/
  relevadoPorElJuez : Bool := false

/-- Art. 400: "Están obligados a prestar fianza todos los tutores o curadores,
exceptuados solamente" los de los cuatro numerales. -/
def debePrestarFianza (g : Guardador) : Bool :=
  !(g.conyugeAscendienteODescendiente || g.interino || g.sinAdministracion ||
    g.relevadoPorElJuez)

/-- Art. 399: "Para discernir la tutela o curaduría será necesario que preceda el
otorgamiento de la fianza o caución a que el tutor o curador esté obligado."
Junto con el Art. 520, que exige dieciocho años. -/
def puedeDiscernirse (g : Guardador) (fianzaOtorgada : Bool) : Bool :=
  puedeSerGuardador g.edad && (!debePrestarFianza g || fianzaOtorgada)

/-- La exención de fianza del abuelo no suple la edad: un hermano de 17 años no
puede ser tutor aunque haya fianza. -/
theorem sin_edad_no_hay_discernimiento (g : Guardador) (f : Bool) (h : esMayorDeEdad g.edad = false) :
    puedeDiscernirse g f = false := by
  simp [puedeDiscernirse, guardador_es_mayor, h]

example : puedeDiscernirse { edad := 60, conyugeAscendienteODescendiente := true } false = true := by
  decide
example : puedeDiscernirse { edad := 40 } false = false := by decide

/-! ## Arts. 403 y 405: inventario -/

/-- Art. 403: inventario "en los noventa días subsiguientes al discernimiento".
"El juez, según las circunstancias, podrá restringir o ampliar este plazo." -/
def inventarioATiempo (diasDesdeElDiscernimiento : Nat) (plazoFijadoPorElJuez : Option Nat) :
    Bool :=
  decide (diasDesdeElDiscernimiento ≤ plazoFijadoPorElJuez.getD 90)

example : inventarioATiempo 90 none = true ∧ inventarioATiempo 91 none = false := by decide

/-- Art. 405: el apunte privado va "firmado por el tutor o curador y por tres de
los más cercanos parientes, mayores de edad, o por otras tres personas
respetables, a falta de éstos." Recibe las edades de los parientes que firman. -/
def apunteFirmadoPorParientes (edadesDeLosFirmantes : List Nat) : Bool :=
  decide (3 ≤ (edadesDeLosFirmantes.filter esMayorDeEdad).length)

example : apunteFirmadoPorParientes [40, 35, 17] = false := by decide
example : apunteFirmadoPorParientes [40, 35, 18] = true := by decide

/-! ## Arts. 425 y 429: actos que piden decisión judicial -/

/-- Art. 425: "Se necesita asimismo previa decisión judicial para proceder a
transacciones o compromisos sobre derechos del pupilo que se avalúen en más de
mil dólares de Estados Unidos de América, y sobre sus bienes raíces". -/
def transaccionPideJuez (avaluo : Nat) (sobreBienesRaices : Bool) : Bool :=
  decide (usd 1000 < avaluo) || sobreBienesRaices

example : transaccionPideJuez (usd 1000) false = false := by decide
example : transaccionPideJuez (usd 1000 + 1) false = true := by decide

/-- Art. 429: la fianza del pupilo "sólo podrá darse cuando la fianza fuere a
favor de su cónyuge, o de un ascendiente o descendiente, y por causa urgente y
grave." -/
def puedeAfianzar (aFavorDeConyugeAscendienteODescendiente causaUrgenteYGrave
    decisionJudicial : Bool) : Bool :=
  aFavorDeConyugeAscendienteODescendiente && causaUrgenteYGrave && decisionJudicial

/-! ## Art. 432: arriendo de predios del pupilo -/

/-- Art. 432: no puede arrendar "los predios rústicos del pupilo por más de ocho
años, ni de los urbanos por más de cinco, ni por más años que los que falten al
pupilo para llegar a los dieciocho." Tope en años completos. Para un pupilo adulto (curaduría del
interdicto, Art. 371) solo rigen los ocho y los cinco años. -/
def topeDeArriendo (rustico : Bool) (edadDelPupilo : Nat) : Nat :=
  let tope := if rustico then 8 else 5
  if edadDelPupilo < 18 then min tope (18 - edadDelPupilo) else tope

/-- Art. 432: "no será obligatorio el arrendamiento para el pupilo, o para el que
le suceda en el dominio del predio, por el tiempo que excediere de los límites
aquí señalados." Años que obligan al pupilo. -/
def anosQueObligan (anosPactados : Nat) (rustico : Bool) (edadDelPupilo : Nat) : Nat :=
  min anosPactados (topeDeArriendo rustico edadDelPupilo)

theorem arriendo_nunca_pasa_de_ocho (n : Nat) (r : Bool) (e : Nat) : anosQueObligan n r e ≤ 8 := by
  cases r <;> simp only [anosQueObligan, topeDeArriendo, Bool.false_eq_true, ite_true, ite_false] <;>
    split <;> omega

theorem urbano_nunca_pasa_de_cinco (n e : Nat) : anosQueObligan n false e ≤ 5 := by
  simp only [anosQueObligan, topeDeArriendo, Bool.false_eq_true, ite_false]
  split <;> omega

/-- Un pupilo de 15 años: el arriendo rústico de diez años lo obliga por tres. -/
example : anosQueObligan 10 true 15 = 3 := by decide
example : anosQueObligan 10 true 40 = 8 ∧ anosQueObligan 3 false 40 = 3 := by decide

/-! ## Art. 437: contratos con el guardador -/

/-- Art. 437: "ni aún de este modo podrá el tutor o curador comprar bienes raíces
del pupilo, o tomarlos en arriendo; y se extiende esta prohibición a su cónyuge,
y a sus ascendientes o descendientes." -/
def compraOArriendoDeRaicesProhibido (esGuardadorOSuConyugeAscendienteODescendiente : Bool) :
    Bool :=
  esGuardadorOSuConyugeAscendienteODescendiente

/-- Quién tiene interés en el acto (Art. 437). -/
inductive InteresadoEnElActo where
  | guardador
  | conyuge
  | ascendienteODescendiente
  | pariente (grado : Nat)
  | socioDeComercio
  | nadie
  deriving DecidableEq, Repr

/-- Art. 437: los demás actos en que tenga interés el guardador, su cónyuge, sus
ascendientes o descendientes, sus parientes "hasta el cuarto grado inclusive, o
alguno de sus socios de comercio" piden la autorización de los otros guardadores o
del juez. -/
def actoPideAutorizacion : InteresadoEnElActo → Bool
  | .nadie => false
  | .pariente g => decide (g ≤ 4)
  | _ => true

example : actoPideAutorizacion (.pariente 4) = true ∧ actoPideAutorizacion (.pariente 5) = false ∧
    actoPideAutorizacion .guardador = true := by decide

/-! ## Art. 450: prescripción de la acción contra el guardador -/

/-- Art. 450: "Toda acción del pupilo contra el tutor o curador, en razón de la
tutela o curaduría, prescribirá en cuatro años, contados desde el día en que el
pupilo haya salido del pupilaje". "Si el pupilo falleciere antes de cumplir el
cuadrienio, prescribirá dicha acción en el tiempo que falte para cumplirlo." Por
eso el fallecimiento no cambia el término: siempre cuarenta y ocho meses desde
la salida del pupilaje. La acción para cobrar el saldo no entra. -/
def accionContraGuardadorPrescrita (mesesDesdeElFinDelPupilaje : Nat) : Bool :=
  decide (48 ≤ mesesDesdeElFinDelPupilaje)

/-- Art. 450: meses que le quedan a la acción. -/
def mesesQueQuedan (mesesDesdeElFinDelPupilaje : Nat) : Nat := 48 - mesesDesdeElFinDelPupilaje

theorem prescrita_sin_meses (m : Nat) :
    accionContraGuardadorPrescrita m = true ↔ mesesQueQuedan m = 0 := by
  simp only [accionContraGuardadorPrescrita, mesesQueQuedan, decide_eq_true_eq]
  omega

/-! ## Art. 459: el menor adulto pide tutor -/

/-- Art. 459: "El menor adulto que careciere de tutor debe pedirlo al juez,
designando la persona que haya de serlo." Menor adulto es el que ya no es
impúber (Art. 21, I-1520). -/
def debePedirTutor (edad : Nat) (tieneTutor bajoPatriaPotestad : Bool) : Bool :=
  !esImpuber edad && esMenorDeEdad edad && !tieneTutor && !bajoPatriaPotestad

example : debePedirTutor 15 false false = true := by decide
example : debePedirTutor 10 false false = false ∧ debePedirTutor 18 false false = false := by
  decide

end LeyesEcuador.CodigoCivil.Tutelas
