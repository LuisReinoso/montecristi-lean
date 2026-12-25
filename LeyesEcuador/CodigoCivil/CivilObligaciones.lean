import LeyesEcuador.CodigoCivil.Mutuo

/-!
# Obligaciones a plazo, alternativas, solidarias, divisibles y con cláusula penal (Código Civil, Arts. 1512 a 1560)

Autor: Daniel Sánchez

> Ora se cobre sólo la pena, ora la pena juntamente con la obligación
> principal, nunca se pague más que esta última doblada.

Los montos están en centavos y cada división se redondea hacia abajo (I-01).

Lean prueba, entre otras cosas, que la renuncia al plazo del Art. 1513 en el
mutuo a interés coincide con el Art. 2107, que, sin codeudores insolventes, el
codeudor solidario que paga recupera de cada uno exactamente su cuota (Art. 1538) y que con la rebaja del Art.
1560 nunca se cobra más que el doble de la obligación principal.
-/

namespace LeyesEcuador.CodigoCivil.Obligaciones

open LeyesEcuador.CodigoCivil

/-! ## Arts. 1512 y 1513: el plazo -/

/-- Art. 1512: "El pago de la obligación no puede exigirse antes de expirar el
plazo, si no es: 1. Al deudor constituido en quiebra o que se halle en notoria
insolvencia; y," "2. Al deudor cuyas cauciones, por hecho o culpa suya, se han
extinguido o han disminuido considerablemente de valor. Pero, en este caso, el
deudor podrá reclamar el beneficio del plazo, renovando o mejorando las
cauciones." -/
def exigibleAntesDelPlazo (quiebraOInsolvencia caucionesDisminuidasPorSuCulpa renovoCauciones : Bool) :
    Bool :=
  quiebraOInsolvencia || (caucionesDisminuidasPorSuCulpa && !renovoCauciones)

/-- Art. 1513: "El deudor puede renunciar el plazo, a menos que el testador
haya dispuesto, o las partes estipulado lo contrario, o que la anticipación del
pago acarree al acreedor un perjuicio que por medio del plazo se propuso
manifiestamente evitar, o cuando quiera hacerse el pago por consignación." "En el contrato de mutuo a interés se observará lo
dispuesto en el Art. 2107." -/
def puedeRenunciarElPlazo (prohibido perjuicioQueElPlazoEvita pagoPorConsignacion
    mutuoConIntereses : Bool) : Bool :=
  !prohibido && !perjuicioQueElPlazoEvita && !pagoPorConsignacion && puedePagarAntes mutuoConIntereses

theorem mutuo_a_interes_como_art2107 (p q c : Bool) :
    puedeRenunciarElPlazo p q c true = false := by
  cases p <;> cases q <;> cases c <;> rfl

/-! ## Arts. 1519, 1520 y 1525: obligaciones alternativas y de género -/

/-- Estado de cada cosa debida alternativamente. -/
inductive EstadoDeLaCosa where
  | subsiste
  | perecioSinCulpa
  | perecioConCulpa
  deriving Repr, DecidableEq

/-- Qué debe el deudor de una obligación alternativa. -/
inductive Debe where
  /-- Art. 1519: "subsiste la obligación alternativa de las otras; y si una sola
  resta, el deudor está obligado a ella." -/
  | lasQueSubsisten (n : Nat)
  /-- Art. 1520: "Si perecen todas las cosas comprendidas en la obligación
  alternativa, sin culpa del deudor, se extingue la obligación." -/
  | nada
  /-- Art. 1520: "Si con culpa del deudor, estará éste obligado a pagar el
  precio de cualquiera de las cosas". -/
  | unPrecio
  /-- Art. 1518: "podrá el acreedor, a su arbitrio, pedir el precio de esta cosa y la
  indemnización de perjuicios, o cualquiera de las cosas restantes." -/
  | precioYPerjuiciosOLasQueSubsisten (n : Nat)
  deriving Repr, DecidableEq

/-- Arts. 1519 y 1520. Art. 1518: la opción del acreedor existe "si la elección
corresponde al acreedor, y alguna de las cosas que alternativamente se le deben
perece por culpa del deudor". -/
def debeEnLaAlternativa (eligeElAcreedor : Bool) (cosas : List EstadoDeLaCosa) : Debe :=
  let quedan := (cosas.filter (· == .subsiste)).length
  if 0 < quedan && eligeElAcreedor && cosas.any (· == .perecioConCulpa) then
    .precioYPerjuiciosOLasQueSubsisten quedan
  else if 0 < quedan then .lasQueSubsisten quedan
  else if cosas.any (· == .perecioConCulpa) then .unPrecio
  else .nada

example : debeEnLaAlternativa false [.perecioSinCulpa, .subsiste] = .lasQueSubsisten 1 ∧
    debeEnLaAlternativa false [.perecioSinCulpa, .perecioSinCulpa] = .nada ∧
    debeEnLaAlternativa false [.perecioConCulpa, .perecioSinCulpa] = .unPrecio ∧
    debeEnLaAlternativa true [.perecioConCulpa, .subsiste] = .precioYPerjuiciosOLasQueSubsisten 1 := by
  decide

/-- Art. 1525: el deudor de género "queda libre de ella, entregando cualquier
individuo del género, con tal que sea de calidad a lo menos mediana."
Calidad en una escala ordinal. -/
def entregaDeGeneroLibera (calidadEntregada calidadMediana : Nat) : Bool :=
  decide (calidadMediana ≤ calidadEntregada)

/-! ## Arts. 1527, 1530, 1531, 1534, 1538, 1539 y 1542: pluralidad de deudores -/

/-- Art. 1527: sin solidaridad, "cada uno de los deudores, en el primer caso,
está obligado solamente a su parte o cuota en la deuda". Art. 1530: con ella,
el acreedor se dirige "contra cualquiera de ellos a su arbitrio, sin que por
éste pueda oponérsele el beneficio de división." Lo que se puede exigir a un
deudor, con cuotas iguales. -/
def exigibleAUnDeudor (deuda deudores : Nat) (solidaria : Bool) : Nat :=
  if solidaria then deuda else deuda / deudores

theorem solidaria_no_menos (d n : Nat) : exigibleAUnDeudor d n false ≤ exigibleAUnDeudor d n true := by
  simp only [exigibleAUnDeudor]
  exact Nat.div_le_self d n

/-- Art. 1531: la demanda contra uno "no extingue la obligación solidaria de
ninguno de ellos, sino en la parte en que hubiere sido cumplida por el
demandado." Art. 1534: condonada la deuda a un deudor, el acreedor solo
demanda a los otros "con rebaja de la cuota que correspondía al primero en la
deuda." Lo que aún se puede exigir in sólidum. -/
def saldoSolidario (deuda pagado cuotasCondonadas : Nat) : Nat := deuda - pagado - cuotasCondonadas

/-- Art. 1538: el deudor que pagó "queda subrogado en la acción del acreedor
con todos sus privilegios y seguridades; pero limitada, respecto de cada uno
de los codeudores, a la parte o cuota que tenga este codeudor en la deuda."
"La parte o cuota del codeudor insolvente se reparte entre los demás a
prorrata de las suyas". Lo que puede cobrar a un codeudor solvente, con
cuotas iguales: su cuota más su parte de las cuotas de los insolventes.

`deudores` e `insolventes` cuentan solo a quienes concernía el negocio. Si concernía
"solamente a alguno o algunos de los deudores solidarios", "los otros codeudores serán
considerados como fiadores" y no tienen cuota. -/
def cobroAlCodeudor (deuda deudores insolventes : Nat) : Nat :=
  let cuota := deuda / deudores
  cuota + cuota * insolventes / (deudores - insolventes)

/-- Sin insolventes, el que pagó cobra a cada uno su cuota. -/
theorem sin_insolventes_cobra_la_cuota (d n : Nat) : cobroAlCodeudor d n 0 = d / n := by
  simp [cobroAlCodeudor]

/-- Tres deudores de 900, uno insolvente: el que pagó cobra 450 al solvente y
asume él mismo otros 450. -/
example : cobroAlCodeudor 900 3 1 = 450 := by decide

/-- Art. 1539: "cada heredero será solamente responsable de aquella cuota de la
deuda que corresponda a su porción hereditaria." Art. 1542: sin solidaridad ni
indivisibilidad, "la cuota del deudor insolvente no gravará a sus codeudores."
Porción en centésimas. -/
def cuotaDelHeredero (deuda centesimasHereditarias : Nat) : Nat :=
  deuda * centesimasHereditarias / 100

/-! ## Art. 1548: obligación indivisible con varios acreedores -/

/-- Art. 1548: si un acreedor remitió la deuda o recibió el precio, "sus
coacreedores podrán todavía demandar la cosa misma, abonando al deudor la
parte o cuota del acreedor que haya remitido la deuda o recibido el precio de
la cosa." Lo que abonan, con cuotas iguales. -/
def abonoAlDeudor (valorDeLaCosa acreedores : Nat) : Nat := valorDeLaCosa / acreedores

/-! ## Arts. 1553 a 1560: cláusula penal -/

/-- Lo que el acreedor puede demandar. -/
inductive Demanda where
  | soloPrincipal
  | principalOPena
  | ambas
  deriving Repr, DecidableEq

/-- Art. 1553: antes de la mora no puede demandar "a su arbitrio la obligación
principal o la pena, sino sólo la obligación principal"; en mora puede pedir
"cualquiera de las dos cosas a su arbitrio; a menos que aparezca haberse
estipulado la pena por el simple retardo, o a menos que se haya estipulado que
por el pago de la pena no se entienda extinguida la obligación principal." -/
def puedeDemandar (enMora penaPorRetardoOSinExtincion : Bool) : Demanda :=
  if !enMora then .soloPrincipal
  else if penaPorRetardoOSinExtincion then .ambas
  else .principalOPena

/-- Art. 1554: "el deudor no incurre en la pena sino cuando se ha constituido
en mora, si la obligación es positiva." "Si la obligación es negativa, el
deudor incurre en la pena desde que ejecuta el hecho de que se ha obligado a
abstenerse." -/
def incurreEnLaPena (positiva enMora ejecutoElHecho : Bool) : Bool :=
  if positiva then enMora else ejecutoElHecho

/-- Art. 1555: si el acreedor acepta un cumplimiento parcial, "tendrá derecho
para que se rebaje proporcionalmente la pena". Parte cumplida en centésimas. -/
def penaRebajada (pena centesimasCumplidas : Nat) : Nat :=
  pena - pena * min centesimasCumplidas 100 / 100

/-- Art. 1556: la pena de cosa divisible "se divide entre los herederos del
deudor, a prorrata de sus cuotas hereditarias." El heredero que contraviene
incurre en la parte de su cuota. -/
def penaDelHeredero (pena centesimasHereditarias : Nat) : Nat :=
  cuotaDelHeredero pena centesimasHereditarias

/-- Art. 1559: "No podrá pedirse a un tiempo la pena y la indemnización de
perjuicios, a menos de haberse estipulado así expresamente; pero siempre
estará al arbitrio del acreedor pedir la indemnización o la pena." Lo más que
obtiene. -/
def penaEIndemnizacion (pena perjuicios : Nat) (acumulables : Bool) : Nat :=
  if acumulables then pena + perjuicios else max pena perjuicios

/-- Art. 1560: si la obligación principal y la pena son cantidades
determinadas, "podrá pedirse que se rebaje de ésta lo que exceda al duplo de
aquella; de manera que, ora se cobre sólo la pena, ora la pena juntamente con
la obligación principal, nunca se pague más que esta última doblada." Pena
exigible si se cobra sola o junto con la principal. -/
def penaExigible (principal pena : Nat) (conLaPrincipal : Bool) : Nat :=
  if conLaPrincipal then min pena principal else min pena (2 * principal)

/-- Lo que se cobra en total nunca pasa del doble de la principal. -/
theorem nunca_mas_del_doble (p q : Nat) (b : Bool) :
    (if b then p else 0) + penaExigible p q b ≤ 2 * p := by
  cases b <;> simp [penaExigible] <;> omega

/-- Art. 1560: en el mutuo "se podrá rebajar la pena en lo que exceda al
máximo del interés que es permitido estipular." Interés máximo del período en
centavos. -/
def penaEnElMutuo (pena interesMaximo : Nat) : Nat := min pena interesMaximo

end LeyesEcuador.CodigoCivil.Obligaciones
