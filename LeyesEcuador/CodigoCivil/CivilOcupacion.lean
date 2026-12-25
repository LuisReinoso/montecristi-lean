import LeyesEcuador.CodigoCivil.Plazos

/-!
# Ocupación: caza, pesca, hallazgo, tesoro y especies perdidas o náufragas (Código Civil, Arts. 622 a 658)

Autor: Daniel Sánchez

> Art. 622: "Por la ocupación se adquiere el dominio de las cosas que no pertenecen a
> nadie, y cuya adquisición no está prohibida por las leyes ecuatorianas, o por derecho
> internacional."

Los montos están en centavos y las mitades se redondean hacia abajo (I-01). Los plazos de días
no cuentan el día inicial (I-1503).

Lean prueba que quien encuentra una especie y la institución legal nunca reciben más que el
remanente de la subasta (Art. 646), que la gratificación de salvamento no pasa de la mitad del
valor (Art. 654) y que el dueño que aparece a tiempo conserva siempre algo de lo salvado si las
expensas no lo consumen.
-/

namespace LeyesEcuador.CodigoCivil.Ocupacion

open LeyesEcuador.CodigoCivil

/-- Art. 622: se ocupan las cosas "que no pertenecen a nadie, y cuya adquisición no está prohibida
por las leyes ecuatorianas, o por derecho internacional." -/
def ocupable (tieneDueño prohibida : Bool) : Bool := !tieneDueño && !prohibida

/-! ## Arts. 624 a 637: animales -/

/-- Clase de animal. -/
inductive Animal where
  | bravio
  | domestico
  /-- Dice si conserva la costumbre de volver al amparo del hombre. -/
  | domesticado (conservaLaCostumbre : Bool)
  deriving DecidableEq, Repr

/-- Art. 623: por la caza y pesca "se adquiere el dominio de los animales
bravíos." Art. 624: los domesticados,
"mientras conservan la costumbre de volver al amparo o dependencia del hombre, siguen la regla de
los animales domésticos; y perdiendo esta costumbre, vuelven a la clase de los animales
bravíos." Art. 639: "Conserva el dueño este dominio sobre los animales domésticos fugitivos". -/
def seAdquierePorCaza : Animal → Bool
  | .bravio => true
  | .domestico => false
  | .domesticado conserva => !conserva

/-- Tierra en que se caza. -/
structure Tierra where
  propia : Bool := false
  permisoDelDueño : Bool := false
  cercadaPlantadaOCultivada : Bool := false
  prohibicionNotificada : Bool := false
  deriving DecidableEq, Repr

/-- Art. 625: "No se puede cazar sino en tierras propias, o en las ajenas con permiso del dueño. Pero
no será necesario este permiso, si las tierras no estuvieren cercadas, ni plantadas o cultivadas; a
menos que el dueño haya prohibido expresamente cazar en ellas, y notificado la prohibición." -/
def puedeCazar (t : Tierra) : Bool :=
  t.propia || t.permisoDelDueño || (!t.cercadaPlantadaOCultivada && !t.prohibicionNotificada)

/-- A quién pertenece lo cazado. -/
inductive Dueño where
  | cazador
  | dueñoDeLaTierra
  deriving DecidableEq, Repr

/-- Art. 626: si se caza en tierras ajenas sin el permiso debido, "lo que cace será para el dueño, a
quien, además, indemnizará de todo perjuicio." Art. 632: la regla "se extiende al que pesca en
propiedad ajena." -/
def dueñoDeLoCazado (t : Tierra) : Dueño := if puedeCazar t then .cazador else .dueñoDeLaTierra

example : dueñoDeLoCazado {} = .cazador ∧
    dueñoDeLoCazado { cercadaPlantadaOCultivada := true } = .dueñoDeLaTierra ∧
    dueñoDeLoCazado { cercadaPlantadaOCultivada := true, permisoDelDueño := true } = .cazador := by
  decide

/-- Art. 627: "Se podrá pescar libremente en los mares; pero en el mar territorial sólo podrán pescar
los ecuatorianos y los extranjeros domiciliados." -/
def puedePescarEnElMar (enMarTerritorial ecuatoriano domiciliado : Bool) : Bool :=
  !enMarTerritorial || ecuatoriano || domiciliado

/-- Art. 629: los pescadores usan las tierras contiguas "hasta la distancia de ocho metros de la
playa", sin tocar edificios ni atravesar cercas, plantíos o siembras. Distancia en centímetros. -/
def puedeUsarLaTierraContigua (distancia : Nat) (edificioCercaOSiembra : Bool) : Bool :=
  decide (distancia ≤ 800) && !edificioCercaOSiembra

/-- Art. 630: los dueños no pueden cercar, construir ni cultivar "dentro de los dichos ocho metros,
sino dejando, de trecho en trecho, suficientes y cómodos espacios para los menesteres de la
pesca." -/
def puedeCercarseLaRibera (distancia : Nat) (dejaEspacios : Bool) : Bool :=
  decide (800 < distancia) || dejaEspacios

example : puedeUsarLaTierraContigua 800 false = true ∧ puedeUsarLaTierraContigua 801 false = false ∧
    puedeCercarseLaRibera 800 false = false := by decide

/-- Art. 631: en ríos y lagos no es lícito "hacer uso alguno de los edificios y terrenos cultivados en
las riberas, ni atravesar las cercas." A diferencia del mar, no hay franja de ocho metros. -/
def franjaDelPescador (enElMar : Bool) : Nat := if enElMar then 800 else 0

/-- Art. 633: el cazador hace suyo el animal "desde que lo ha herido gravemente, de manera que ya no
le sea fácil escapar, y mientras persiste en perseguirlo, o desde que el animal ha caído en sus
trampas o redes, con tal que las haya armado o tendido en paraje donde le sea lícito cazar o
pescar." Pero "Si el animal herido entra en tierras ajenas, donde no es lícito cazar sin permiso
del dueño, podrá éste hacerlo suyo." -/
def haceSuyoElAnimal (heridoGravemente persiste entroEnTierraVedadaYElDuenioLoTomo cayoEnTrampa
    trampaEnLugarLicito : Bool) : Bool :=
  (heridoGravemente && persiste && !entroEnTierraVedadaYElDuenioLoTomo) || (cayoEnTrampa && trampaEnLugarLicito)

/-- Art. 634: si otro persigue al animal que ya persigue un cazador "sin su consentimiento, y se
apoderare del animal, podrá el otro reclamarlo como suyo." -/
def primerCazadorReclama (persistia consintio : Bool) : Bool := persistia && !consintio

/-- Art. 635: los animales bravíos encerrados son del dueño de la jaula o corral; cuando recobran su
libertad cualquiera los hace suyos "con tal que actualmente no vaya el dueño en seguimiento de
ellos, teniéndolos a la vista, y que no se contravenga al Art. 625." -/
def fugitivoOcupable (libre dueñoLoSigueALaVista : Bool) (t : Tierra) : Bool :=
  libre && !dueñoLoSigueALaVista && puedeCazar t

/-- Art. 636: de las abejas que posan en árbol ajeno cualquiera se apodera, con tal que no sea sin
permiso "en tierras ajenas, cercadas o cultivadas, o contra la prohibición del mismo en las otras." Es
la condición del Art. 625. "Pero al dueño de la colmena no podrá prohibirse que persiga a las abejas
fugitivas en tierras que no estén cercadas ni cultivadas." -/
def puedeTomarLasAbejas (t : Tierra) (esElDueñoDeLaColmena : Bool) : Bool :=
  puedeCazar t || (esElDueñoDeLaColmena && !t.cercadaPlantadaOCultivada)

/-- La prohibición notificada detiene a los demás, no al dueño de la colmena. -/
example : puedeTomarLasAbejas { prohibicionNotificada := true } false = false ∧
    puedeTomarLasAbejas { prohibicionNotificada := true } true = true := by decide

/-- Art. 637: las palomas que se fijan en otro palomar son del dueño del segundo, "siempre que éste no
se haya valido de alguna industria para atraerlas y aquerenciarlas." Si lo hizo, las restituye o, "si
no la exigiere, a pagarle su precio." Lo que paga en dinero. -/
def pagoPorLasPalomas (lasAtrajo exigeRestitucion : Bool) (precio : Nat) : Nat :=
  if lasAtrajo && !exigeRestitucion then precio else 0

/-! ## Arts. 640 a 644: hallazgo y tesoro -/

/-- Art. 640: el que encuentra "una cosa inanimada que no pertenece a nadie, adquiere su dominio,
apoderándose de ella." Son también suyas las que el dueño abandona, pero "No se presumen abandonadas
por sus dueños las cosas que los navegantes arrojan al mar para alijar la nave." -/
def hallazgoAdquiere (señalesDeDominio abandonada : Bool) : Bool := !señalesDeDominio || abandonada

/-- Art. 642: "El tesoro encontrado en terreno ajeno se dividirá, por partes iguales, entre el dueño
del terreno y la persona que haya hecho el descubrimiento." Esta solo tiene su parte "cuando el
descubrimiento sea fortuito, o cuando se haya buscado el tesoro con permiso del dueño del
terreno." Parte del descubridor. -/
def parteDelDescubridor (tesoro : Nat) (terrenoAjeno fortuito conPermiso : Bool) : Nat :=
  if terrenoAjeno && (fortuito || conPermiso) then tesoro / 2 else 0

/-- "En los demás casos" todo es del dueño del terreno (Art. 642). -/
def parteDelDueñoDelTerreno (tesoro : Nat) (terrenoAjeno fortuito conPermiso : Bool) : Nat :=
  tesoro - parteDelDescubridor tesoro terrenoAjeno fortuito conPermiso

theorem el_tesoro_se_reparte_entero (t : Nat) (a f p : Bool) :
    parteDelDescubridor t a f p + parteDelDueñoDelTerreno t a f p = t := by
  simp only [parteDelDueñoDelTerreno, parteDelDescubridor]
  split <;> omega

example : parteDelDescubridor (usd 1000) true false false = 0 ∧
    parteDelDescubridor (usd 1000) true true false = usd 500 := by decide

/-- Art. 643: quien dice tener dinero o alhajas escondidos en suelo ajeno puede cavar "si señalare el
paraje en que están escondidos y diere competente seguridad de que probará su derecho sobre ellos, y
de que abonará todo perjuicio". Entonces el dueño no puede negar el permiso. -/
def dueñoDebePermitirCavar (señalaElParaje daSeguridad : Bool) : Bool := señalaElParaje && daSeguridad

/-- Art. 644: si no prueba su derecho y las señales son de tesoro, "deducidos los costos, se dividirá
el tesoro, por partes iguales, entre el denunciador y el dueño del suelo; pero no podrá éste pedir
indemnización de perjuicios, a menos de renunciar su porción." Lo que recibe el dueño del suelo. -/
def recibeElDueñoDelSuelo (tesoro costos perjuicios : Nat) (renunciaSuPorcion : Bool) : Nat :=
  if renunciaSuPorcion then perjuicios else (tesoro - costos) / 2

/-! ## Arts. 645 a 650: especies perdidas -/

/-- Art. 645: el hallazgo se avisa "en carteles públicos, que se fijarán en tres de los parajes más
frecuentados del mismo." -/
def cartelesDelHallazgo : Nat := 3

/-- Art. 645: "Si no apareciere el dueño, se dará este aviso hasta por tercera vez, mediando ocho días de
un aviso a otro." Día del último de los tres avisos, si el primero fue el día `d` (I-1529). -/
def ultimoAviso (d : Nat) : Nat := d + 8 + 8

/-- Art. 646: la especie se subasta si nadie justifica su dominio "en el curso del año subsiguiente al
último aviso". Meses completos desde ese aviso. Art. 650: si es corruptible o de custodia dispendiosa,
"podrá anticiparse la subasta". -/
def puedeSubastarse (mesesDesdeElUltimoAviso : Nat) (aparecioElDueño corruptible : Bool) : Bool :=
  !aparecioElDueño && (corruptible || decide (12 ≤ mesesDesdeElUltimoAviso))

example : puedeSubastarse 11 false false = false ∧ puedeSubastarse 12 false false = true ∧
    puedeSubastarse 0 false true = true := by decide

/-- Art. 646: del producto se deducen las expensas y "el remanente se dividirá, por partes iguales,
entre la persona que encontró la especie y la institución designada por la ley." -/
def mitadDelRemanente (producto expensas : Nat) : Nat := (producto - expensas) / 2

/-- Art. 647: quien omitió las diligencias "perderá su porción en favor de la institución". Lo que
recibe quien la encontró. -/
def parteDelHallador (producto expensas : Nat) (omitioDiligencias : Bool) : Nat :=
  if omitioDiligencias then 0 else mitadDelRemanente producto expensas

/-- Lo que recibe la institución: el resto. -/
def parteDeLaInstitucion (producto expensas : Nat) (omitioDiligencias : Bool) : Nat :=
  (producto - expensas) - parteDelHallador producto expensas omitioDiligencias

theorem el_remanente_se_agota (p e : Nat) (o : Bool) :
    parteDelHallador p e o + parteDeLaInstitucion p e o = p - e := by
  simp only [parteDeLaInstitucion, parteDelHallador, mitadDelRemanente]
  split <;> omega

example : parteDelHallador (usd 1000) (usd 200) false = usd 400 ∧
    parteDeLaInstitucion (usd 1000) (usd 200) true = usd 800 := by decide

/-- Art. 648: el dueño que aparece antes de la subasta recupera la especie "pagando las expensas y lo
que, a título de salvamento, adjudicare la autoridad competente". Si ofreció recompensa, "el
denunciador elegirá entre el premio de salvamento y la recompensa ofrecida." -/
def pagaElDueño (expensas salvamento : Nat) (recompensaElegida : Option Nat) : Nat :=
  expensas + recompensaElegida.getD salvamento

/-- Art. 649: "Subastada la especie, se mirará como irrevocablemente perdida para el dueño." Art. 650: si
la subasta se anticipó y el dueño se presenta "antes de expirar el año subsiguiente al último aviso,
tendrá derecho al precio, deducidas, como queda dicho, las expensas y el premio de salvamento." -/
def precioParaElDueño (subastaAnticipada : Bool) (mesesDesdeElUltimoAviso precio expensas salvamento : Nat) :
    Nat :=
  if subastaAnticipada && decide (mesesDesdeElUltimoAviso < 12) then precio - expensas - salvamento else 0

example : precioParaElDueño true 11 (usd 500) (usd 50) (usd 100) = usd 350 ∧
    precioParaElDueño true 12 (usd 500) (usd 50) (usd 100) = 0 ∧
    precioParaElDueño false 1 (usd 500) (usd 50) (usd 100) = 0 := by decide

/-! ## Arts. 652 a 658: especies náufragas y presas -/

/-- Art. 653: sin interesados se publican tres avisos, "por periódicos y carteles, mediando tres meses
de un aviso a otro". Fecha del último. -/
def ultimoAvisoDeNaufragio (primero : Fecha) : Fecha := finPlazoMeses (finPlazoMeses primero 3) 3

/-- Seis meses hasta el último aviso y un año más: la especie náufraga encontrada el 15 de enero de
2026 no se subasta antes del 15 de julio de 2027. -/
example : ultimoAvisoDeNaufragio ⟨2026, 1, 15⟩ = ⟨2026, 7, 15⟩ ∧
    finPlazoAnios (ultimoAvisoDeNaufragio ⟨2026, 1, 15⟩) 1 = ⟨2027, 7, 15⟩ := by decide

/-- Art. 654: la gratificación la fija la autoridad y "nunca pasará de la mitad del valor de las
especies." Si el salvamento se hizo bajo las órdenes de la autoridad, las especies se restituyen "sin
gratificación de salvamento." -/
def gratificacionDeSalvamento (fijada valor : Nat) (bajoOrdenesDeLaAutoridad : Bool) : Nat :=
  if bajoOrdenesDeLaAutoridad then 0 else min fijada (valor / 2)

theorem gratificacion_hasta_la_mitad (f v : Nat) (b : Bool) :
    2 * gratificacionDeSalvamento f v b ≤ v := by
  simp only [gratificacionDeSalvamento]
  split <;> omega

/-- Art. 652: las especies salvadas se restituyen "mediante el pago de las expensas y la gratificación
de salvamento." Lo que el interesado conserva de su valor. -/
def netoDelInteresado (valor expensas fijada : Nat) (bajoOrdenes : Bool) : Nat :=
  valor - (expensas + gratificacionDeSalvamento fijada valor bajoOrdenes)

/-- Mientras las expensas no lleguen a la mitad del valor, al interesado le queda algo. -/
theorem al_interesado_le_queda (v e f : Nat) (b : Bool) (h : 2 * e < v) :
    0 < netoDelInteresado v e f b := by
  have := gratificacion_hasta_la_mitad f v b
  simp only [netoDelInteresado]
  omega

/-- Art. 657: las presas de piratas no transfieren dominio y "deberán restituirse a
los dueños, pagando éstos el premio de salvamento a los represadores." Art. 658: sobre lo no
reclamado "en el espacio de un año contado desde la fecha del último aviso", los represadores tienen los
derechos de una presa de guerra. -/
def represadoresHacenSuyo (mesesDesdeElUltimoAviso : Nat) (reclamada : Bool) : Bool :=
  !reclamada && decide (12 ≤ mesesDesdeElUltimoAviso)

end LeyesEcuador.CodigoCivil.Ocupacion
