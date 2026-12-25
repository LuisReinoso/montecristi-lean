import LeyesEcuador.Basico

/-!
# Lesión enorme en la compraventa (Código Civil, Arts. 1829, 1830, 1831, 1832, 1833 y 1836)

Autor: Daniel Sánchez

> El vendedor sufre lesión enorme cuando el precio que recibe es inferior a la
> mitad del justo precio de la cosa que vende; y el comprador, a su vez, sufre
> lesión enorme cuando el justo precio de la cosa que compra es inferior a la
> mitad del precio que paga por ella.

Los montos están en centavos y la décima parte se redondea hacia abajo (I-01).
La décima parte del Art. 1830 es del justo precio (I-1518). Los plazos se
cuentan en meses completos (I-1505).

Lean prueba que, después de completar el precio o restituir el exceso como
manda el Art. 1830, ya no queda lesión enorme.

El Art. 1828 solo enuncia la acción; los Arts. 1834 y 1835 tratan de deterioros
e hipotecas sin cifras.
-/

namespace LeyesEcuador.CodigoCivil

/-! ## Art. 1829: cuándo hay lesión -/

/-- Art. 1829: el vendedor sufre lesión "cuando el precio que recibe es
inferior a la mitad del justo precio de la cosa que vende". -/
def lesionDelVendedor (precio justoPrecio : Nat) : Bool := decide (2 * precio < justoPrecio)

/-- Art. 1829: el comprador sufre lesión "cuando el justo precio de la cosa que
compra es inferior a la mitad del precio que paga por ella." -/
def lesionDelComprador (precio justoPrecio : Nat) : Bool := decide (2 * justoPrecio < precio)

/-- Nunca hay lesión para los dos a la vez. -/
theorem lesion_de_uno_solo (p j : Nat) :
    !(lesionDelVendedor p j && lesionDelComprador p j) = true := by
  simp only [lesionDelVendedor, lesionDelComprador]
  by_cases h1 : 2 * p < j
  · have : ¬ 2 * j < p := by omega
    simp [h1, this]
  · simp [h1]

/-! ## Arts. 1831, 1832, 1833 y 1836: cuándo procede la acción -/

/-- Art. 1831: "No habrá lugar a la acción rescisoria por lesión enorme en las
ventas de bienes muebles, ni en las que se hubieren hecho por ministerio de la
justicia." Art. 1833: "Perdida la cosa en poder del comprador, no habrá
derecho, por una ni por otra parte, para la rescisión del contrato. Lo mismo
será si el comprador hubiere enajenado la cosa"; si la vendió por más de lo que
pagó, queda solo el reclamo del exceso (`reclamoPorReventa`). Art. 1836:
"La acción rescisoria por lesión enorme expira en cuatro años, contados desde la
fecha del contrato." Art. 1832: "Si se estipulare que no podrá intentarse la
acción rescisoria por lesión enorme, no valdrá la estipulación". La renuncia
pactada se recibe y no cambia nada. -/
def rescisionPorLesion (precio justoPrecio : Nat) (mueble porMinisterioDeLaJusticia cosaPerdidaOEnajenada : Bool)
    (mesesDesdeElContrato : Nat) (_renunciaPactada : Bool) : Bool :=
  !mueble && !porMinisterioDeLaJusticia && !cosaPerdidaOEnajenada && decide (mesesDesdeElContrato < 48) &&
    (lesionDelVendedor precio justoPrecio || lesionDelComprador precio justoPrecio)

/-- La renuncia a la acción no vale (Art. 1832). -/
theorem renuncia_no_vale (p j : Nat) (m jus per : Bool) (t : Nat) :
    rescisionPorLesion p j m jus per t true = rescisionPorLesion p j m jus per t false := rfl

/-- Un inmueble que vale US$ 100.000 vendido en US$ 45.000 hace tres años:
procede la rescisión. Vendido en US$ 50.000, no. -/
example : rescisionPorLesion (usd 45000) (usd 100000) false false false 36 true = true := by decide
example : rescisionPorLesion (usd 50000) (usd 100000) false false false 36 false = false := by decide

/-- La misma venta de un mueble, o pasados cuatro años: no procede. -/
example : rescisionPorLesion (usd 45000) (usd 100000) true false false 36 false = false := by decide
example : rescisionPorLesion (usd 45000) (usd 100000) false false false 48 false = false := by decide

/-! ## Art. 1830: completar el precio o restituir el exceso -/

/-- Art. 1830: el comprador podrá "completar el justo precio, con deducción de
una décima parte". Lo que tiene que pagar además del precio. -/
def complementoDelComprador (precio justoPrecio : Nat) : Nat :=
  justoPrecio - justoPrecio / 10 - precio

/-- Art. 1830: el vendedor podrá "restituir el exceso del precio recibido sobre
el justo precio, aumentando en una décima parte." Lo que tiene que devolver. -/
def restitucionDelVendedor (precio justoPrecio : Nat) : Nat :=
  precio - (justoPrecio + justoPrecio / 10)

/-- Completado el precio, el vendedor ya no sufre lesión. -/
theorem complemento_quita_la_lesion (p j : Nat) (h : lesionDelVendedor p j = true) :
    lesionDelVendedor (p + complementoDelComprador p j) j = false := by
  simp only [lesionDelVendedor, complementoDelComprador] at h ⊢
  have := of_decide_eq_true h
  exact decide_eq_false (by omega)

/-- Restituido el exceso, el comprador ya no sufre lesión. -/
theorem restitucion_quita_la_lesion (p j : Nat) (h : lesionDelComprador p j = true) :
    lesionDelComprador (p - restitucionDelVendedor p j) j = false := by
  simp only [lesionDelComprador, restitucionDelVendedor] at h ⊢
  have := of_decide_eq_true h
  exact decide_eq_false (by omega)

/-- Vendido en US$ 45.000 lo que vale US$ 100.000: el comprador completa
US$ 45.000 y paga en total US$ 90.000. -/
example : complementoDelComprador (usd 45000) (usd 100000) = usd 45000 := by decide

/-- Comprado en US$ 250.000 lo que vale US$ 100.000: el vendedor devuelve
US$ 140.000 y se queda con US$ 110.000. -/
example : restitucionDelVendedor (usd 250000) (usd 100000) = usd 140000 := by decide

/-- Art. 1833: si el comprador vendió la cosa "por más de lo que había pagado
por ella", el primer vendedor puede "reclamar este exceso, pero sólo hasta el
justo valor de la cosa, con deducción de una décima parte." -/
def reclamoPorReventa (pagado reventa justoPrecio : Nat) : Nat :=
  min (reventa - pagado) (justoPrecio - justoPrecio / 10)

theorem reclamo_tope (p r j : Nat) : reclamoPorReventa p r j ≤ j - j / 10 := Nat.min_le_right _ _

example : reclamoPorReventa (usd 40000) (usd 70000) (usd 100000) = usd 30000 := by decide
example : reclamoPorReventa (usd 40000) (usd 200000) (usd 100000) = usd 90000 := by decide

end LeyesEcuador.CodigoCivil
