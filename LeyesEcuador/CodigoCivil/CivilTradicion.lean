/-!
# Tradición e inscripción de los derechos reales (Código Civil, Arts. 686 a 714)

Autor: Daniel Sánchez

> Art. 686: "La tradición es un modo de adquirir el dominio de las cosas, y consiste en la
> entrega que el dueño hace de ellas a otro"

Los días y los cantones son números.

Lean prueba que la ratificación repone la tradición al día en que se hizo (Arts. 688 y 689), que
no pagar el precio no impide que el comprador sea dueño salvo reserva de dominio (Art. 696) y que
cuando hay varios herederos, ninguno puede vender solo un inmueble sin inscribir la partición
(Art. 704).
-/

namespace LeyesEcuador.CodigoCivil.Tradicion

/-! ## Arts. 688 a 695: validez de la tradición -/

/-- Sobre qué recae el error (Arts. 692 y 693). -/
inductive Error where
  | ninguno
  | identidadDeLaEspecie
  | persona
  | soloElNombre
  | titulo
  deriving DecidableEq, Repr

/-- Art. 692: para la validez se requiere "que no se padezca error en cuanto a la identidad de la especie
que debe entregarse, o de la persona a quien se le hace la entrega, ni en cuanto al título. Si se yerra
sólo en el nombre, es válida la tradición." Art. 693: "El error en el título invalida la tradición". Art.
694: si actúan mandatarios o representantes, "el error de éstos la invalida." -/
def errorInvalida : Error → Bool
  | .ninguno | .soloElNombre => false
  | _ => true

/-- Lo que se mira en una tradición. -/
structure Entrega where
  /-- Art. 688: "debe ser hecha voluntariamente por el tradente o por su representante." -/
  voluntadDelTradente : Bool := true
  /-- Art. 689: "requiere también el consentimiento del adquirente o de su representante." -/
  consentimientoDelAdquirente : Bool := true
  /-- Art. 690: los mandatarios y representantes obran "dentro de los límites de su mandato o de su
  representación legal." -/
  dentroDelMandato : Bool := true
  /-- Art. 691: "se requiere un título translativo de dominio", válido respecto de quien lo recibe. -/
  tituloTranslativoValido : Bool := true
  error : Error := .ninguno
  /-- Art. 695: "Si la ley exige solemnidades especiales para la enajenación, no se transfiere sin ellas el
  dominio." -/
  solemnidades : Bool := true
  deriving DecidableEq, Repr

/-- Arts. 688 a 695: la tradición vale cuando se cumplen todos los requisitos. -/
def valida (e : Entrega) : Bool :=
  e.voluntadDelTradente && e.consentimientoDelAdquirente && e.dentroDelMandato &&
    e.tituloTranslativoValido && !errorInvalida e.error && e.solemnidades

example : valida {} = true ∧ valida { error := .soloElNombre } = true ∧
    valida { error := .titulo } = false ∧ valida { tituloTranslativoValido := false } = false := by decide

/-- Arts. 688 y 689: la tradición inválida por falta de voluntad "se valida retroactivamente por la
ratificación" de quien podía darla. Día desde el que vale: el de la entrega, aunque se ratifique después. -/
def valeDesde (diaDeLaEntrega : Nat) (huboVoluntad : Bool) (ratificacion : Option Nat) : Option Nat :=
  if huboVoluntad || ratificacion.isSome then some diaDeLaEntrega else none

theorem ratificar_equivale_a_haber_querido (d r : Nat) :
    valeDesde d false (some r) = valeDesde d true none := rfl

example : valeDesde 10 false none = none := by decide

/-! ## Arts. 696, 697 y 698: condición, precio y cosa ajena -/

/-- Art. 696: "Verificada la entrega por el vendedor, se transfiere el dominio de la cosa vendida, aunque no
se haya pagado el precio, a menos que el vendedor se haya reservado el dominio hasta el pago, o hasta el
cumplimiento de una condición." -/
def compradorEsDueño (entregada reservaDeDominio pagadoOCondicionCumplida : Bool) : Bool :=
  entregada && (!reservaDeDominio || pagadoOCondicionCumplida)

theorem sin_reserva_no_importa_el_pago (e p : Bool) :
    compradorEsDueño e false p = e := by cases e <;> cases p <;> rfl

/-- Art. 697: "Se puede pedir la tradición de todo aquello que se deba, desde que no haya plazo pendiente
para su pago; salvo que intervenga disposición judicial en contrario." -/
def puedePedirLaEntrega (plazoPendiente ordenJudicialEnContrario : Bool) : Bool :=
  !plazoPendiente && !ordenJudicialEnContrario

/-- Art. 698: si el tradente no es dueño no se adquieren "otros derechos que los transmisibles del mismo
tradente"; "Pero si el tradente adquiere después el dominio, se entenderá haberse éste transferido desde el
momento de la tradición." Día desde el que el adquirente es dueño. -/
def dueñoDesde (diaDeLaEntrega : Nat) (tradenteAdquirioElDia : Option Nat) : Option Nat :=
  tradenteAdquirioElDia.map fun _ => diaDeLaEntrega

example : dueñoDesde 10 (some 5) = some 10 ∧ dueñoDesde 10 (some 50) = some 10 ∧
    dueñoDesde 10 none = none := by decide

/-! ## Arts. 700 a 702, 713 y 714: cómo se hace -/

/-- Medios de la tradición de una cosa mueble (Art. 700). -/
inductive MedioMueble where
  | aprehension
  | mostrarla
  | entregaDeLasLlaves
  | encargoDePonerlaADisposicion
  /-- Numeral 5: título de enajenación conferido a quien ya tiene la cosa, o al revés. -/
  | porElMeroContrato
  /-- Cualquier otro, como el simple acuerdo de venta sobre una cosa que nadie tiene ni muestra. -/
  | otro
  deriving DecidableEq, Repr

/-- Art. 700: la tradición de un mueble se hace "significando una de las partes a la otra que le transfiere el
dominio, y verificando esta transferencia por uno de los medios siguientes". Son cinco. -/
def tradicionDeMueble (significaTransferir : Bool) (m : MedioMueble) : Bool :=
  significaTransferir && m != .otro

/-- Lo que se transfiere. -/
inductive Objeto where
  | mueble
  /-- Art. 701: frutos o piedras que se toman del predio con permiso del dueño. -/
  | partesDelPredio
  | inmueble
  | derechoRealSobreInmueble
  | hipoteca
  | servidumbre
  | creditoPersonal
  deriving DecidableEq, Repr

/-- Acto con que se hace la tradición. -/
inductive Forma where
  | entrega
  | separacion
  | inscripcion
  | entregaDelTitulo
  deriving DecidableEq, Repr

/-- Art. 701: "la tradición se efectúa en el momento de la separación de estos objetos." Art. 702: "Se
efectuará la tradición del dominio de bienes raíces por la inscripción del título en el libro correspondiente
del Registro de la Propiedad."; igual la del usufructo, uso, habitación, servidumbre e hipoteca. Art. 713: la
servidumbre, por la inscripción de la escritura "en que el tradente exprese constituirlo, y el adquirente
aceptarlo." Art. 714: los derechos personales, "por la entrega del título, hecha por el cedente al
cesionario." -/
def forma : Objeto → Forma
  | .mueble => .entrega
  | .partesDelPredio => .separacion
  | .inmueble | .derechoRealSobreInmueble | .hipoteca | .servidumbre => .inscripcion
  | .creditoPersonal => .entregaDelTitulo

/-- Art. 712: los títulos que deben inscribirse "no darán o transferirán la posesión efectiva del respectivo
derecho, mientras la inscripción no se efectúe". -/
def daPosesionEfectiva (o : Objeto) (inscrito : Bool) : Bool := forma o != .inscripcion || inscrito

example : daPosesionEfectiva .inmueble false = false ∧ daPosesionEfectiva .mueble false = true := by decide

/-! ## Arts. 703, 704 y 709: el registro -/

/-- Art. 703: el título se inscribe "en el registro del cantón en que esté situado el inmueble; y si éste, por
su situación, pertenece a varios cantones, deberá hacerse la inscripción en el registro de cada uno de
ellos." Si el título es de varios inmuebles, en los de todos. Cada inmueble es la lista de sus cantones. -/
def registros (inmuebles : List (List Nat)) : List Nat := inmuebles.flatten.eraseDups

/-- Dos fincas, una entre los cantones 1 y 2 y otra en el 2: dos inscripciones. -/
example : registros [[1, 2], [2]] = [1, 2] := by decide

/-- Inscripciones hechas en una sucesión con inmuebles. -/
structure InscripcionesDeLaHerencia where
  hayTestamento : Bool
  testamentoInscrito : Bool
  /-- Numeral 2: las de los incisos 1 y 2 del Art. 703. -/
  inmueblesInscritos : Bool
  /-- Numeral 3: la del acto de partición. -/
  particionInscrita : Bool
  deriving DecidableEq, Repr

/-- Art. 704: la posesión legal no habilita para disponer de un inmueble "mientras no preceda: 1. La
inscripción del testamento, si lo hubiere" y las inscripciones del Art. 703. "En virtud de ellas podrán los
herederos disponer de consuno de los inmuebles hereditarios". -/
def disponenDeConsuno (i : InscripcionesDeLaHerencia) : Bool :=
  (!i.hayTestamento || i.testamentoInscrito) && i.inmueblesInscritos

/-- Art. 704: sin la inscripción de la partición "no podrá el heredero disponer por sí solo de los inmuebles
hereditarios que en la partición le hayan cabido." Se aplica cuando hay varios herederos. El heredero único
no tiene con quién partir: le basta `disponenDeConsuno`. -/
def disponeSolo (i : InscripcionesDeLaHerencia) : Bool := disponenDeConsuno i && i.particionInscrita

theorem solo_exige_mas_que_juntos (i : InscripcionesDeLaHerencia) (h : disponeSolo i = true) :
    disponenDeConsuno i = true ∧ i.particionInscrita = true := by
  simpa [disponeSolo] using h

/-- Art. 709: para transferir entre vivos una finca nunca inscrita, el registrador exige constancia del aviso
"por un periódico del cantón, si lo hubiere, y por carteles que se hayan fijado en tres de los parajes más
frecuentados del cantón." -/
def puedeInscribirseLaPrimeraVez (hayPeriodico avisoEnPeriodico : Bool) (carteles : Nat) : Bool :=
  (!hayPeriodico || avisoEnPeriodico) && decide (3 ≤ carteles)

example : puedeInscribirseLaPrimeraVez false false 3 = true ∧
    puedeInscribirseLaPrimeraVez true true 2 = false := by decide

end LeyesEcuador.CodigoCivil.Tradicion
