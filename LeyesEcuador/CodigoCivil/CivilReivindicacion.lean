import LeyesEcuador.CodigoCivil.CivilFideicomiso

/-!
# Reivindicación y prestaciones mutuas (Código Civil, Arts. 933 a 958)

Autor: Daniel Sánchez

> Art. 957: "La buena o mala fe del poseedor se refiere, relativamente a los frutos, al tiempo de la
> percepción, y relativamente a las expensas y mejoras, al tiempo en que fueron hechas."

Los montos están en centavos y se redondean hacia abajo (I-01).

Lean prueba que el poseedor de mala fe nunca devuelve menos frutos que el de buena fe (Art. 951), que la
citación con la demanda iguala a los dos en las mejoras posteriores (Arts. 953 y 954) y que el
reivindicador que elige lo más barato paga por la mejora útil el menor de los dos valores (Art. 953).
-/

namespace LeyesEcuador.CodigoCivil.Reivindicacion

open LeyesEcuador.CodigoCivil

/-! ## Arts. 933 a 939: cuándo procede -/

/-- Lo que se quiere reivindicar. -/
inductive Objeto where
  /-- Cosa corporal singular, raíz o mueble. -/
  | cosaSingular
  /-- Art. 936: "una cuota determinada proindiviso, de una cosa singular." -/
  | cuotaProindiviso
  /-- Art. 935: otro derecho real. -/
  | otroDerechoReal
  | derechoDeHerencia
  deriving DecidableEq, Repr

/-- Art. 934: "Pueden reivindicarse las cosas corporales, raíces y muebles." Art. 935: "Los otros derechos reales pueden
reivindicarse como el dominio, excepto el derecho de herencia." Art. 936: cabe por una cuota determinada. -/
def reivindicable : Objeto → Bool
  | .derechoDeHerencia => false
  | _ => true

/-- Quién demanda. -/
inductive Actor where
  /-- Art. 937: "la propiedad plena o nuda, absoluta o fiduciaria de la cosa." -/
  | dueño
  /-- Art. 938: perdió la posesión regular y podía ganar la cosa por prescripción. -/
  | poseedorRegularQueLaPerdio
  | otro
  deriving DecidableEq, Repr

/-- Quién la tiene. -/
structure Demandado where
  esElVerdaderoDueño : Bool
  /-- Posee con igual o mejor derecho que el actor. -/
  igualOMejorDerecho : Bool
  poseeActualmente : Bool
  /-- Art. 944: poseía de mala fe y dejó de poseer por su hecho o culpa, o de buena fe y perdió la cosa por su culpa en el
  juicio. -/
  dejoDePoseerPorSuCulpa : Bool
  deriving DecidableEq, Repr

/-- Art. 933: la acción es del dueño "de una cosa singular, de que no está en posesión". Art. 938: se da "aunque no se pruebe
dominio, al que ha perdido la posesión regular de la cosa, y se hallaba en el caso de poderla ganar por prescripción. Pero no
valdrá, ni contra el verdadero dueño, ni contra el que posea con igual o mejor derecho." Art. 939: "La acción de dominio se
dirige contra el actual poseedor." Art. 944: contra el que poseía de mala fe, "y por hecho o culpa suya ha dejado de
poseer, podrá intentarse la acción de dominio, como si actualmente poseyese." -/
def procede (o : Objeto) (a : Actor) (elActorPosee : Bool) (d : Demandado) : Bool :=
  reivindicable o && !elActorPosee && (d.poseeActualmente || d.dejoDePoseerPorSuCulpa) &&
    match a with
    | .dueño => !d.esElVerdaderoDueño
    | .poseedorRegularQueLaPerdio => !d.esElVerdaderoDueño && !d.igualOMejorDerecho
    | .otro => false

/-- El poseedor regular vence al usurpador, pero no al dueño. -/
example : procede .cosaSingular .poseedorRegularQueLaPerdio false ⟨false, false, true, false⟩ = true ∧
    procede .cosaSingular .poseedorRegularQueLaPerdio false ⟨true, true, true, false⟩ = false ∧
    procede .derechoDeHerencia .dueño false ⟨false, false, true, false⟩ = false := by decide

/-- Art. 934: si el poseedor compró la cosa mueble "en una feria, tienda, almacén, u otro establecimiento industrial en que se
vendan cosas muebles de la misma clase", no la restituye "si no se le reembolsa lo que haya dado por ella y lo que haya gastado
en repararla y mejorarla." Lo que paga el dueño para recobrarla. -/
def reembolsoAlComprador (compradaEnEstablecimiento : Bool) (precio reparacionesYMejoras : Nat) : Nat :=
  if compradaEnEstablecimiento then precio + reparacionesYMejoras else 0

/-! ## Arts. 942 y 943: contra el que enajenó y contra los herederos -/

/-- Art. 942: la acción cabe contra el que enajenó la cosa "para la restitución de lo que haya recibido por ella, siempre que, por
haberla enajenado, se haya hecho imposible o difícil su persecución; y si la enajenó a sabiendas de que era ajena, para la
indemnización de todo perjuicio." -/
def debeElEnajenador (recibido perjuicios : Nat) (persecucionDificil aSabiendas : Bool) : Nat :=
  (if persecucionDificil then recibido else 0) + if aSabiendas then perjuicios else 0

example : debeElEnajenador (usd 900) (usd 300) true false = usd 900 ∧
    debeElEnajenador (usd 900) (usd 300) true true = usd 1200 := by decide

/-- Art. 943: las prestaciones del poseedor por frutos o deterioros "pasan a los herederos de éste, a prorrata de sus cuotas
hereditarias." -/
def prestacionesPorHeredero (prestaciones : Nat) (cuotas : List Nat) : List Nat := repartir prestaciones cuotas

example : prestacionesPorHeredero (usd 900) [2, 1] = [usd 600, usd 300] := by decide

/-! ## Arts. 948 y 949: restitución -/

/-- Art. 948: si la cosa fue secuestrada, "pagará el actor al secuestre los gastos de custodia y conservación, y tendrá derecho
para que el poseedor de mala fe se los reembolse." Carga final del actor. -/
def cargaDelActorPorElSecuestro (gastos : Nat) (poseedorDeMalaFe : Bool) : Nat :=
  if poseedorDeMalaFe then 0 else gastos

/-- Lo que acompaña a la cosa restituida. -/
inductive Accesorio where
  /-- Inmueble por conexión con la heredad. -/
  | inmueblePorConexion
  | llavesDelEdificio
  /-- Títulos que conciernen a la cosa; dice si están en manos del poseedor. -/
  | titulos (enManosDelPoseedor : Bool)
  /-- Otra cosa; dice si estuvo en la demanda y en la sentencia. -/
  | otraCosa (enLaDemandaYSentencia : Bool)
  deriving DecidableEq, Repr

/-- Art. 949: se comprenden las cosas "que se reputan como inmuebles por su conexión con ellas"; "Las otras no serán comprendidas
en la restitución, si no lo hubieren sido en la demanda y sentencia". "En la restitución de un edificio se comprende la de sus
llaves." En toda cosa, la de los títulos "si se hallan en manos del poseedor." -/
def seComprende : Accesorio → Bool
  | .inmueblePorConexion | .llavesDelEdificio => true
  | .titulos b | .otraCosa b => b

/-! ## Arts. 950 y 951: deterioros y frutos -/

/-- Art. 950: el poseedor de mala fe responde de los deterioros "que por su hecho o culpa ha sufrido la cosa." El de buena fe no
responde "sino en cuanto se hubiere aprovechado de ello". -/
def respondePorDeterioros (malaFe : Bool) (porSuCulpa aprovechado : Nat) : Nat :=
  if malaFe then porSuCulpa else aprovechado

/-- Frutos de un período en que la fe fue la misma. -/
structure Frutos where
  percibidos : Nat
  /-- Lo que el dueño hubiera podido percibir además "con mediana inteligencia y actividad". -/
  pudoPercibirElDueño : Nat
  /-- "los gastos ordinarios que ha invertido en producirlos." -/
  gastosOrdinarios : Nat
  deriving DecidableEq, Repr

/-- Art. 951: el poseedor de mala fe restituye los frutos, "y no solamente los percibidos, sino los que el dueño hubiera podido
percibir con mediana inteligencia y actividad, teniendo la cosa en su poder." -/
def frutosALaMalaFe (f : Frutos) : Nat := f.percibidos + f.pudoPercibirElDueño - f.gastosOrdinarios

/-- Art. 951: "El poseedor de buena fe no está obligado a la restitución de los frutos percibidos antes de la citación con la
demanda. En cuanto a los percibidos después, estará sujeto a las reglas de los dos incisos anteriores." -/
def frutosQueRestituye (malaFe : Bool) (antesDeLaCitacion despues : Frutos) : Nat :=
  (if malaFe then frutosALaMalaFe antesDeLaCitacion else 0) + frutosALaMalaFe despues

theorem la_mala_fe_no_restituye_menos (a d : Frutos) :
    frutosQueRestituye false a d ≤ frutosQueRestituye true a d := by
  simp only [frutosQueRestituye, Bool.false_eq_true, ↓reduceIte]
  omega

example : frutosQueRestituye false ⟨usd 500, usd 100, usd 50⟩ ⟨usd 200, 0, usd 20⟩ = usd 180 ∧
    frutosQueRestituye true ⟨usd 500, usd 100, usd 50⟩ ⟨usd 200, 0, usd 20⟩ = usd 730 := by decide

/-! ## Arts. 952 a 957: expensas y mejoras -/

/-- Expensa necesaria de conservación. -/
inductive ExpensaNecesaria where
  /-- Obra permanente: lo realmente necesario y lo que vale al restituir. -/
  | obraPermanente (necesario valorAlRestituir : Nat)
  /-- Sin resultado permanente, como la defensa judicial: lo gastado con mediana inteligencia y economía y lo que aprovechó al
  reivindicador. -/
  | sinObra (gastoPrudente aprovechado : Nat)
  deriving DecidableEq, Repr

/-- Art. 952: todo poseedor vencido cobra las expensas necesarias. Las obras permanentes, "en cuanto hubieren sido realmente
necesarias; pero reducidas a lo que valgan las obras al tiempo de la restitución." Las demás, "en cuanto aprovecharen al
reivindicador, y se hubieren hecho con mediana inteligencia y economía." -/
def abonoPorExpensa : ExpensaNecesaria → Nat
  | .obraPermanente c v | .sinObra c v => min c v

/-- La obra permanente se abona igual que al fiduciario (Art. 769). -/
theorem como_el_fiduciario (c v : Nat) :
    abonoPorExpensa (.obraPermanente c v) = Fideicomiso.reembolso (.obraMaterial c v) := rfl

/-- Una mejora que no era necesaria. -/
structure Mejora where
  /-- Lo que valen las obras al tiempo de la restitución. -/
  valorDeLasObras : Nat
  /-- Lo que por ellas vale más la cosa en ese tiempo. -/
  aumentoDelValor : Nat
  /-- Voluptuaria (Art. 955): de lujo o recreo, sin aumento o con uno insignificante. -/
  voluptuaria : Bool
  /-- Fe del poseedor cuando la hizo (Art. 957). -/
  malaFeAlHacerla : Bool
  hechaDespuesDeLaCitacion : Bool
  deriving DecidableEq, Repr

/-- Art. 953: al poseedor de buena fe se le abonan "las mejoras útiles, hechas antes de citársele con la demanda." Art. 954: el de
mala fe "no tendrá derecho a que se le abonen las mejoras útiles". Art. 955: las voluptuarias no se pagan "al poseedor de mala
ni de buena fe". -/
def seAbona (m : Mejora) : Bool := !m.voluptuaria && !m.malaFeAlHacerla && !m.hechaDespuesDeLaCitacion

/-- Art. 953: "El reivindicador elegirá entre el pago de lo que valgan al tiempo de la restitución las obras en que consisten las
mejoras, o el pago de lo que, en virtud de dichas mejoras, valiere más la cosa en dicho tiempo." -/
def pagoPorMejora (m : Mejora) (eligeElValorDeLasObras : Bool) : Nat :=
  if seAbona m then (if eligeElValorDeLasObras then m.valorDeLasObras else m.aumentoDelValor) else 0

theorem elige_lo_mas_barato (m : Mejora) (h : seAbona m = true) :
    ∃ e, pagoPorMejora m e = min m.valorDeLasObras m.aumentoDelValor := by
  by_cases hv : m.valorDeLasObras ≤ m.aumentoDelValor
  · exact ⟨true, by simp [pagoPorMejora, h, Nat.min_eq_left hv]⟩
  · exact ⟨false, by simp [pagoPorMejora, h, Nat.min_eq_right (Nat.le_of_not_le hv)]⟩

/-- Tras la citación, el de buena fe queda como el de mala fe. -/
theorem la_citacion_los_iguala (v a : Nat) (vol e : Bool) :
    pagoPorMejora ⟨v, a, vol, false, true⟩ e = pagoPorMejora ⟨v, a, vol, true, true⟩ e := by
  cases vol <;> rfl

/-- Una habitación que costó 5.000 y sube la finca en 3.000: el dueño paga 3.000 si elige bien; nada si el poseedor sabía que era
ajena. -/
example : pagoPorMejora ⟨usd 5000, usd 3000, false, false, false⟩ false = usd 3000 ∧
    pagoPorMejora ⟨usd 5000, usd 3000, false, true, false⟩ false = 0 := by decide

/-- Art. 954: si no se le abona, puede llevarse los materiales "siempre que pueda separarlos sin detrimento de la cosa
reivindicada, y que el propietario rehúse pagarle el precio que tendrían dichos materiales después de separados." Art. 956: hay
detrimento si la dejaría "en peor estado que antes de hacerse las mejoras; salvo en cuanto el poseedor vencido pudiere reponerla
inmediatamente a su estado anterior, y se allanare a ello." -/
def puedeLlevarseLosMateriales (m : Mejora) (quedaEnPeorEstado laReponeDeInmediato elDueñoPagaLosMateriales : Bool) : Bool :=
  !seAbona m && (!quedaEnPeorEstado || laReponeDeInmediato) && !elDueñoPagaLosMateriales

example : puedeLlevarseLosMateriales ⟨usd 100, 0, true, false, false⟩ true true false = true ∧
    puedeLlevarseLosMateriales ⟨usd 100, 0, true, false, false⟩ true false false = false := by decide

/-! ## Art. 958: retención -/

/-- Art. 958: "Cuando el poseedor vencido tuviere un saldo que reclamar en razón de expensas y mejoras, podrá retener la cosa hasta
que se verifique el pago, o se le asegure a su satisfacción." El saldo es lo que se le debe menos lo que él debe. -/
def saldoDelPoseedor (expensasYMejoras frutosYDeterioros : Nat) : Nat := expensasYMejoras - frutosYDeterioros

def puedeRetener (expensasYMejoras frutosYDeterioros pagado : Nat) (asegurado : Bool) : Bool :=
  !asegurado && decide (pagado < saldoDelPoseedor expensasYMejoras frutosYDeterioros)

example : puedeRetener (usd 500) (usd 700) 0 false = false ∧ puedeRetener (usd 900) (usd 700) (usd 100) false = true := by
  decide

end LeyesEcuador.CodigoCivil.Reivindicacion
