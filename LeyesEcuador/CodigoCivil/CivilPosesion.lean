import LeyesEcuador.CodigoCivil.Personas
import LeyesEcuador.CodigoCivil.CivilPrescripcionReglas

/-!
# Posesión: calidades, adquisición, suma y pérdida (Código Civil, Arts. 717 a 746 y 2400)

Autor: Daniel Sánchez

> Art. 715: "Posesión es la tenencia de una cosa determinada con ánimo de señor o dueño"

El tiempo se cuenta en meses completos (I-1505) o en días numerados.

Lean prueba que se puede ser poseedor regular de mala fe (Art. 717), que sumar la posesión de los
antecesores nunca acorta el tiempo pero sí arrastra sus vicios (Arts. 732 y 2400), que mientras
subsista la inscripción nadie más adquiere la posesión del inmueble (Art. 743) y que recuperar
legalmente la posesión conserva el tiempo anterior (Arts. 746 y 2402).
-/

namespace LeyesEcuador.CodigoCivil.PosesionReglas

open LeyesEcuador.CodigoCivil

/-! ## Arts. 717 a 723: posesión regular -/

/-- Títulos que se alegan para poseer. -/
inductive TituloPosesorio where
  /-- Art. 718: "Son constitutivos de dominio la ocupación, la accesión y la prescripción." -/
  | constitutivo
  /-- Art. 718: "Son translaticios de dominio los que, por su naturaleza, sirven para transferirlo como la
  venta, la permuta, la donación entre vivos." -/
  | translativo
  /-- Art. 718: "Las sentencias judiciales sobre derechos litigiosos no forman nuevo título"; tampoco la
  transacción que solo reconoce derechos. -/
  | declarativo
  /-- Art. 719, numeral 1. -/
  | falsificado
  /-- Art. 719, numeral 2: "El conferido por una persona como mandatario o representante legal de otra, sin
  serlo". -/
  | falsoMandatario
  /-- Art. 719, numeral 3: "El que adolece de un vicio de nulidad". -/
  | nulo
  /-- Art. 719, numeral 4: el meramente putativo; dice si hubo posesión efectiva judicial o reconocimiento
  judicial del acto testamentario. -/
  | putativo (reconocidoJudicialmente : Bool)
  deriving DecidableEq, Repr

/-- Art. 719: no es justo título el falsificado, el de un falso representante, el nulo ni "El meramente
putativo, como el del heredero aparente que no es en realidad heredero". Pero al heredero putativo con
posesión efectiva "por disposición judicial" esta le sirve de justo título. -/
def esJustoTitulo : TituloPosesorio → Bool
  | .constitutivo | .translativo => true
  | .putativo r => r
  | _ => false

/-- Art. 721: "El justo error, en materia de hecho, no se opone a la buena fe. Pero el error, en materia de
derecho, constituye una presunción de mala fe, que no admite prueba en contrario." Art. 722: "La buena fe se
presume, excepto en los casos en que la ley establece la presunción contraria. En todos los demás la mala fe
deberá probarse." -/
def seTieneBuenaFe (errorDeDerecho malaFeProbada : Bool) : Bool := !errorDeDerecho && !malaFeProbada

/-- Una posesión según el Art. 717. -/
structure Adquisicion where
  titulo : TituloPosesorio
  buenaFeAlAdquirir : Bool
  buenaFeAhora : Bool
  huboTradicion : Bool
  deriving DecidableEq, Repr

/-- Art. 717: "Se llama posesión regular la que procede de justo título y ha sido adquirida de buena fe,
aunque la buena fe no subsista después de adquirida la posesión." "Si el título es translativo de dominio, es
también necesaria la tradición." -/
def posesionRegular (a : Adquisicion) : Bool :=
  esJustoTitulo a.titulo && a.buenaFeAlAdquirir && (a.titulo != .translativo || a.huboTradicion)

/-- Art. 717: "Se puede ser, por consiguiente, poseedor regular y poseedor de mala fe, como viceversa el
poseedor de buena fe puede ser poseedor irregular." Art. 723: la irregular es la que "carece de uno o más de
los requisitos señalados en el Art. 717." -/
theorem regular_y_mala_fe :
    (∃ a : Adquisicion, posesionRegular a = true ∧ a.buenaFeAhora = false) ∧
    (∃ a : Adquisicion, posesionRegular a = false ∧ a.buenaFeAhora = true) :=
  ⟨⟨⟨.translativo, true, false, true⟩, by decide⟩, ⟨⟨.nulo, true, true, true⟩, by decide⟩⟩

/-- Art. 717: "La posesión de una cosa a ciencia y paciencia del que se obligó a entregarla, hará presumir la
tradición; a menos que ésta haya debido efectuarse por la inscripción del título." -/
def sePresumeLaTradicion (aCienciaYPaciencia requiereInscripcion : Bool) : Bool :=
  aCienciaYPaciencia && !requiereInscripcion

/-! ## Arts. 724, 726 y 727: posesión viciosa -/

/-- Cómo se entró o se ejerce la posesión. -/
structure Entrada where
  fuerzaPorSiOPorAgentes : Bool := false
  /-- Fuerza de otro ratificada después (Art. 727). -/
  fuerzaRatificada : Bool := false
  /-- Entró en ausencia del dueño y lo repelió al volver (Art. 726). -/
  repelioAlDueñoQueVolvio : Bool := false
  ocultaAQuienPuedeOponerse : Bool := false
  deriving DecidableEq, Repr

/-- Art. 726: "El que, en ausencia del dueño, se apodera de la cosa, y volviendo el dueño le repele, es también
poseedor violento." Art. 727: da igual "que la violencia se ejecute por una persona o por sus agentes", o que
se ratifique "expresa o tácitamente." -/
def esViolenta (e : Entrada) : Bool :=
  e.fuerzaPorSiOPorAgentes || e.fuerzaRatificada || e.repelioAlDueñoQueVolvio

/-- Art. 724: "Son posesiones viciosas la violenta y la clandestina." Art. 728: es clandestina "la que se
ejerce ocultándola a los que tienen derecho para oponerse a ella." -/
def esViciosa (e : Entrada) : Bool := esViolenta e || e.ocultaAQuienPuedeOponerse

/-! ## Arts. 732, 733, 734 y 2400: tiempo de posesión -/

/-- Posesión de una persona: meses y si fue viciosa. -/
structure Tramo where
  meses : Nat
  viciosa : Bool
  deriving DecidableEq, Repr

/-- Art. 732: la posesión del sucesor empieza en él "a menos que quiera añadir la de su antecesor a la suya;
pero, en tal caso, se la apropia con sus calidades y vicios." "Podrá agregarse, en los mismos términos, a la
posesión propia la de una serie no interrumpida de antecesores." Art. 2400: "el tiempo del antecesor puede o no
agregarse al tiempo del sucesor". La lista son los antecesores que decide agregar, sin saltarse ninguno. -/
def sumarPosesiones (propia : Tramo) (antecesores : List Tramo) : Tramo :=
  antecesores.foldl (fun t a => ⟨t.meses + a.meses, t.viciosa || a.viciosa⟩) propia

theorem sumar_no_acorta (p : Tramo) (l : List Tramo) : p.meses ≤ (sumarPosesiones p l).meses := by
  induction l generalizing p with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.le_trans (Nat.le_add_right _ _) (ih ⟨p.meses + a.meses, _⟩)

/-- Agregar al antecesor violento completa el tiempo pero vicia la posesión. -/
example : sumarPosesiones ⟨36, false⟩ [⟨24, false⟩] = ⟨60, false⟩ ∧
    sumarPosesiones ⟨36, false⟩ [⟨24, false⟩, ⟨60, true⟩] = ⟨120, true⟩ := by decide

/-- Art. 733: el partícipe "se entenderá haber poseído exclusivamente la parte que por la división le cupiere,
durante todo el tiempo de la indivisión." -/
def posesionTrasLaParticion (mesesDeIndivision mesesExclusivos : Nat) : Nat :=
  mesesDeIndivision + mesesExclusivos

/-- Art. 733: la enajenación o gravamen que hizo solo subsiste sobre su parte; "si lo enajenado o gravado se
extendiere a más, no subsistirá la enajenación o gravamen, en cuanto al exceso, contra la voluntad de los
respectivos adjudicatarios." Superficie que subsiste. -/
def enajenacionQueSubsiste (enajenado enajenadoDentroDeSuParte : Nat) (consienten : Bool) : Nat :=
  if consienten then enajenado else min enajenado enajenadoDentroDeSuParte

/-- Art. 734: "Si alguno prueba haber poseído anteriormente, y posee actualmente, se presume la posesión en el
tiempo intermedio." Meses que se presumen. -/
def mesesPresumidos (mesProbado mesActual : Nat) (poseeActualmente : Bool) : Nat :=
  if poseeActualmente then mesActual - mesProbado else 0

/-! ## Arts. 736 a 739: adquirir la posesión -/

/-- Art. 736: tomada por mandatario o representante, la posesión "principia en el mismo acto, aún sin su
conocimiento." Tomada por otro, solo existe si la conoce y acepta; "pero se retrotraerá su posesión al momento
en que fue tomada a su nombre." -/
def poseeDesde (diaDelActo : Nat) (esMandatario conoceYAcepta : Bool) : Option Nat :=
  if esMandatario || conoceYAcepta then some diaDelActo else none

/-- Art. 737: la posesión de la herencia se adquiere "desde el momento en que es deferida, aunque el heredero lo
ignore. El que válidamente repudia una herencia se entiende no haberla poseído jamás." -/
def poseeLaHerenciaDesde (diaDeLaDelacion : Nat) (repudioValido : Bool) : Option Nat :=
  if repudioValido then none else some diaDeLaDelacion

/-- Art. 738: los que no administran lo suyo adquieren sin autorización la posesión "de una cosa mueble, con tal
que concurran en ello la voluntad y la aprehensión material o legal". Las personas con demencia "y los infantes
son incapaces de adquirir por su voluntad la posesión, sea para sí mismos o para otros." Art. 739: si la
tradición se hace por inscripción, "nadie podrá adquirir la posesión de ella sino por este medio." -/
def adquierePosesion (edad : Nat) (demencia requiereInscripcion inscrita : Bool) : Bool :=
  !esInfante edad && !demencia && (!requiereInscripcion || inscrita)

example : adquierePosesion 6 false false false = false ∧ adquierePosesion 10 false false false = true ∧
    adquierePosesion 40 false true false = false := by decide

/-! ## Arts. 740 a 746: conservar y perder la posesión -/

/-- Lo que le pasa a la posesión. -/
inductive Suceso where
  /-- Art. 740: arriendo, comodato, prenda, depósito o usufructo. -/
  | cedeLaTenencia
  /-- Art. 742: no sabe dónde está el mueble, que sigue en su poder. -/
  | ignoraElParadero
  /-- Arts. 741 y 744: otro se apodera de la cosa con ánimo de hacerla suya. -/
  | otroSeApodera
  /-- Art. 745: el que la tiene en su nombre se da por dueño. -/
  | elTenedorSeDaPorDueño
  /-- Art. 745: ese tenedor la enajena a su propio nombre; dice si el adquirente inscribió. -/
  | elTenedorLaEnajena (inscribio : Bool)
  /-- Art. 743: "Para que cese la posesión inscrita es necesario que la inscripción se cancele". -/
  | seCancelaLaInscripcion
  deriving DecidableEq, Repr

/-- Art. 740: el poseedor conserva la posesión "aunque transfiera la tenencia de la cosa". Art. 741: "Se deja de
poseer una cosa desde que otro se apodera de ella con ánimo de hacerla suya". Art. 742: la del mueble no se
pierde "mientras se halla bajo el poder del poseedor". Art. 743: "Mientras subsista la inscripción, el que se
apodera de la cosa a que se refiere el título inscrito, no adquiere posesión de ella, ni da fin a la posesión
existente." Art. 744: si el título no está inscrito, "el que tenía la posesión la pierde." Art. 745: si el
tenedor la usurpa no se pierde "a menos que el usurpador enajene a su propio nombre la cosa"; con título
inscrito, tampoco "sin la competente inscripción." -/
def pierdeLaPosesion (tituloInscrito : Bool) : Suceso → Bool
  | .cedeLaTenencia | .ignoraElParadero | .elTenedorSeDaPorDueño => false
  | .otroSeApodera => !tituloInscrito
  | .elTenedorLaEnajena inscribio => !tituloInscrito || inscribio
  | .seCancelaLaInscripcion => tituloInscrito

/-- El poseedor inscrito solo pierde la posesión por otra inscripción o por la cancelación de la suya. -/
theorem la_inscripcion_protege (s : Suceso) (h : pierdeLaPosesion true s = true) :
    s = .elTenedorLaEnajena true ∨ s = .seCancelaLaInscripcion := by
  cases s with
  | elTenedorLaEnajena b => cases b <;> simp_all [pierdeLaPosesion]
  | _ => simp_all [pierdeLaPosesion]

/-- Art. 746: "El que recupera legalmente la posesión perdida, se entenderá haberla tenido durante todo el tiempo
intermedio." -/
def mesesPoseidos (antes intermedio despues : Nat) (recuperadaLegalmente : Bool) : Nat :=
  if recuperadaLegalmente then antes + intermedio + despues else despues

/-- Sin tiempo intermedio que añadir, el Art. 2402 da la misma cuenta desde la prescripción: recobrar
legalmente la cosa conserva lo anterior y perderla lo borra. -/
theorem como_el_art_2402 (a d : Nat) (r : Bool) :
    mesesPoseidos a 0 d r = PrescripcionReglas.mesesUtiles a d (.entroOtro r) := by
  cases r <;> simp [mesesPoseidos, PrescripcionReglas.mesesUtiles]

end LeyesEcuador.CodigoCivil.PosesionReglas
