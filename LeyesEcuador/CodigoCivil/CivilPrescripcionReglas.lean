import LeyesEcuador.CodigoCivil.Prescripcion

/-!
# Renuncia, interrupción natural y requisitos de la prescripción (Código Civil, Arts. 2393 a 2419)

Autor: Daniel Sánchez

> Art. 2393: "El que quiera aprovecharse de la prescripción debe alegarla. El juez no
> puede declararla de oficio."

Los plazos están en `Prescripcion.lean`; aquí van las reglas que dicen cuándo corre, para
quién y qué la interrumpe. El tiempo se cuenta en meses completos (I-1505).

Lean prueba que la inundación del predio solo descuenta su duración mientras que la entrada
de otro poseedor borra el tiempo anterior (Art. 2402), y que un título de mera tenencia
necesita siempre los quince años de la extraordinaria (Art. 2410).
-/

namespace LeyesEcuador.CodigoCivil.PrescripcionReglas

open LeyesEcuador.CodigoCivil

/-! ## Arts. 2393 a 2396: alegación y renuncia -/

/-- Arts. 2394 y 2395: la prescripción se renuncia "pero sólo después de cumplida." "No puede
renunciar la prescripción sino el que puede enajenar." -/
def renunciaVale (cumplida puedeEnajenar : Bool) : Bool := cumplida && puedeEnajenar

/-- Art. 2393: "El que quiera aprovecharse de la prescripción debe alegarla. El juez no puede
declararla de oficio." -/
def juezLaDeclara (cumplida alegada renunciada puedeEnajenar : Bool) : Bool :=
  cumplida && alegada && !(renunciada && renunciaVale cumplida puedeEnajenar)

/-- Renunciar antes de cumplirla no impide alegarla después; ni la renuncia del que no puede
enajenar. -/
example : renunciaVale false true = false ∧ juezLaDeclara true true true false = true ∧
    juezLaDeclara true false false true = false := by decide

/-- Art. 2396: "El fiador podrá oponer al acreedor la prescripción renunciada por el principal
deudor." La renuncia no entra en la cuenta. -/
def fiadorPuedeOponerla (cumplida _renunciadaPorElDeudor : Bool) : Bool := cumplida

/-! ## Arts. 2402, 2404 y 2406: posesión no interrumpida -/

/-- Art. 2402: interrupción natural de la posesión. -/
inductive InterrupcionNatural where
  /-- Numeral 1: se hizo imposible el ejercicio de actos posesorios. Meses que duró. -/
  | ejercicioImposible (duracion : Nat)
  /-- Numeral 2: "Cuando se ha perdido la posesión por haber entrado en ella otra persona."
  Dice si la recobró legalmente. -/
  | entroOtro (recobradaLegalmente : Bool)
  deriving DecidableEq, Repr

/-- Art. 2402: la primera especie "no surte otro efecto que el de descontarse su duración"; la
segunda "hace perder todo el tiempo de la posesión anterior; a menos que se haya recobrado
legalmente la posesión". Meses útiles: los anteriores a la interrupción y los posteriores (que
en la primera especie incluyen los de la interrupción). -/
def mesesUtiles (antes despues : Nat) : InterrupcionNatural → Nat
  | .ejercicioImposible d => antes + (despues - d)
  | .entroOtro recobrada => if recobrada then antes + despues else despues

theorem perder_la_posesion_es_peor (a b : Nat) :
    mesesUtiles a b (.entroOtro false) ≤ mesesUtiles a b (.entroOtro true) := by
  simp [mesesUtiles]

/-- Tres años antes y tres después, con uno de inundación: cinco años. Si entró otro, solo
cuentan los tres últimos. -/
example : mesesUtiles 36 36 (.ejercicioImposible 12) = 60 ∧
    mesesUtiles 36 36 (.entroOtro false) = 36 := by decide

/-- Art. 2404: si la propiedad es común, "todo lo que interrumpe la prescripción respecto de una
de ellas, la interrumpe también respecto de las otras." Una marca por comunero. -/
def interrumpidaParaTodos (interrumpioCadaUno : List Bool) : Bool := interrumpioCadaUno.any id

/-- Art. 2406: contra un título inscrito no hay prescripción ordinaria de raíces "sino en
virtud de otro título inscrito, ni empezará a correr sino desde la inscripción del segundo."
Mes desde el que corre, si corre. -/
def correDesde (dueñoTieneTituloInscrito : Bool) (inicioDeLaPosesion : Nat)
    (inscripcionDelPoseedor : Option Nat) : Option Nat :=
  if dueñoTieneTituloInscrito then inscripcionDelPoseedor.map (max inicioDeLaPosesion)
  else some inicioDeLaPosesion

example : correDesde true 10 none = none ∧ correDesde true 10 (some 25) = some 25 ∧
    correDesde false 10 none = some 10 := by decide

/-! ## Arts. 2407 y 2410: ordinaria y extraordinaria -/

/-- Art. 2407: "Para ganar la prescripción ordinaria se necesita posesión regular no
interrumpida, durante el tiempo que las leyes requieren." -/
def ganaPorOrdinaria (raiz posesionRegular interrumpida : Bool) (meses : Nat) : Bool :=
  posesionRegular && !interrumpida &&
    prescripcionGanada (if raiz then .ordinariaRaiz else .ordinariaMueble) meses 0 0

/-- Cómo tiene la cosa quien alega la extraordinaria. -/
inductive TituloDelPoseedor where
  /-- Art. 2410, regla 2: "no es necesario título alguno; basta la posesión material". -/
  | sinTitulo
  /-- Título de mera tenencia, como el del arrendatario. Meses desde el último reconocimiento
  del dominio ajeno y si poseyó "sin violencia, clandestinidad ni interrupción". -/
  | meraTenencia (mesesSinReconocerDominio : Nat) (sinVicios : Bool)
  deriving DecidableEq, Repr

/-- Art. 2410: "Cabe la prescripción extraordinaria contra título inscrito". Regla 4: el título
de mera tenencia "hará presumir mala fe, y no dará lugar a la prescripción", salvo que "en los
últimos quince años" no se haya reconocido el dominio del dueño y que quien la alega "pruebe
haber poseído sin violencia, clandestinidad ni interrupción por el mismo espacio de
tiempo." -/
def ganaPorExtraordinaria (t : TituloDelPoseedor) (meses : Nat) : Bool :=
  prescripcionGanada .extraordinaria meses 0 0 &&
    match t with
    | .sinTitulo => true
    | .meraTenencia m sinVicios => decide (180 ≤ m) && sinVicios

theorem la_mera_tenencia_pide_quince_anios {m meses : Nat} {v : Bool}
    (h : ganaPorExtraordinaria (.meraTenencia m v) meses = true) : 180 ≤ m ∧ v = true := by
  simp only [ganaPorExtraordinaria, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.2.1, h.2.2⟩

/-- El arrendatario que pagó la última renta hace diez años no gana la cosa aunque la ocupe hace
veinte. -/
example : ganaPorExtraordinaria (.meraTenencia 120 true) 240 = false ∧
    ganaPorExtraordinaria .sinTitulo 240 = true := by decide

/-! ## Arts. 2416, 2418 y 2419: prescripción extintiva -/

/-- Art. 2416: "La acción hipotecaria, y las demás que proceden de una obligación accesoria,
prescriben junto con la obligación a que acceden." -/
def accesoriaPrescrita (plazoDeLaPrincipal transcurridos suspendidos : Nat) : Bool :=
  obligacionPrescrita plazoDeLaPrincipal transcurridos suspendidos

/-- Art. 2418: "Se interrumpe naturalmente por el hecho de reconocer el deudor la obligación, ya
expresa, ya tácitamente. Se interrumpe civilmente por la citación de la demanda judicial; salvo
los casos enumerados en el Art. 2403." -/
def accionInterrumpida (reconocioLaObligacion citacionLegal desistio : Bool)
    (mesesSinPersecucion : Nat) (absuelto : Bool) : Bool :=
  reconocioLaObligacion || interrumpeCivilmente citacionLegal desistio mesesSinPersecucion absuelto

example : accionInterrumpida false true false 37 false = false ∧
    accionInterrumpida true false false 0 false = true := by decide

/-- Art. 2419: la interrupción a favor de un coacreedor o contra un codeudor no alcanza a los
otros, "a menos que haya solidaridad, y no se haya ésta renunciado en los términos del Art.
1532." -/
def alcanzaALosDemas (haySolidaridad renunciada : Bool) : Bool := haySolidaridad && !renunciada

/-- Sin solidaridad, la obligación de varios se comporta al revés que la propiedad común del
Art. 2404. -/
example : alcanzaALosDemas false false = false ∧ interrumpidaParaTodos [true, false] = true := by
  decide

end LeyesEcuador.CodigoCivil.PrescripcionReglas
