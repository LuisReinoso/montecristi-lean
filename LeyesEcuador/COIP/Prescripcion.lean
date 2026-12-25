import LeyesEcuador.COIP.Penas
import LeyesEcuador.Constitucion.Garantias
import LeyesEcuador.Constitucion.ServicioPublico
import LeyesEcuador.Constitucion.Ambiente

/-!
# Prescripción de la acción y de la pena (COIP, Arts. 16, 72.1, 75 y 417 a 419)

Autor: Daniel Sánchez

Cuánto tarda en prescribir el ejercicio de la acción penal (Art. 417) y la pena impuesta
(Art. 75), qué infracciones no prescriben nunca (Arts. 16 y 75) y qué tiempo no se cuenta
(Arts. 72.1 y 419).

Los delitos imprescriptibles del COIP incluyen los del Art. 80 de la Constitución (genocidio, lesa
humanidad, crímenes de guerra, desaparición forzada y agresión), los de corrupción del Art. 233
y los daños ambientales del Art. 396. Aquí se prueba que el COIP los trata igual que la
Constitución.

Los plazos se cuentan en días (I-501). Un plazo vence al terminar su último día: la acción
prescribe cuando los días transcurridos pasan del plazo (I-508).
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 16 y 75: infracciones imprescriptibles -/

/-- Las infracciones que nombran los Arts. 16, numeral 4, y 75, y cualquier otra. -/
inductive Categoria where
  | agresionAUnEstado
  | genocidio
  | lesaHumanidad
  | crimenDeGuerra
  | desaparicionForzada
  | peculado
  | cohecho
  | concusion
  | enriquecimientoIlicito
  | danioAmbiental
  | sexualContraNinosNinasYAdolescentes
  | otra
  deriving Repr, DecidableEq

/-- Art. 16, numeral 4: "Las infracciones de agresión a un Estado, genocidio, lesa humanidad,
crímenes de guerra, desaparición forzada de personas, peculado, cohecho, concusión,
enriquecimiento ilícito, las acciones legales por daños ambientales; y, los delitos contra la
integridad sexual y reproductiva cuyas víctimas sean niños, niñas y adolescentes, son
imprescriptibles tanto en la acción como en la pena." -/
def imprescriptible : Categoria → Bool
  | .otra => false
  | _ => true

/-- Art. 75: "No prescriben las penas determinadas en las infracciones de agresión, genocidio,
lesa humanidad, crímenes de guerra, desaparición forzada de personas, crímenes de agresión a un
estado, peculado, cohecho, concusión, enriquecimiento ilícito, daños ambientales y contra la
integridad sexual y reproductiva cuyas víctimas sean niñas, niños y adolescentes." -/
def penaImprescriptible : Categoria → Bool
  | .agresionAUnEstado | .genocidio | .lesaHumanidad | .crimenDeGuerra
  | .desaparicionForzada | .peculado | .cohecho | .concusion | .enriquecimientoIlicito
  | .danioAmbiental | .sexualContraNinosNinasYAdolescentes => true
  | .otra => false

/-- Las dos listas coinciden: el Art. 75 nombra las mismas infracciones que el Art. 16. -/
theorem listas_coinciden (c : Categoria) : penaImprescriptible c = imprescriptible c := by
  cases c <;> rfl

/-- Los delitos del Art. 80 de la Constitución, como categorías del COIP. -/
def deArt80 : Constitucion.DelitoInternacional → Categoria
  | .genocidio => .genocidio
  | .lesaHumanidad => .lesaHumanidad
  | .crimenDeGuerra => .crimenDeGuerra
  | .desaparicionForzada => .desaparicionForzada
  | .agresion => .agresionAUnEstado
  | .otro => .otra

/-- El COIP declara imprescriptible exactamente lo que el Art. 80 de la Constitución declara
imprescriptible entre esos delitos. -/
theorem coip_cumple_art80 (d : Constitucion.DelitoInternacional) :
    imprescriptible (deArt80 d) = Constitucion.imprescriptible d := by
  cases d <;> rfl

/-! ## Art. 417: prescripción del ejercicio de la acción -/

/-- Quién ejerce la acción penal. -/
inductive Accion where
  | publica
  | privada
  deriving Repr, DecidableEq

/-- Art. 417, numeral 3, literal a: "El ejercicio público de la acción prescribe en el mismo
tiempo del máximo de la pena de privación de libertad prevista en el tipo penal, contado desde que
el delito es cometido. En ningún caso, el ejercicio público de la acción prescribirá en menos de
cinco años."

Art. 417, numeral 3, literal b: "El ejercicio privado de la acción, prescribirá en el plazo de
seis meses, contados desde que el delito es cometido."

Art. 417, numeral 4: "De haberse iniciado el proceso penal, el ejercicio público de la acción
prescribirá en el mismo tiempo del máximo de la pena de privación de libertad, prevista en el tipo
penal, contado desde la fecha de inicio de la respectiva instrucción."

Art. 417, numeral 5: "En el ejercicio privado de la acción la prescripción se producirá
transcurridos dos años a partir de la fecha de la citación de la querella."

Art. 417, numeral 6: "En el caso de contravenciones, el ejercicio de la acción prescribirá en tres
meses, contados desde que la infracción se comete. De haberse iniciado el proceso por una
contravención, la prescripción operará en el plazo de un año, contados desde el inicio del
procedimiento."

Art. 417, numeral 7: "En los delitos de terrorismo, financiación del terrorismo y delincuencia
organizada, el ejercicio público de la acción prescribirá" en "el tiempo equivalente al máximo de la pena
privativa de libertad prevista para la conducta atribuida, aumentada en la mitad", haya o no proceso.

Plazo en días. `crimenOrganizado` marca los delitos del numeral 7. `procesoIniciado` dice desde dónde se cuenta: la comisión, el inicio de la
instrucción, la citación de la querella o el inicio del procedimiento. -/
def plazoPrescripcionAccion (i : Infraccion) (a : Accion) (procesoIniciado : Bool)
    (penaMaximaDias : Nat) (crimenOrganizado : Bool := false) : Nat :=
  match i, a, procesoIniciado with
  | .contravencion, _, false => meses 3
  | .contravencion, _, true => anios 1
  | .delito, .publica, _ =>
    max (if crimenOrganizado then penaMaximaDias + penaMaximaDias / 2 else penaMaximaDias) (anios 5)
  | .delito, .privada, false => meses 6
  | .delito, .privada, true => anios 2

/-- La acción prescribe cuando los días contados desde el hecho de partida pasan del plazo, salvo
que la infracción sea imprescriptible. -/
def accionPrescrita (c : Categoria) (plazo diasTranscurridos : Nat) : Bool :=
  !imprescriptible c && decide (plazo < diasTranscurridos)

/-- La acción pública por un delito nunca prescribe en menos de cinco años, haya o no proceso. -/
theorem accion_publica_al_menos_cinco_anios (p : Nat) (iniciado crimen : Bool) :
    anios 5 ≤ plazoPrescripcionAccion .delito .publica iniciado p crimen := by
  cases iniciado <;> simp only [plazoPrescripcionAccion] <;> omega

/-- Por encima de cinco años, el plazo es el máximo de la pena del tipo, salvo en los delitos del
numeral 7. -/
theorem accion_publica_igual_al_maximo {p : Nat} (h : anios 5 ≤ p) (iniciado : Bool) :
    plazoPrescripcionAccion .delito .publica iniciado p = p := by
  cases iniciado <;> simp only [plazoPrescripcionAccion, Bool.false_eq_true, reduceIte] <;> omega

/-- En los delitos del numeral 7 se suma la mitad: constituir un grupo de delincuencia organizada
(veintidós a veintiséis años) prescribe a los treinta y nueve años. -/
example : plazoPrescripcionAccion .delito .publica false (anios 26) true = anios 39 := by decide

/-- El numeral 7 nunca acorta el plazo. -/
theorem crimen_organizado_no_acorta (p : Nat) (iniciado : Bool) :
    plazoPrescripcionAccion .delito .publica iniciado p ≤
      plazoPrescripcionAccion .delito .publica iniciado p true := by
  cases iniciado <;> simp only [plazoPrescripcionAccion, Bool.false_eq_true, reduceIte] <;> omega

/-- A más pena, más plazo. -/
theorem accion_publica_monotona {p q : Nat} (h : p ≤ q) (iniciado crimen : Bool) :
    plazoPrescripcionAccion .delito .publica iniciado p crimen ≤
      plazoPrescripcionAccion .delito .publica iniciado q crimen := by
  cases iniciado <;> cases crimen <;> simp only [plazoPrescripcionAccion, Bool.false_eq_true, reduceIte] <;> omega

/-- El asesinato prescribe a los treinta años; el homicidio, a los trece; un delito de uno a tres
años, a los cinco. -/
example : plazoPrescripcionAccion .delito .publica false asesinato.max = anios 30 := by decide
example : plazoPrescripcionAccion .delito .publica false homicidio.max = anios 13 := by decide
example : plazoPrescripcionAccion .delito .publica false (anios 3) = anios 5 := by decide

/-- Un delito imprescriptible no prescribe por más años que pasen. -/
theorem imprescriptible_nunca_prescribe {c : Categoria} (h : c ≠ .otra) (plazo dias : Nat) :
    accionPrescrita c plazo dias = false := by
  cases c <;> simp_all [accionPrescrita, imprescriptible]

/-- Art. 233 de la Constitución: la acción contra el peculado, el cohecho, la concusión y el
enriquecimiento ilícito es imprescriptible. El COIP coincide: la acción sigue viva exactamente
cuando la Constitución dice que se puede perseguir. -/
theorem coip_cumple_art233 (c : Categoria)
    (h : c = .peculado ∨ c = .cohecho ∨ c = .concusion ∨ c = .enriquecimientoIlicito)
    (plazo t : Nat) :
    (!accionPrescrita c plazo t) = Constitucion.accionPersiguible true t plazo := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [accionPrescrita, imprescriptible,
    Constitucion.accionPersiguible]

/-- Art. 396 de la Constitución: las acciones por daños ambientales son imprescriptibles. -/
theorem coip_cumple_art396 (plazo t : Nat) :
    (!accionPrescrita .danioAmbiental plazo t) = Constitucion.accionAmbientalVigente t :=
  rfl

/-! ## Arts. 72.1 y 419: tiempo que no corre -/

/-- Art. 72.1: tras la extradición pasiva de quien está procesado o condenado en el Ecuador, "se
suspenderán los plazos de prescripción de la acción, así como los plazos de prescripción de la
pena, por el tiempo que la persona extraditada se encuentre procesada o cumpliendo una pena en el
Estado requirente." Días que cuentan para la prescripción. -/
def diasComputables (transcurridos enElEstadoRequirente : Nat) : Nat :=
  transcurridos - enElEstadoRequirente

/-- El tiempo en el Estado requirente alarga la prescripción en exactamente esos días. -/
theorem extradicion_alarga_lo_justo (c : Categoria) (plazo dias extranjero : Nat) :
    accionPrescrita c plazo (diasComputables (dias + extranjero) extranjero) =
      accionPrescrita c plazo dias := by
  simp [diasComputables]

/-- Art. 419: "La prescripción del ejercicio de la acción se interrumpirá cuando, previo al
vencimiento del plazo, a la persona se le inicie un proceso penal por otra infracción."

Art. 419: "En el caso de que en la Segunda infracción se obtenga sobreseimiento o sentencia
ejecutoriada que ratifique la inocencia, no se tomará en cuenta el plazo de la suspensión."

El otro proceso interrumpe si empieza antes de que el plazo venza y no termina con sobreseimiento
o inocencia. Qué hace la interrupción con el plazo queda fuera del modelo (I-509). -/
def interrumpePrescripcion (plazo diaDelOtroProceso : Nat) (sobreseidoOInocente : Bool) : Bool :=
  decide (diaDelOtroProceso ≤ plazo) && !sobreseidoOInocente

/-- Un proceso que empieza cuando la acción ya prescribió no la revive. -/
theorem tarde_no_interrumpe {plazo dia : Nat} (h : plazo < dia) (s : Bool) :
    interrumpePrescripcion plazo dia s = false := by
  simp only [interrumpePrescripcion, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-! ## Art. 418: pago de la multa -/

/-- Art. 418: la acción por infracciones sancionadas con multa "se extinguirá en cualquier estado
del proceso por el pago voluntario del máximo de la multa correspondiente a la infracción." -/
def extinguidaPorPago (soloMulta : Bool) (pagado maximoDeLaMulta : Nat) : Bool :=
  soloMulta && decide (maximoDeLaMulta ≤ pagado)

/-! ## Art. 75: prescripción de la pena -/

/-- Art. 75, numeral 1: "Las penas restrictivas de libertad prescribirán en el tiempo de la pena
privativa de libertad impuesta en la sentencia condenatoria más el cincuenta por ciento."

Art. 75, numeral 2: "Las penas no privativas de libertad prescribirán en el tiempo máximo de la
condena más el cincuenta por ciento."

Art. 75, numeral 3: "en los demás casos, las penas restrictivas de los derechos de propiedad
prescribirán en cinco años."

`duracion` es la pena impuesta (o el máximo de la condena), en días. Una pena restrictiva de la
propiedad impuesta junto con otra prescribe con esa otra; aquí se da el plazo cuando va sola. El
cincuenta por ciento se redondea hacia abajo al día (I-502). -/
def plazoPrescripcionPena : ClasePena → Nat → Nat
  | .privativa, d => d + d / 2
  | .noPrivativa, d => d + d / 2
  | .restrictivaDePropiedad, _ => anios 5

/-- Art. 75, numeral 3: las penas restrictivas de los derechos de propiedad "prescribirán en el
mismo plazo que las penas restrictivas de libertad o las penas no privativas de libertad, cuando se
impongan en conjunto con estas". -/
def plazoPrescripcionMulta (plazoDeLaPenaConjunta : Option Nat) : Nat :=
  plazoDeLaPenaConjunta.getD (plazoPrescripcionPena .restrictivaDePropiedad 0)

/-- Art. 75: "La prescripción de la pena comenzará a correr desde el día en que la sentencia quede
ejecutoriada." y la prescripción "requiere ser declarada". La pena queda extinguida solo si se
declaró y el plazo pasó, y nunca en las infracciones imprescriptibles. -/
def penaPrescrita (c : Categoria) (declarada : Bool) (plazo diasDesdeEjecutoria : Nat) : Bool :=
  declarada && !penaImprescriptible c && decide (plazo < diasDesdeEjecutoria)

/-- Una pena privativa prescribe siempre después de lo que dura. -/
theorem pena_prescribe_despues_de_cumplirse (d : Nat) : d ≤ plazoPrescripcionPena .privativa d := by
  simp only [plazoPrescripcionPena]
  omega

/-- La pena más larga por un solo delito (cuarenta años, Art. 59) prescribe a los sesenta años; la
acumulada de sesenta, a los noventa. -/
example : plazoPrescripcionPena .privativa penaMaxima = anios 60 ∧
    plazoPrescripcionPena .privativa penaMaximaAcumulada = anios 90 := by decide

/-- Sin declaración no hay prescripción, pase el tiempo que pase. -/
theorem sin_declaracion_no_prescribe (c : Categoria) (plazo dias : Nat) :
    penaPrescrita c false plazo dias = false := rfl

/-- Las penas del Art. 80 de la Constitución tampoco prescriben en el COIP. -/
theorem pena_art80_no_prescribe (d : Constitucion.DelitoInternacional)
    (h : Constitucion.imprescriptible d = true) (dec : Bool) (plazo dias : Nat) :
    penaPrescrita (deArt80 d) dec plazo dias = false := by
  cases d <;> simp_all [penaPrescrita, penaImprescriptible, deArt80, Constitucion.imprescriptible]

end LeyesEcuador.COIP
