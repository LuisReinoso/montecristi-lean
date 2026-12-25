import LeyesEcuador.COIP.COIPSeguridadTerrorismo
import LeyesEcuador.LOSEP.Nepotismo

/-!
# Semisumergibles e infracciones de tránsito (COIP, Arts. 370.1 a 387)

Autor: Daniel Sánchez

Las penas del Art. 370.1, las reglas generales de las infracciones de tránsito (pena natural,
agravantes), los delitos culposos de tránsito y las contravenciones de los Arts. 383 a 387.

Una sanción de tránsito tiene tres partes: la privación de libertad en días, la multa en porcentaje
de un salario básico unificado (como `multaSBU`) y los puntos que se restan a la licencia.
-/

namespace LeyesEcuador.COIP

/-- Las tres partes de una sanción de tránsito. -/
structure SancionTransito where
  /-- Privación de libertad, en días. -/
  prision : Rango
  /-- Multa, en porcentaje de un salario básico unificado. -/
  multa : Nat
  /-- Puntos que se restan a la licencia. -/
  puntos : Nat
  deriving Repr, DecidableEq

/-- Art. 370.1: quien sin permiso use o construya un semisumergible "incurrirá en prisión de siete
a diez años y multa de doscientos a quinientos salarios básicos unificados del trabajador en
general."

Art. 370.1: si se usa para droga o para delinquir, "la pena será de diez a trece años y multa de
seiscientos salarios básicos unificados del trabajador en general."

Art. 370.1: si lo hacen servidores o ex servidores de la fuerza pública, "se impondrá el máximo de
la pena agravada en un tercio." -/
def semisumergible (delictivo : Bool) : Rango :=
  if delictivo then rangoAnios 10 13 else rangoAnios 7 10

def multaSemisumergible (delictivo : Bool) : Rango :=
  if delictivo then multaSBU 600 600 else multaSBU 200 500

def semisumergibleServidor (delictivo : Bool) : Nat := penaReincidencia (semisumergible delictivo)

/-- La multa fija del uso delictivo pasa el máximo de la multa simple. -/
theorem multa_semisumergible_sube :
    (multaSemisumergible false).max < (multaSemisumergible true).min := by decide

/-! ## Arts. 371 a 375: reglas generales -/

/-- Art. 372: "En caso de pena natural probada, en las infracciones de tránsito y cuando la o las
víctimas sean parientes del presunto infractor hasta el cuarto grado de consanguinidad o segundo de
afinidad, la o el juzgador podrá dejar de imponer una pena o imponer exclusivamente penas no
privativas de libertad." Usa el mismo conteo de grados que el nepotismo de la LOSEP. -/
def penaNaturalPermiteEximir (penaNaturalProbada : Bool) (victima : LOSEP.Vinculo) : Bool :=
  penaNaturalProbada && LOSEP.parienteHasta 4 2 victima

example : penaNaturalPermiteEximir true (.consanguinidad 4) = true ∧
    penaNaturalPermiteEximir true (.afinidad 3) = false ∧
    penaNaturalPermiteEximir false (.consanguinidad 1) = false := by decide

/-- Art. 373: el peatón, pasajero o controlador responsable "será sancionado con las penas previstas
en los artículos correspondientes, según las circunstancias de la infracción, a excepción de la
pérdida de puntos que se aplica en forma exclusiva a las o los conductores infractores." -/
def sancionSegunInfractor (conductor : Bool) (s : SancionTransito) : SancionTransito :=
  if conductor then s else { s with puntos := 0 }

/-- Fuera de los puntos, el peatón responde igual que el conductor. -/
theorem peaton_igual_salvo_puntos (s : SancionTransito) :
    (sancionSegunInfractor false s).prision = s.prision ∧
      (sancionSegunInfractor false s).multa = s.multa ∧
      (sancionSegunInfractor false s).puntos = 0 := by
  simp [sancionSegunInfractor]

/-- Art. 374, numerales 1 a 3: con licencia caducada o suspendida, sin licencia o con una de
categoría inferior, o huyendo del lugar, la persona "será sancionada con el máximo de la pena
correspondiente a la infracción cometida."

Art. 374, numeral 4: con un vehículo sustraído, "será sancionada con el máximo de las penas
previstas para la infracción cometida, aumentadas en la mitad". -/
inductive AgravanteTransito where
  | licenciaInvalida
  | sinLicencia
  | fuga
  | vehiculoSustraido
  deriving Repr, DecidableEq

def penaAgravadaTransito (r : Rango) : AgravanteTransito → Nat
  | .vehiculoSustraido => r.max + r.max / 2
  | _ => r.max

/-- El vehículo sustraído siempre pesa al menos lo que la fuga. -/
theorem sustraido_al_menos_fuga (r : Rango) :
    penaAgravadaTransito r .fuga ≤ penaAgravadaTransito r .vehiculoSustraido := by
  simp [penaAgravadaTransito]

/-- Art. 375: quien use un vehículo para cometer un delito "será sancionada con la suspensión de la
licencia para conducir por el tiempo que dure la condena." -/
def suspensionPorUsoDelictivo (condena : Nat) : Nat := condena

/-! ## Arts. 376 a 382: delitos culposos de tránsito -/

/-- Art. 376: la muerte causada por conductor ebrio o drogado "será sancionada con pena privativa de
libertad de diez a doce años, revocatoria definitiva de la licencia para conducir vehículos." -/
def muerteConductorEbrio : Rango := rangoAnios 10 12

/-- Art. 377: la muerte culposa de tránsito "será sancionada con pena privativa de libertad de uno a
tres años, suspensión de la licencia de conducir por seis meses una vez cumplida la pena privativa de
libertad."

Art. 377: "Serán sancionados de tres a cinco años, cuando el resultado dañoso es producto de
acciones innecesarias, peligrosas e ilegítimas". El inciso final ("La misma multa") no tiene multa a
la que remitir (I-527). -/
def muerteCulposaTransito (accionesIlegitimas : Bool) : Rango :=
  if accionesIlegitimas then rangoAnios 3 5 else rangoAnios 1 3

def suspensionMuerteCulposa : Nat := meses 6

/-- La muerte culposa de tránsito tiene la misma escala que la muerte por mala práctica
profesional (Art. 146). -/
theorem transito_igual_mala_practica (a : Bool) : muerteCulposaTransito a = malaPractica a := by
  cases a <;> rfl

/-- Conducir ebrio y matar pesa al menos el doble del máximo de la muerte culposa agravada. -/
theorem ebrio_al_menos_doble : 2 * (muerteCulposaTransito true).max ≤ muerteConductorEbrio.min := by
  decide

/-- Art. 378: el contratista o ejecutor de obra que ocasione la muerte "será sancionada con pena
privativa de libertad de tres a cinco años." -/
def muerteNegligenciaObra : Rango := rangoAnios 3 5

/-- Art. 379: "En los delitos de tránsito que tengan como resultado lesiones a las personas, se
aplicarán las sanciones previstas en el artículo 152 reducidas en un cuarto de la pena mínima
prevista en cada caso." El cuarto del mínimo se resta a los dos extremos (I-525).

Art. 379: "Serán sancionadas además con reducción de diez puntos en su licencia." -/
def lesionesTransito (r : Rango) : Rango :=
  ⟨3 * r.min / 4, r.max - (r.min - 3 * r.min / 4)⟩

def puntosLesionesTransito : Nat := 10

/-- Art. 379: con el conductor ebrio o drogado, "se aplicarán las sanciones máximas previstas en el
artículo 152, incrementadas en un tercio y la suspensión de la licencia de conducir por un tiempo
igual a la mitad de la pena privativa de libertad prevista en cada caso." La mitad se calcula sobre
la pena ya incrementada (I-525). -/
def lesionesTransitoEbrio (r : Rango) : Nat := penaReincidencia r

def suspensionLesionesEbrio (r : Rango) : Nat := lesionesTransitoEbrio r / 2

/-- Las lesiones de tránsito quedan entre la lesión culposa del Art. 152 y la dolosa: nunca bajan
del cuarto del mínimo ni pasan la pena dolosa. -/
theorem lesiones_transito_entre (r : Rango) (h : r.bienFormado = true) :
    lesionesCulposas r ≤ (lesionesTransito r).min ∧ (lesionesTransito r).max ≤ r.max ∧
      (lesionesTransito r).bienFormado = true := by
  simp only [Rango.bienFormado, decide_eq_true_eq] at h
  refine ⟨?_, ?_, decide_eq_true ?_⟩
  · show r.min / 4 ≤ 3 * r.min / 4
    omega
  · show r.max - (r.min - 3 * r.min / 4) ≤ r.max
    omega
  · show 3 * r.min / 4 ≤ r.max - (r.min - 3 * r.min / 4)
    omega

/-- Una lesión de treinta y uno a noventa días de incapacidad (uno a tres años en el Art. 152)
queda en 273 días a 2 años y 273 días en tránsito. -/
example : lesionesTransito (rangoAnios 1 3) = ⟨273, 1003⟩ := by decide

/-- Art. 380: los daños materiales de más de dos y hasta seis salarios básicos se sancionan "con
multa de dos salarios básicos unificados del trabajador en general y reducción de seis puntos en su
licencia de conducir".

Art. 380: con la licencia suspendida, "será sancionada con multa de cinco salarios básicos unificados
del trabajador en general."

Art. 380: los daños de más de seis salarios básicos se sancionan "con multa de cuatro salarios
básicos unificados del trabajador en general y reducción de nueve puntos en su licencia de conducir."

Art. 380: con la licencia suspendida, "será sancionada con multa de siete salarios básicos unificados
del trabajador en general."

El costo de los daños va en porcentaje de un salario básico. Los daños inferiores a dos
salarios básicos son la contravención del Art. 387, numeral 1. Los de exactamente dos no caen en
ninguno de los dos artículos. Con la licencia suspendida los incisos nombran solo la multa, así que
no se restan puntos (I-543). -/
def danosMateriales (costo : Nat) (licenciaSuspendida : Bool) : Option SancionTransito :=
  if costo ≤ 200 then none
  else if costo ≤ 600 then
    some (if licenciaSuspendida then ⟨⟨0, 0⟩, 500, 0⟩ else ⟨⟨0, 0⟩, 200, 6⟩)
  else some (if licenciaSuspendida then ⟨⟨0, 0⟩, 700, 0⟩ else ⟨⟨0, 0⟩, 400, 9⟩)

/-- Art. 380: "Si la persona se encontrare en estado de embriaguez o bajo los efectos de sustancias
estupefacientes, psicotrópicas o preparados que las contengan, se impondrá la pena establecida para
cada caso, aumentada en un tercio y pena privativa de libertad de treinta a cuarenta y cinco días."
-/
def danosMaterialesEbrio (s : SancionTransito) : SancionTransito :=
  ⟨⟨30, 45⟩, s.multa + s.multa / 3, s.puntos⟩

/-- Exactamente dos salarios básicos de daño no llegan al Art. 380; seis todavía son el primer
inciso. -/
example : danosMateriales 200 false = none ∧ danosMateriales 600 false = some ⟨⟨0, 0⟩, 200, 6⟩ ∧
    danosMateriales 601 true = some ⟨⟨0, 0⟩, 700, 0⟩ := by decide

/-- Art. 381: el exceso de pasajeros en transporte público "será sancionada con pena privativa de
libertad de seis meses a un año, suspensión de la licencia de conducir por el mismo plazo." -/
def excesoPasajeros : Rango := ⟨meses 6, anios 1⟩

/-- Art. 382: los daños mecánicos previsibles "será sancionada con una pena privativa de libertad de
treinta a ciento ochenta días, suspensión de la licencia de conducir por el mismo tiempo." -/
def danosMecanicosPrevisibles : Rango := ⟨30, 180⟩

/-! ## Arts. 383 a 387: contravenciones de tránsito -/

/-- Art. 383: las llantas en mal estado se sancionan con "disminución de cinco puntos en la licencia
de conducir."

Art. 383: "En caso de transporte público, la pena será el doble de la prevista en el inciso
anterior." La Corte Constitucional declaró inconstitucional la privación de libertad (sentencia
61-18-IN/23), así que lo que se dobla son los puntos (I-526). -/
def llantasMalEstado (transportePublico : Bool) : SancionTransito :=
  ⟨⟨0, 0⟩, 0, if transportePublico then 10 else 5⟩

/-- Art. 384: conducir drogado se sanciona "con reducción de quince puntos de su licencia de conducir
y treinta días de privación de libertad". -/
def conduccionDrogado : SancionTransito := ⟨⟨30, 30⟩, 0, 15⟩

/-- Art. 385, numeral 1: "Si el nivel de alcohol por litro de sangre es de 0,3 a 0,8 gramos, se
aplicará multa de un salario básico unificado del trabajador en general, pérdida de cinco puntos en
su licencia de conducir y cinco días de privación de libertad."

Art. 385, numeral 2: "Si el nivel de alcohol por litro de sangre es mayor de 0,8 hasta 1,2 gramos, se
aplicará multa de dos salarios básicos unificados del trabajador en general, pérdida de diez puntos en
su licencia de conducir y quince días de privación de libertad."

Art. 385, numeral 3: "Si el nivel de alcohol por litro de sangre supera 1,2 gramos, se aplicará multa
de tres salarios básicos unificados del trabajador en general, la suspensión de la licencia por
sesenta días y treinta días de privación de libertad." El numeral 3 no resta puntos sino que
suspende la licencia.

Art. 385: para el transporte público, comercial o de carga, el límite es "un nivel máximo de alcohol
de 0,1 gramos por cada litro de sangre. En caso de exceder dicho límite, la sanción para el
responsable será, pérdida de treinta puntos en su licencia de conducir y pena privativa de libertad
de noventa días." Esa sanción reemplaza la escala (I-528).

El nivel va en centésimas de gramo por litro de sangre. -/
def embriaguez (nivel : Nat) (transportePublico : Bool) : Option SancionTransito :=
  if transportePublico then
    if nivel ≤ 10 then none else some ⟨⟨90, 90⟩, 0, 30⟩
  else if nivel < 30 then none
  else if nivel ≤ 80 then some ⟨⟨5, 5⟩, 100, 5⟩
  else if nivel ≤ 120 then some ⟨⟨15, 15⟩, 200, 10⟩
  else some ⟨⟨30, 30⟩, 300, 0⟩

/-- Días de suspensión de la licencia del numeral 3 del Art. 385. -/
def suspensionEmbriaguezGrave : Nat := 60

/-- Los cortes del Art. 385: 0,8 todavía es el numeral 1 y 1,2 el numeral 2. -/
example : embriaguez 29 false = none ∧ embriaguez 80 false = some ⟨⟨5, 5⟩, 100, 5⟩ ∧
    embriaguez 81 false = some ⟨⟨15, 15⟩, 200, 10⟩ ∧
    embriaguez 121 false = some ⟨⟨30, 30⟩, 300, 0⟩ := by decide

/-- Al chofer profesional le basta 0,11 gramos para recibir más prisión que cualquier particular. -/
theorem publico_mas_severo (n : Nat) (h : 10 < n) :
    ∃ s, embriaguez n true = some s ∧
      ∀ t, embriaguez n false = some t → t.prision.max < s.prision.max := by
  refine ⟨⟨⟨90, 90⟩, 0, 30⟩, ?_, ?_⟩
  · simp [embriaguez]; omega
  · intro t ht
    unfold embriaguez at ht
    by_cases h1 : n < 30 <;> by_cases h2 : n ≤ 80 <;> by_cases h3 : n ≤ 120 <;>
      simp [h1, h2, h3] at ht <;> subst ht <;> decide

/-- Art. 386: las contravenciones de primera clase se sancionan "con pena privativa de libertad de
tres días, multa de un salario básico unificado del trabajador en general y reducción de diez puntos
en su licencia de conducir".

Art. 386, numeral 3: el exceso de velocidad fuera del rango moderado: "Esta contravención no será
sancionada con pena privativa de la libertad."

Art. 386: "En el caso del número 1, no se aplicará la reducción de puntos."

Art. 386: el segundo grupo se sanciona "con dos salarios básicos unificados del trabajador en
general, reducción de diez puntos en su licencia de conducir y retención del vehículo por el plazo
máximo de siete días". -/
inductive PrimeraClase where
  | sinLicencia
  | faltaDeObraAgente
  | excesoVelocidad
  | sinTituloHabilitante
  | licenciaDeOtraCategoria
  | competenciaEnVia
  deriving Repr, DecidableEq

def primeraClase : PrimeraClase → SancionTransito
  | .sinLicencia => ⟨⟨3, 3⟩, 100, 0⟩
  | .faltaDeObraAgente => ⟨⟨3, 3⟩, 100, 10⟩
  | .excesoVelocidad => ⟨⟨0, 0⟩, 100, 10⟩
  | _ => ⟨⟨0, 0⟩, 200, 10⟩

def retencionMaximaPrimeraClase : Nat := 7

/-- Art. 387: las contravenciones de segunda clase se sancionan "con multa del cincuenta por ciento
de un salario básico unificado del trabajador en general y reducción de nueve puntos en el registro
de su licencia de conducir".

Art. 387: "A las o los ciclistas y peatones, en los casos que corresponda, se los sancionará
únicamente con la multa."

El numeral 3 (la persona adolescente con permiso de conducción) no entra: la Corte Constitucional
(sentencia 5-18-CN/19) dispuso que se juzgue en la justicia especializada con medidas
socioeducativas. -/
def segundaClase (conductorDeVehiculoMotor : Bool) : SancionTransito :=
  ⟨⟨0, 0⟩, 50, if conductorDeVehiculoMotor then 9 else 0⟩

/-- El ciclista y el peatón del Art. 387 reciben lo mismo que dice la regla general del Art. 373. -/
theorem ciclista_como_peaton : segundaClase false = sancionSegunInfractor false (segundaClase true) :=
  rfl

/-- La primera clase siempre pesa al menos el doble en multa que la segunda. -/
theorem primera_doble_que_segunda (c : PrimeraClase) :
    2 * (segundaClase true).multa ≤ (primeraClase c).multa := by cases c <;> decide

def transitoDelitos : List Rango :=
  [semisumergible false, semisumergible true, muerteCulposaTransito false,
    muerteCulposaTransito true, muerteNegligenciaObra, excesoPasajeros]

/-- Los rangos de los delitos de tránsito están bien formados y caben en el Art. 59. -/
theorem transito_validos :
    rangosValidos (muerteConductorEbrio :: danosMecanicosPrevisibles :: transitoDelitos) = true := by
  decide

/-- Los de la lista tienen numeral en el Art. 70. Diez a doce años (Art. 376) y treinta a ciento
ochenta días (Art. 382) no lo tienen (I-506). -/
theorem transito_con_multa : rangosConMulta transitoDelitos = true ∧
    escalaDe muerteConductorEbrio = none ∧ escalaDe danosMecanicosPrevisibles = none := by decide

end LeyesEcuador.COIP
