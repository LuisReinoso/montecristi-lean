import LeyesEcuador.COIP.COIPMercadoCulturaTrabajo

/-!
# Delitos contra el ambiente, la naturaleza y la fauna urbana, y minería ilegal (COIP, Arts. 245 a 262)

Autor: Daniel Sánchez

Las penas del Capítulo Cuarto: biodiversidad, fauna urbana (con sus dos contravenciones), recursos
naturales y gestión ambiental, las disposiciones comunes (multas de la persona jurídica según la
pena del tipo y atenuante por reparar) y los delitos contra los recursos mineros, más la
paralización del servicio de combustibles.

Cuando el texto aumenta "en un tercio" la pena sin decir que es la máxima, el aumento cae sobre
los dos extremos del rango (I-518). La rebaja "hasta un cuarto" del Art. 259 se redondea a favor de
la persona (I-502).
-/

namespace LeyesEcuador.COIP

open Acuerdos

/-! ## Sección Primera: biodiversidad -/

/-- Art. 245: la invasión de áreas de importancia ecológica "será sancionada con pena privativa de
libertad de uno a tres años."

Art. 245: "Se aplicará el máximo de la pena prevista cuando". -/
def invasionAreasProtegidas (agravada : Bool) : Rango :=
  if agravada then ⟨anios 3, anios 3⟩ else rangoAnios 1 3

/-- Art. 246: los incendios forestales "será sancionada con pena privativa de libertad de uno a tres
años."

Art. 246: en áreas protegidas o ecosistemas frágiles, con erosión o afectación de especies, "se
aplicará el máximo de la pena aumentada en un tercio."

Art. 246: la quema agrícola que se vuelve incontrolable se sanciona "por delito culposo con pena
privativa de libertad de tres a seis meses."

Art. 246: "Si como consecuencia de este delito se produce la muerte de una o más personas, se
sancionará con pena privativa de libertad de trece a dieciséis años." -/
inductive CasoIncendio where
  | simple
  | areaProtegida
  | quemaCulposa
  | muerte
  deriving Repr, DecidableEq

def CasoIncendio.pena : CasoIncendio → Rango
  | .simple => rangoAnios 1 3
  | .areaProtegida =>
    let p := penaReincidencia (rangoAnios 1 3)
    ⟨p, p⟩
  | .quemaCulposa => rangoMeses 3 6
  | .muerte => rangoAnios 13 16

/-- El incendio en área protegida: tres años más un tercio, cuatro años. -/
example : CasoIncendio.areaProtegida.pena = ⟨1460, 1460⟩ := by decide

/-- Art. 247: los delitos contra la flora y fauna silvestres "será sancionada con pena privativa de
libertad de uno a tres años."

Art. 247: "Se aplicará el máximo de la pena prevista si concurre alguna de las siguientes
circunstancias". -/
def floraFaunaSilvestre (agravada : Bool) : Rango :=
  if agravada then ⟨anios 3, anios 3⟩ else rangoAnios 1 3

/-- Art. 248, numeral 1: el acceso no autorizado a recursos genéticos "será sancionada con pena
privativa de libertad de tres a cinco años de prisión. La pena será agravada en un tercio si se
demuestra que el acceso ha tenido finalidad comercial."

Art. 248, numeral 2: la erosión genética "será sancionada con pena privativa de libertad de tres a
cinco años".

Art. 248, numeral 3: la pérdida genética "será sancionada con pena privativa de libertad de tres a
cinco años". El aumento de un tercio cae sobre los dos extremos (I-518). -/
def patrimonioGenetico (accesoComercial : Bool) : Rango :=
  if accesoComercial then lesionesPorAbandono (rangoAnios 3 5) else rangoAnios 3 5

example : patrimonioGenetico true = ⟨1460, 2433⟩ := by decide

/-! ## Sección Segunda: fauna urbana -/

/-- Art. 249: quien lesione a un animal de la fauna urbana causándole un daño permanente "será
sancionada con pena privativa de libertad de dos a seis meses."

Art. 249: "Si la conducta se realiza como consecuencia de la crueldad o tortura animal será
sancionada con pena privativa de libertad de seis meses a un año."

Art. 249: "Se aplicará el máximo de la pena prevista para este tipo penal si concurre al menos una
de las siguientes circunstancias". -/
def lesionesAnimal (crueldad agravada : Bool) : Rango :=
  let r := if crueldad then ⟨meses 6, anios 1⟩ else rangoMeses 2 6
  if agravada then ⟨r.max, r.max⟩ else r

/-- Art. 250: el abuso sexual a animales "será sancionada con pena privativa de libertad de seis
meses a un año."

Art. 250: "Si como consecuencia de esta conducta, se produce la muerte del animal, será sancionada
con pena privativa de la libertad de uno a tres años." -/
def abusoSexualAnimal (muerte : Bool) : Rango :=
  if muerte then rangoAnios 1 3 else ⟨meses 6, anios 1⟩

/-- Art. 250.1: "La persona que mate a un animal que forma parte de la fauna urbana será sancionada
con pena privativa de libertad de seis meses a un año."

Art. 250.1: "Si la muerte se produce como resultado de actos de crueldad será sancionada con pena
privativa de libertad de uno a tres años."

Art. 250.1: "Se impondrá el máximo de la pena si concurre alguna de las siguientes
circunstancias". -/
def muerteAnimal (crueldad agravada : Bool) : Rango :=
  let r := if crueldad then rangoAnios 1 3 else ⟨meses 6, anios 1⟩
  if agravada then ⟨r.max, r.max⟩ else r

/-- Art. 250.2: las peleas de animales "será sancionada con pena privativa de libertad de dos a
seis meses."

Art. 250.2: "Si producto de la pelea se causa mutilación o lesiones permanentes al animal, será
sancionada con pena privativa de libertad de seis meses a un año."

Art. 250.2: "Si producto de la pelea se causa la muerte del animal, será sancionada con pena
privativa de libertad de uno a tres años." -/
def peleasAnimales : Fin 3 → Rango
  | 0 => rangoMeses 2 6
  | 1 => ⟨meses 6, anios 1⟩
  | 2 => rangoAnios 1 3

/-- Las tres conductas contra animales siguen la misma escala: el daño y la muerte por crueldad
pesan lo mismo en las lesiones, las peleas y la muerte. -/
theorem escala_fauna_urbana :
    lesionesAnimal true false = peleasAnimales 1 ∧ muerteAnimal true false = peleasAnimales 2 ∧
    lesionesAnimal false false = peleasAnimales 0 := by decide

/-- Art. 250.3: "La persona que abandone a un animal de compañía será sancionada con trabajo
comunitario de veinte a cincuenta horas."

Art. 250.4: el maltrato sin lesiones ni muerte "será sancionada con trabajo comunitario de
cincuenta a cien horas." Horas de trabajo comunitario. -/
def abandonoAnimal : Rango := ⟨20, 50⟩

def maltratoAnimal : Rango := ⟨50, 100⟩

/-- Las dos contravenciones respetan el tope de ciento veinte horas (Art. 63). -/
theorem contravenciones_animales_hasta_120 :
    abandonoAnimal.max ≤ horasMaximasServicioComunitario .contravencion 0 ∧
    maltratoAnimal.max ≤ horasMaximasServicioComunitario .contravencion 0 := by decide

/-! ## Secciones Tercera y Cuarta: recursos naturales y gestión ambiental -/

/-- Art. 251: los delitos contra el agua "será sancionada con una pena privativa de libertad de tres
a cinco años."

Art. 252: los delitos contra el suelo "será sancionada con pena privativa de libertad de tres a
cinco años."

Art. 251: "Se impondrá el máximo de la pena si la infracción es perpetrada en un espacio del Sistema
Nacional de Áreas Protegidas". El Art. 252 repite la regla. -/
def aguaOSuelo (agravada : Bool) : Rango :=
  if agravada then ⟨anios 5, anios 5⟩ else rangoAnios 3 5

/-- Art. 253: la contaminación del aire "será sancionada con pena privativa de libertad de uno a
tres años." -/
def contaminacionAire : Rango := rangoAnios 1 3

/-- Art. 254: la gestión prohibida de sustancias peligrosas "será sancionada con pena privativa de
libertad de uno a tres años."

Art. 254: "Será sancionada con pena privativa de libertad de tres a cinco años cuando se trate de".

Art. 254: "Si como consecuencia de estos delitos se produce la muerte, se sancionará con pena
privativa de libertad de dieciséis a diecinueve años." -/
def sustanciasPeligrosas : Fin 3 → Rango
  | 0 => rangoAnios 1 3
  | 1 => rangoAnios 3 5
  | 2 => rangoAnios 16 19

/-- Art. 255: la falsedad u ocultamiento de información ambiental "será sancionada con pena privativa
de libertad de uno a tres años."

Art. 255: "Se impondrá el máximo de la pena si la o el servidor público". -/
def falsedadAmbiental (servidorPublico : Bool) : Rango :=
  if servidorPublico then ⟨anios 3, anios 3⟩ else rangoAnios 1 3

/-! ## Sección Quinta: disposiciones comunes -/

/-- Art. 258, numeral 1: "Multa de cien a trescientos salarios básicos unificados del trabajador en
general, clausura temporal, comiso y la remediación de los daños ambientales, si el delito tiene
prevista una pena de privación de libertad de uno a tres años."

Art. 258, numeral 2: "Multa de doscientos a quinientos salarios básicos unificados del trabajador
en general, clausura temporal, comiso y la remediación de los daños ambientales, si el delito tiene
prevista una pena de privación de libertad de tres a cinco años."

Art. 258, numeral 3: "Multa de quinientos a mil salarios básicos unificados del trabajador en
general, clausura definitiva, comiso y la remediación de los daños ambientales, si el delito tiene
prevista una pena de privación de libertad superior a cinco años." La multa de la persona jurídica
según el rango del tipo; `none` si el rango no está en ninguno de los tres numerales. -/
def multaAmbientalPersonaJuridica (r : Rango) : Option Rango :=
  if r == rangoAnios 1 3 then some (multaSBU 100 300)
  else if r == rangoAnios 3 5 then some (multaSBU 200 500)
  else if anios 5 < r.max then some (multaSBU 500 1000)
  else none

/-- El numeral 3 lleva clausura definitiva; los otros dos, temporal. -/
def clausuraDefinitivaAmbiental (r : Rango) : Bool := decide (anios 5 < r.max)

/-- La contaminación del agua cae en el numeral 2; la de sustancias peligrosas con muerte, en el
3. -/
example : multaAmbientalPersonaJuridica (aguaOSuelo false) = some (multaSBU 200 500) ∧
    multaAmbientalPersonaJuridica (sustanciasPeligrosas 2) = some (multaSBU 500 1000) := by decide

/-- Las quemas culposas (tres a seis meses) no caen en ningún numeral del Art. 258. -/
theorem quema_culposa_sin_multa_258 :
    multaAmbientalPersonaJuridica CasoIncendio.quemaCulposa.pena = none := by decide

/-- Art. 259: "Se podrá reducir hasta un cuarto de las penas contenidas en este Capítulo, cuando la
persona que ha cometido la infracción, adopte las medidas y acciones que compensen los daños
ambientales." Para una pena dada, el rango en que puede quedar. -/
def atenuanteAmbiental (pena : Nat) : Rango := ⟨3 * pena / 4, pena⟩

/-- Reparar el daño de una contaminación de agua con pena de cinco años la deja en no menos de
unos tres años y nueve meses. -/
example : atenuanteAmbiental (anios 5) = ⟨1368, 1825⟩ := by decide

/-! ## Sección Sexta: recursos mineros y combustibles -/

/-- Art. 260: la actividad ilícita de recursos mineros "será sancionada con pena privativa de
libertad de dieciséis a veinte años."

Art. 260: "En caso de minería artesanal será sancionada con pena privativa de libertad de trece a
dieciséis años".

Art. 260: "Si producto de este ilícito se ocasionan daños al ambiente, será sancionada con pena
privativa de libertad de veintidós a veintiséis años."

Art. 260: si se comete como parte de la delincuencia organizada "se sancionará con pena privativa
de libertad de veintiséis a treinta años y multa de 1000 a 1500 salarios básicos unificados del
trabajador en general." -/
inductive CasoMineria where
  | general
  | artesanal
  | danioAmbiental
  | delincuenciaOrganizada
  deriving Repr, DecidableEq

def CasoMineria.pena : CasoMineria → Rango
  | .general => rangoAnios 16 20
  | .artesanal => rangoAnios 13 16
  | .danioAmbiental => rangoAnios 22 26
  | .delincuenciaOrganizada => rangoAnios 26 30

def multaMineriaOrganizada : Rango := multaSBU 1000 1500

/-- El rango general de la minería ilegal, dieciséis a veinte años, no está en la tabla del
Art. 70 (I-506); sí está en el numeral 3 del Art. 258. -/
theorem mineria_general_y_multas :
    escalaDe CasoMineria.general.pena = none ∧
    multaAmbientalPersonaJuridica CasoMineria.general.pena = some (multaSBU 500 1000) := by decide

/-- La multa propia de la minería organizada coincide con la del numeral 15 del Art. 70. -/
theorem multa_mineria_organizada_como_tabla :
    multaMineriaOrganizada = EscalaMulta.veintiseisATreintaAnios.porcentajeSBU := rfl

/-- Art. 261: quien financie o suministre maquinaria para la minería ilegal "será sancionada con
pena privativa de libertad de tres a cinco años." -/
def financiamientoMineria : Rango := rangoAnios 3 5

/-- Las tres formas de paralizar el servicio de combustibles (Art. 262). -/
inductive CasoParalizacion where
  | simple
  /-- Falta combustible en cantones de una provincia, o se afectan servicios esenciales. -/
  | cantonesOServicios
  /-- Falta combustible en dos o más provincias, o se busca financiar el crimen organizado. -/
  | provinciasOCrimenOrganizado
  deriving Repr, DecidableEq

/-- Art. 262: quien paralice el servicio de combustibles "será sancionada con pena privativa de
libertad de uno a tres años."

Art. 262: "La pena será de tres a cinco años cuando la conducta produzca desabastecimiento en uno o más
cantones de una misma provincia".

Art. 262: "La pena será de cinco a siete años cuando la conducta produzca desabastecimiento en dos o más
provincias". -/
def paralizacionCombustibles : CasoParalizacion → Rango
  | .simple => rangoAnios 1 3
  | .cantonesOServicios => rangoAnios 3 5
  | .provinciasOCrimenOrganizado => rangoAnios 5 7

def ambiente : List Rango :=
  [invasionAreasProtegidas false, CasoIncendio.simple.pena, CasoIncendio.muerte.pena,
    floraFaunaSilvestre false, patrimonioGenetico false, lesionesAnimal false false,
    lesionesAnimal true false, abusoSexualAnimal false, abusoSexualAnimal true,
    muerteAnimal false false, muerteAnimal true false, peleasAnimales 0, peleasAnimales 1,
    peleasAnimales 2, aguaOSuelo false, contaminacionAire, sustanciasPeligrosas 0,
    sustanciasPeligrosas 1, sustanciasPeligrosas 2, falsedadAmbiental false,
    CasoMineria.artesanal.pena, CasoMineria.danioAmbiental.pena,
    CasoMineria.delincuenciaOrganizada.pena, financiamientoMineria,
    paralizacionCombustibles .simple, paralizacionCombustibles .cantonesOServicios,
    paralizacionCombustibles .provinciasOCrimenOrganizado]

/-- Todos los rangos de los Arts. 245 a 262 están bien formados y caben en el Art. 59. -/
theorem ambiente_validos :
    rangosValidos (CasoIncendio.quemaCulposa.pena :: CasoMineria.general.pena ::
      patrimonioGenetico true :: ambiente) = true := by decide

/-- Fuera de la quema culposa, el acceso genético comercial y la minería general, todos tienen
numeral en el Art. 70. -/
theorem ambiente_con_multa : rangosConMulta ambiente = true := by decide

end LeyesEcuador.COIP
