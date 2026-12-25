import LeyesEcuador.COIP.COIPAmbiente

/-!
# Hidrocarburos, tutela judicial efectiva y eficiencia de la administración pública (COIP, Arts. 263 a 282)

Autor: Daniel Sánchez

Las penas de los delitos contra la actividad hidrocarburífera, contra la tutela judicial efectiva
(prevaricato, perjurio, obstrucción de la justicia, fraude procesal, evasión, ingreso de artículos
prohibidos, omisión de denuncia) y las primeras de los delitos contra la eficiencia de la
administración pública: peculado, enriquecimiento ilícito, cohecho, concusión e incumplimiento de
decisiones legítimas.

El enriquecimiento ilícito se gradúa por el incremento patrimonial en salarios básicos unificados.
El texto deja sin rango un incremento de exactamente cuatrocientos salarios; el modelo le da el
rango intermedio (I-519).
-/

namespace LeyesEcuador.COIP

open Acuerdos

/-! ## Arts. 263 a 267: hidrocarburos -/

/-- Art. 263: la adulteración de combustibles "será sancionada con pena privativa de libertad de uno
a tres años." -/
def adulteracionCombustibles : Rango := rangoAnios 1 3

/-- Art. 264, literal a: "Mínima escala, de uno a tres años."

Art. 264, literal b: "Mediana escala, de tres a cinco años."

Art. 264, literal c: "Alta escala, de cinco a siete años."

Art. 264, literal d: "Gran escala, de siete a diez años."

Art. 265: en provincias fronterizas, puertos o mar territorial cada escala tiene su pena.

Art. 265, literal a: "Mínima escala, de tres a cinco años."

Art. 265, literal b: "Mediana escala, de cinco a siete años."

Art. 265, literal c: "Alta escala, de siete a diez años."

Art. 265, literal d: "Gran escala, de diez a trece años."

Las cantidades de cada escala las fija la autoridad competente y el modelo recibe la escala como
dato. -/
def comercioIlegalCombustibles (zonaFronteriza : Bool) : Escala → Rango
  | .minima => if zonaFronteriza then rangoAnios 3 5 else rangoAnios 1 3
  | .mediana => if zonaFronteriza then rangoAnios 5 7 else rangoAnios 3 5
  | .alta => if zonaFronteriza then rangoAnios 7 10 else rangoAnios 5 7
  | .gran => if zonaFronteriza then rangoAnios 10 13 else rangoAnios 7 10

/-- En la frontera cada escala lleva la pena de la escala siguiente. -/
theorem frontera_sube_una_escala :
    comercioIlegalCombustibles true .minima = comercioIlegalCombustibles false .mediana ∧
    comercioIlegalCombustibles true .mediana = comercioIlegalCombustibles false .alta ∧
    comercioIlegalCombustibles true .alta = comercioIlegalCombustibles false .gran := by decide

/-- La mediana escala de combustibles pesa como la mínima escala de drogas (Art. 220). -/
theorem combustibles_mediana_como_drogas_minima :
    comercioIlegalCombustibles false .mediana = Escala.minima.pena := rfl

/-- Art. 266, literal a: "Mínima escala, de tres a cinco años."

Art. 266, literal b: "Mediana escala, de cinco a siete años."

Art. 266, literal c: "Alta escala, de siete a diez años."

Art. 266, literal d: "Gran escala, de diez a trece años." -/
def sustraccionHidrocarburos : Escala → Rango
  | .minima => rangoAnios 3 5
  | .mediana => rangoAnios 5 7
  | .alta => rangoAnios 7 10
  | .gran => rangoAnios 10 13

/-- Sustraer hidrocarburos pesa lo mismo que comerciarlos en la frontera. -/
theorem sustraer_como_comerciar_en_frontera (e : Escala) :
    sustraccionHidrocarburos e = comercioIlegalCombustibles true e := by cases e <;> rfl

/-- Cómo suben las penas de los Arts. 264 a 266. -/
inductive AgravanteHidrocarburos where
  | ninguna
  /-- Solo en el Art. 264: vehículos o depósitos modificados a sabiendas. -/
  | medioModificado
  /-- Arts. 264 y 265: financiar el crimen organizado; en el 265, también el contrabando. Art. 266:
  peligro para la vida, daño a la infraestructura o daño ambiental. -/
  | maximoMasUnTercio
  deriving Repr, DecidableEq

/-- Art. 264: con medios de transporte modificados "se impondrá el máximo de la escala aplicable."

Art. 264: si se financia o facilita a un grupo de delincuencia organizada, "se impondrá el máximo de la
pena prevista para la escala aplicable, incrementado en un tercio." -/
def penaHidrocarburosAgravada (r : Rango) : AgravanteHidrocarburos → Rango
  | .ninguna => r
  | .medioModificado => ⟨r.max, r.max⟩
  | .maximoMasUnTercio => ⟨r.max + r.max / 3, r.max + r.max / 3⟩

/-- El tercio adicional es el mismo que da una agravante general del Art. 47. -/
theorem tercio_como_agravante_general (r : Rango) :
    (penaHidrocarburosAgravada r .maximoMasUnTercio).max = (penaSegunCircunstancias r 0 1).max := by
  simp [penaHidrocarburosAgravada, penaSegunCircunstancias]

/-- Art. 264.1: las cantidades menores a la mínima escala son contravención, con "pena privativa de
libertad de treinta días." -/
def contravencionCombustibles : Nat := 30

/-- Art. 267: la persona jurídica "será sancionada con multa de quinientos a mil salarios básicos
unificados del trabajador en general." -/
def multaHidrocarburosPersonaJuridica : Rango := multaSBU 500 1000

/-- Art. 267: "Además de la multa, se impondrá la clausura temporal, por un plazo de treinta a ciento
ochenta días, del local o establecimiento en el que se haya cometido la infracción."

Art. 267: "En caso de reincidencia, se impondrá la clausura definitiva." `none` es la definitiva. -/
def clausuraHidrocarburos (reincidente : Bool) : Option Rango :=
  if reincidente then none else some ⟨30, 180⟩

/-- Art. 267.1: el servidor público que use o entregue información institucional para facilitar estos
delitos "será sancionado con pena privativa de libertad de tres a cinco años". -/
def informacionHidrocarburos : Rango := rangoAnios 3 5

/-- Art. 78.2: la reparación material al Estado "se calculará multiplicando la cantidad de producto,
expresada en galones o kilogramos, por la suma del doble del precio unitario oficial de venta en
terminal y el valor unitario del subsidio estatal aplicable a ese producto".

Art. 78.2: además "se incorporarán al cálculo los costos de reparación y restitución de los bienes
afectados" y los de restauración ambiental. Todo en centavos. -/
def reparacionHidrocarburos (cantidad precioTerminal subsidio danioInfraestructura
    danioAmbiental : Nat) : Nat :=
  cantidad * (2 * precioTerminal + subsidio) + danioInfraestructura + danioAmbiental

/-- Cien galones a US$ 2 con un subsidio de US$ 0,50 obligan a reparar US$ 450. -/
example : reparacionHidrocarburos 100 200 50 0 0 = 45000 := by decide

/-! ## Arts. 268 a 277: tutela judicial efectiva -/

/-- Art. 268: el prevaricato de jueces o árbitros "serán sancionados con pena privativa de libertad
de cinco a siete años y multa de veinte a treinta salarios básicos unificados del trabajador en
general. Se impondrá además la inhabilitación para el ejercicio de la profesión u oficio por doce
meses."

Art. 268: "Si se ha beneficiado a un grupo de delincuencia organizada o en delitos contra la
administración pública, se sancionará con pena privativa de libertad siete a diez años." -/
def prevaricatoJueces (delincuenciaOrganizada : Bool) : Rango :=
  if delincuenciaOrganizada then rangoAnios 7 10 else rangoAnios 5 7

def multaPrevaricato : Rango := multaSBU 20 30

def inhabilitacionPrevaricato : Nat := meses 12

/-- Art. 269: el prevaricato de abogados "será sancionado con pena privativa de libertad de uno a
tres años." -/
def prevaricatoAbogados : Rango := rangoAnios 1 3

/-- Art. 270: quien falte a la verdad bajo juramento "será sancionada con pena privativa de libertad
de tres a cinco años; cuando lo hace sin juramento, cometa falso testimonio, será sancionada con
pena privativa de libertad de uno a tres años."

Art. 270: "Si el perjurio se comete en causa penal, será sancionada con pena privativa de libertad
de siete a diez años."

Art. 270: "Si el falso testimonio se comete en causa penal, será sancionada con pena privativa de
libertad de cinco a siete años." -/
def perjurioOFalsoTestimonio (juramento causaPenal : Bool) : Rango :=
  match juramento, causaPenal with
  | true, true => rangoAnios 7 10
  | true, false => rangoAnios 3 5
  | false, true => rangoAnios 5 7
  | false, false => rangoAnios 1 3

/-- Mentir bajo juramento pesa un escalón más que sin él, en causa penal o fuera de ella. -/
theorem juramento_agrava (c : Bool) :
    (perjurioOFalsoTestimonio false c).max = (perjurioOFalsoTestimonio true c).min := by
  cases c <;> decide

/-- Art. 270.1: la obstrucción de la justicia: "Será sancionada con pena privativa de libertad de
cinco a siete años y multa de veinticuatro a cuarenta salarios básicos unificados del trabajador en
general".

Art. 270.1: "Se aplicará el máximo de la pena prevista cuando se realice aprovechándose de una
declaratoria de emergencia o estado de excepción." -/
def obstruccionJusticia (emergencia : Bool) : Rango :=
  if emergencia then ⟨anios 7, anios 7⟩ else rangoAnios 5 7

def multaObstruccion : Rango := multaSBU 24 40

/-- La multa de la obstrucción es la del segundo escalón de la extorsión (Art. 185). -/
theorem multa_obstruccion_como_extorsion : multaObstruccion = (extorsion 1).2 := rfl

/-- Art. 271: la denuncia declarada maliciosa "será sancionada con pena privativa de libertad de
seis meses a un año." -/
def denunciaMaliciosa : Rango := ⟨meses 6, anios 1⟩

/-- Art. 272: el fraude procesal "será sancionada con pena privativa de libertad de uno a tres
años." -/
def fraudeProcesal : Rango := rangoAnios 1 3

/-- Art. 273: quien revele la identidad de un agente encubierto o testigo protegido "será sancionada
con pena privativa de libertad de cinco a siete años y multa de veinticuatro a cuarenta salarios
básicos unificados del trabajador en general."

Art. 273: si se causa la muerte o lesiones graves, "la pena privativa de libertad será de siete a
diez años y multa de cuarenta a ochenta salarios básicos unificados del trabajador en general." -/
def revelacionIdentidadProtegida (muerteOLesiones : Bool) : Rango × Rango :=
  if muerteOLesiones then (rangoAnios 7 10, multaSBU 40 80) else (rangoAnios 5 7, multaSBU 24 40)

/-- El Art. 273 usa las mismas penas y multas que el segundo y tercer escalón de la extorsión. -/
theorem revelacion_como_extorsion :
    revelacionIdentidadProtegida false = extorsion 1 ∧
      revelacionIdentidadProtegida true = extorsion 2 := by decide

/-- Art. 274: quien permita la evasión "será sancionada con pena privativa de libertad de uno a tres
años."

Art. 274: "Si el sujeto activo del delito es una servidora o un servidor público, la pena será de
tres a cinco años de privación de libertad."

Art. 274: "Si la infracción es culposa la pena será de seis meses a un año de privación de
libertad."

Art. 274: la persona privada de libertad que se evada "será sancionada con pena privativa de
libertad de uno a tres años." -/
inductive CasoEvasion where
  | quienLaPermite
  | servidorPublico
  | culposa
  | quienSeFuga
  deriving Repr, DecidableEq

def CasoEvasion.pena : CasoEvasion → Rango
  | .quienLaPermite => rangoAnios 1 3
  | .servidorPublico => rangoAnios 3 5
  | .culposa => ⟨meses 6, anios 1⟩
  | .quienSeFuga => rangoAnios 1 3

/-- Art. 275: el ingreso de artículos prohibidos a un centro de privación de libertad "será
sancionada con pena privativa de libertad de uno a tres años."

Art. 275: el de equipos de comunicación "será sancionado con el máximo de la pena establecida en el
artículo anterior." Tanto si se lee como el inciso anterior como si se lee como el Art. 274 (su
inciso primero), el máximo es de tres años.

Art. 275: el de armas o explosivos "será sancionado con pena privativa de libertad de cinco a siete
años."

Art. 275: si lo hace un servidor público del sistema, "será sancionado con el doble de la pena
máxima establecida." -/
inductive ArticuloProhibido where
  | sustanciasDineroOAlcohol
  | equiposDeComunicacion
  | armas
  deriving Repr, DecidableEq

def ArticuloProhibido.pena : ArticuloProhibido → Rango
  | .sustanciasDineroOAlcohol => rangoAnios 1 3
  | .equiposDeComunicacion => ⟨anios 3, anios 3⟩
  | .armas => rangoAnios 5 7

/-- La pena del servidor público: el doble del máximo. -/
def ingresoPorServidor (a : ArticuloProhibido) : Nat := 2 * a.pena.max

/-- Las dos lecturas de "artículo anterior" dan el mismo máximo. -/
theorem equipos_mismo_maximo :
    ArticuloProhibido.equiposDeComunicacion.pena.max = CasoEvasion.quienLaPermite.pena.max ∧
    ArticuloProhibido.equiposDeComunicacion.pena.max =
      ArticuloProhibido.sustanciasDineroOAlcohol.pena.max := by decide

/-- Un servidor que ingresa armas: catorce años, dentro del Art. 59. -/
example : ingresoPorServidor .armas = anios 14 := by decide

/-- Art. 276: la omisión de denuncia por profesión "será sancionada con pena privativa de libertad de
dos a seis meses."

Art. 276: "Si la omisión es por parte de quien sea el propietario, responsable o representante legal
de la institución pública o particular, se aplicará el máximo de la pena."

Art. 276: si se trata de delitos contra niñas, niños y adolescentes, "se aplicará el máximo de la
pena aumentada en un tercio." -/
def omisionDenunciaProfesional : Fin 3 → Rango
  | 0 => rangoMeses 2 6
  | 1 => ⟨meses 6, meses 6⟩
  | 2 =>
    let p := penaReincidencia (rangoMeses 2 6)
    ⟨p, p⟩

/-- Callar un delito contra un menor: seis meses más un tercio, ocho meses. -/
example : omisionDenunciaProfesional 2 = ⟨240, 240⟩ := by decide

/-- Art. 277: el servidor público que no denuncie "será sancionada con pena privativa de libertad de
quince a treinta días." -/
def omisionDenunciaServidor : Rango := ⟨15, 30⟩

/-! ## Arts. 278 a 282: eficiencia de la administración pública -/

/-- Art. 278: el peculado: "serán sancionados con pena privativa de libertad de diez a trece años."

Art. 278, numeral 1: "Con pena privativa de libertad de cinco a siete años".

Art. 278, numeral 2: "Con pena privativa de libertad de siete a diez años".

Art. 278, numeral 3: "Con pena privativa de libertad de diez a trece años".

Art. 278: "Se aplicará el máximo de la pena prevista en los siguientes casos: cuando se realice
aprovechándose de una declaratoria de emergencia o estado de excepción". -/
def peculado (numeral : Fin 3) (agravado : Bool) : Rango :=
  let r := match numeral with
    | 0 => rangoAnios 5 7
    | 1 => rangoAnios 7 10
    | 2 => rangoAnios 10 13
  if agravado then ⟨r.max, r.max⟩ else r

/-- El peculado del primer inciso y el del numeral 3 pesan como el homicidio (Art. 144). -/
theorem peculado_como_homicidio : peculado 2 false = homicidio := rfl

/-- Art. 278: los sentenciados "quedarán inhabilitadas o inhabilitados de por vida para el desempeño
de todo cargo público". -/
def inhabilitacionPeculadoPerpetua : Bool := true

/-- Art. 278: en las empresas públicas, el peculado se configura "especialmente cuando haya
reducción de ingresos de más del 10% en comparación con el ejercicio económico anterior".

Art. 278: "y cuando haya reducción del resultado operacional, o pérdida económica en comparación
con el ejercicio económico anterior, en más del 25% sin justificación alguna de por medio".

Las dos señales numéricas, con los valores de dos ejercicios en centavos; el resto (beneficio
propio, falta de justificación) se recibe como dato. Una pérdida se escribe con signo negativo. -/
def senalesPeculadoEmpresaPublica (ingresoAnterior ingresoActual : Nat)
    (resultadoAnterior resultadoActual : Int) : Bool :=
  decide (10 * ingresoAnterior < 100 * (ingresoAnterior - ingresoActual)) &&
    decide (25 * (resultadoAnterior.natAbs : Int) < 100 * (resultadoAnterior - resultadoActual))

/-- Ingresos que caen de 100 a 89 y resultado que cae de 100 a 74: las dos señales. -/
example : senalesPeculadoEmpresaPublica 100 89 100 74 = true ∧
    senalesPeculadoEmpresaPublica 100 90 100 74 = false := by decide

/-- La pérdida que crece de 1 a 5 también es señal. -/
example : senalesPeculadoEmpresaPublica 100 80 (-1) (-5) = true := by decide

/-- Art. 279: el incremento patrimonial injustificado "superior a cuatrocientos salarios básicos
unificados del trabajador en general, serán sancionados con pena privativa de libertad de siete a
diez años."

Art. 279: "Si el incremento del patrimonio es superior a doscientos y menor a cuatrocientos
salarios básicos unificados del trabajador en general, la pena privativa de libertad será de cinco
a siete años."

Art. 279: "Si el incremento del patrimonio es hasta doscientos salarios básicos unificados del
trabajador en general, la pena privativa de libertad será de tres a cinco años."

El incremento y el salario en centavos. Un incremento de exactamente cuatrocientos salarios recibe
el rango intermedio (I-519). -/
def enriquecimientoIlicito (incremento sbu : Nat) : Rango :=
  if incremento ≤ 200 * sbu then rangoAnios 3 5
  else if incremento ≤ 400 * sbu then rangoAnios 5 7
  else rangoAnios 7 10

/-- Con el salario de 2026, US$ 96.400 (doscientos salarios) quedan en el primer tramo y
US$ 192.801 ya pasan de cuatrocientos. -/
example : (salarioBasico 2026).map (enriquecimientoIlicito (usd 96400)) = some (rangoAnios 3 5) ∧
    (salarioBasico 2026).map (enriquecimientoIlicito (usd 192800)) = some (rangoAnios 5 7) ∧
    (salarioBasico 2026).map (enriquecimientoIlicito (usd 192800 + 1)) =
      some (rangoAnios 7 10) := by decide

/-- La pena nunca baja cuando el incremento crece. -/
theorem enriquecimiento_crece (a b s : Nat) (h : a ≤ b) :
    (enriquecimientoIlicito a s).max ≤ (enriquecimientoIlicito b s).max := by
  unfold enriquecimientoIlicito
  by_cases h1 : a ≤ 200 * s <;> by_cases h2 : a ≤ 400 * s <;> by_cases h3 : b ≤ 200 * s <;>
    by_cases h4 : b ≤ 400 * s <;> simp [h1, h2, h3, h4, rangoAnios, anios] <;> omega

/-- Art. 280: el cohecho "serán sancionados con pena privativa de libertad de tres a cinco años."

Art. 280: "Si la o el servidor público, ejecuta el acto o no realiza el acto debido, será sancionado
con pena privativa de libertad de cinco a siete años."

Art. 280: "Si la conducta descrita es para cometer otro delito, la o el servidor público, será
sancionado con pena privativa de libertad de siete a diez años."

Art. 280: "También se aplicará el máximo de la pena prevista cuando se realice aprovechándose de una
declaratoria de emergencia o estado de excepción."

Art. 280: la persona jurídica, "el pago de una multa de quinientos a mil salarios básicos unificados
del trabajador en general." Quien ofrece el soborno recibe las mismas penas. -/
def cohecho (numeral : Fin 3) (emergencia : Bool) : Rango :=
  let r := match numeral with
    | 0 => rangoAnios 3 5
    | 1 => rangoAnios 5 7
    | 2 => rangoAnios 7 10
  if emergencia then ⟨r.max, r.max⟩ else r

def multaCohechoPersonaJuridica : Rango := multaSBU 500 1000

/-- Art. 281: la concusión "serán sancionados con pena privativa de libertad de tres a cinco años."

Art. 281: "Si la conducta prevista en el párrafo anterior se realiza mediante violencias o
amenazas, la o el servidor público, será sancionado con pena privativa de libertad de cinco a siete
años."

Art. 281: "Se aplicará el máximo de la pena prevista cuando se realice aprovechándose de una
declaratoria de emergencia o estado de excepción." -/
def concusion (violencia emergencia : Bool) : Rango :=
  let r := if violencia then rangoAnios 5 7 else rangoAnios 3 5
  if emergencia then ⟨r.max, r.max⟩ else r

/-- La concusión sigue los dos primeros escalones del cohecho. -/
theorem concusion_como_cohecho (e : Bool) :
    concusion false e = cohecho 0 e ∧ concusion true e = cohecho 1 e := by
  cases e <;> decide

/-- Art. 282: quien incumpla órdenes legítimas "será sancionada con pena privativa de libertad de uno
a tres años."

Art. 282: el servidor militar o policial que no las cumpla "será sancionado con pena privativa de
libertad de tres a cinco años."

Art. 282: "Se aplicará el máximo de la pena prevista en el inciso segundo de este artículo, cuando la
o el servidor militar o policial desobedezca o se resista a cumplir requerimientos legítimos de la
Policía". -/
def incumplimientoDecisiones : Fin 3 → Rango
  | 0 => rangoAnios 1 3
  | 1 => rangoAnios 3 5
  | 2 => ⟨anios 5, anios 5⟩

def justiciaAdministracion : List Rango :=
  [adulteracionCombustibles, comercioIlegalCombustibles false .minima,
    comercioIlegalCombustibles false .mediana, comercioIlegalCombustibles false .alta,
    comercioIlegalCombustibles false .gran, comercioIlegalCombustibles true .gran,
    informacionHidrocarburos, prevaricatoJueces false,
    prevaricatoJueces true, prevaricatoAbogados, perjurioOFalsoTestimonio true true,
    perjurioOFalsoTestimonio true false, perjurioOFalsoTestimonio false true,
    perjurioOFalsoTestimonio false false, obstruccionJusticia false, denunciaMaliciosa,
    fraudeProcesal, (revelacionIdentidadProtegida false).1, (revelacionIdentidadProtegida true).1,
    CasoEvasion.quienLaPermite.pena, CasoEvasion.servidorPublico.pena, CasoEvasion.culposa.pena,
    ArticuloProhibido.sustanciasDineroOAlcohol.pena, ArticuloProhibido.armas.pena,
    omisionDenunciaProfesional 0, peculado 0 false, peculado 1 false,
    peculado 2 false, rangoAnios 3 5, rangoAnios 5 7, rangoAnios 7 10, cohecho 2 false,
    concusion false false, concusion true false, incumplimientoDecisiones 0,
    incumplimientoDecisiones 1]

/-- Todos los rangos de los Arts. 263 a 282 están bien formados y caben en el Art. 59. -/
theorem justicia_administracion_validos :
    rangosValidos (omisionDenunciaServidor :: justiciaAdministracion) = true := by decide

/-- Todos, salvo la contravención del Art. 277 (quince a treinta días, I-506), tienen numeral en el
Art. 70. -/
theorem justicia_administracion_con_multa : rangosConMulta justiciaAdministracion = true := by
  decide

end LeyesEcuador.COIP
