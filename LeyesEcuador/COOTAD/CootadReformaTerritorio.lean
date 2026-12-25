import LeyesEcuador.Basico

/-!
# Creación de cantones y parroquias y competencia vial según la reforma de 2026 (COOTAD, Arts. 22, 26, 42, 55 y 129)

Autor: Daniel Sánchez

Los requisitos de población para crear un cantón o una parroquia rural y quién
se encarga de cada vía. Son artículos que cambió la Ley Orgánica Reformatoria
al COOTAD (R.O.-3S. 425, 9-XII-2026). El consolidado de Lexis es anterior: las
citas de lo reformado se comparan con la transcripción de esa edición
(`data/reformas/cootad.txt`).
-/

namespace LeyesEcuador.COOTAD

/-! ## Art. 22: cantones -/

/-- Régimen de población del futuro cantón (Art. 22). -/
inductive RegimenDeCanton where
  | general
  /-- Franja fronteriza o provincia amazónica. -/
  | fronteraOAmazonia
  /-- Parroquia rural con los años de parroquialización dados; `anteriorA1830`
  es la existencia documentada antes del 13 de mayo de 1830 y `continuidad`, la
  continuidad histórica y cultural. -/
  | parroquiaHistorica (anios : Nat) (anteriorA1830 continuidad : Bool)
  deriving DecidableEq, Repr

/-- Art. 22: "a) Una población residente en el territorio del futuro cantón de al
menos cincuenta mil (50.000) habitantes, de los cuales, al menos doce mil (12.000)
deberán estar domiciliados en la futura cabecera cantonal". En la franja
fronteriza y en las provincias amazónicas la población "no podrá ser inferior a
diez mil (10.000) habitantes." La parroquia histórica necesita "Una población
residente mínima de veinte mil (20.000) habitantes" y "Al menos doscientos (200)
años de parroquialización y existencia documentada como unidad territorial con
anterioridad al 13 de mayo de 1830".

Las excepciones reemplazan toda la letra a), también el mínimo de la cabecera
(I-735). La población es la del último censo. -/
def poblacionParaCanton (habitantes enLaCabecera : Nat) : RegimenDeCanton → Bool
  | .general => decide (50000 ≤ habitantes) && decide (12000 ≤ enLaCabecera)
  | .fronteraOAmazonia => decide (10000 ≤ habitantes)
  | .parroquiaHistorica anios anteriorA1830 continuidad =>
    decide (20000 ≤ habitantes) && decide (200 ≤ anios) && anteriorA1830 && continuidad

/-- Art. 22: además, "que la parroquia o parroquias rurales que promueven el
proceso tengan al menos diez (10) años de creación". Ninguna excepción libera de
las letras b) a f): la delimitación, los informes y la consulta popular van como
un solo dato. -/
def cumpleRequisitosDeCanton (habitantes enLaCabecera : Nat) (regimen : RegimenDeCanton)
    (aniosDeCadaParroquia : List Nat) (delimitacionInformesYConsulta : Bool) : Bool :=
  poblacionParaCanton habitantes enLaCabecera regimen && aniosDeCadaParroquia.all (10 ≤ ·)
    && delimitacionInformesYConsulta

/-- Si la excepción de la frontera conservara el mínimo de doce mil en la
cabecera, los diez mil habitantes no alcanzarían nunca: la cabecera no puede
tener más gente que el cantón. Por eso se lee que reemplaza toda la letra a). -/
theorem cabecera_de_doce_mil_anularia_la_excepcion (habitantes enLaCabecera : Nat)
    (h : enLaCabecera ≤ habitantes) (hc : 12000 ≤ enLaCabecera) : 10000 < habitantes := by
  omega

/-- Un cantón que cumple el régimen general cumple también el de la frontera. -/
theorem general_implica_frontera (h c : Nat) (hg : poblacionParaCanton h c .general = true) :
    poblacionParaCanton h c .fronteraOAmazonia = true := by
  simp only [poblacionParaCanton, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- La consulta popular no se dispensa en ningún régimen. -/
theorem sin_consulta_no_hay_canton (h c : Nat) (r : RegimenDeCanton) (a : List Nat) :
    cumpleRequisitosDeCanton h c r a false = false := by
  simp [cumpleRequisitosDeCanton]

example : cumpleRequisitosDeCanton 50000 12000 .general [10, 40] true = true := by decide
example : cumpleRequisitosDeCanton 50000 11999 .general [10, 40] true = false := by decide
example : cumpleRequisitosDeCanton 20000 5000 (.parroquiaHistorica 200 true true) [200] true
    = true := by decide
example : cumpleRequisitosDeCanton 20000 5000 (.parroquiaHistorica 199 true true) [199] true
    = false := by decide

/-! ## Art. 26: parroquias rurales -/

/-- Régimen de población de la futura parroquia rural (Art. 26). -/
inductive RegimenDeParroquia where
  | general
  /-- Cantón amazónico o de la franja fronteriza, con la justificación debida. -/
  | amazoniaOFrontera
  /-- Cantón conformado en su mayoría por población indígena, afroecuatoriana o
  montubia. -/
  | mayoriaDePueblos
  /-- Zona no delimitada cuya pertenencia se resolvió por consulta popular. -/
  | zonaResueltaPorConsulta
  /-- Conservación ambiental o del patrimonio, o unidad y supervivencia de
  comunidades, pueblos y nacionalidades (Arts. 57, literal v, y 87, literal t). -/
  | conservacionOPueblos
  deriving DecidableEq, Repr

/-- Art. 26: "a) Población residente no menor a diez mil (10.000) habitantes, de
los cuales por lo menos dos mil (2.000) deberán estar domiciliados en la cabecera
de la nueva parroquia". En los cantones amazónicos o de la frontera, "el
requisito de población para la creación de parroquias rurales será de dos mil
(2.000) habitantes en el territorio de la futura parroquia rural." En los de
mayoría indígena, afroecuatoriana o montubia "se podrán crear parroquias rurales
con un mínimo de cinco mil (5.000) habitantes." En las zonas no delimitadas, "el
requisito de población residente será de al menos cinco mil (5.000) habitantes".

La cifra especial reemplaza toda la letra a) (I-736).

Art. 57, literal v): "los concejos cantonales pueden constituir parroquias rurales
con un número menor de habitantes del previsto en este Código, observando en los
demás aspectos los mismos requisitos". El Código no fija otro mínimo. -/
def poblacionParaParroquia (habitantes enLaCabecera : Nat) : RegimenDeParroquia → Bool
  | .general => decide (10000 ≤ habitantes) && decide (2000 ≤ enLaCabecera)
  | .amazoniaOFrontera => decide (2000 ≤ habitantes)
  | .mayoriaDePueblos => decide (5000 ≤ habitantes)
  | .zonaResueltaPorConsulta => decide (5000 ≤ habitantes)
  | .conservacionOPueblos => true

/-- Art. 26: "Cuando la iniciativa sea de la ciudadanía de la parroquia rural, la
solicitud deberá estar firmada por al menos el diez por ciento (10%) de los
ciudadanos de la futura parroquia, mayores de dieciocho (18) años". -/
def firmasSuficientes (firmas ciudadanosMayoresDe18 : Nat) : Bool :=
  decide (10 * ciudadanosMayoresDe18 ≤ 100 * firmas)

/-- Requisitos del Art. 26. `firmas` es `none` si la iniciativa no es ciudadana.
`limitaConOtroPais` exige además el informe de defensa o relaciones exteriores. -/
def cumpleRequisitosDeParroquia (habitantes enLaCabecera ciudadanosMayoresDe18 : Nat)
    (regimen : RegimenDeParroquia) (firmas : Option Nat)
    (delimitacionEInformes limitaConOtroPais informeDeDefensaOCancilleria : Bool) : Bool :=
  poblacionParaParroquia habitantes enLaCabecera regimen
    && (match firmas with
        | none => true
        | some f => firmasSuficientes f ciudadanosMayoresDe18)
    && delimitacionEInformes && (!limitaConOtroPais || informeDeDefensaOCancilleria)

/-- El régimen general es el más exigente: quien lo cumple, cumple cualquiera. -/
theorem general_es_el_mas_exigente (h c : Nat) (r : RegimenDeParroquia)
    (hg : poblacionParaParroquia h c .general = true) : poblacionParaParroquia h c r = true := by
  cases r <;> simp only [poblacionParaParroquia, Bool.and_eq_true, decide_eq_true_eq] at * <;>
    omega

/-- Una parroquia rural recién creada con el mínimo general no llega a cantón: ni
por población ni por los diez años de creación. -/
example : cumpleRequisitosDeParroquia 10000 2000 6000 .general (some 600) true false false = true ∧
    cumpleRequisitosDeCanton 10000 2000 .general [0] true = false ∧
    cumpleRequisitosDeCanton 10000 2000 .fronteraOAmazonia [0] true = false := by decide

example : cumpleRequisitosDeParroquia 10000 2000 6000 .general (some 599) true false false
    = false := by decide
example : cumpleRequisitosDeParroquia 2000 300 1200 .amazoniaOFrontera none true true false
    = false := by decide

/-! ## Arts. 42, 55 y 129: quién se encarga de cada vía -/

/-- Clases de vía del Art. 129. -/
inductive ClaseDeVia where
  | troncalNacional
  | regional
  /-- Vía de ámbito provincial; `enZonaUrbana` dice si el tramo cae en suelo
  urbano según el plan de uso y gestión del suelo del cantón. -/
  | provincial (enZonaUrbana : Bool)
  | urbana
  | parroquialOVecinal
  deriving DecidableEq, Repr

/-- Gobierno titular de la competencia vial. -/
inductive TitularDeVia where
  | gobiernoCentral
  | regional
  | provincial
  | municipal
  | parroquialRural
  deriving DecidableEq, Repr

/-- Art. 129: al gobierno central le corresponde la rectoría "del sistema vial conformado por
las troncales nacionales y su señalización." Al regional, "el sistema vial de
ámbito regional en concordancia con las políticas nacionales." Al provincial, "el
sistema vial de ámbito provincial, que no incluya las zonas urbanas." Al
municipal, "las facultades de planificar, construir y mantener la vialidad
urbana."

Art. 42, letra b): "Planificar, construir y mantener el sistema vial de ámbito
provincial que no incluya las zonas urbanas, en concordancia con la
categorización de la Red Vial Provincial". Art. 55, literal c): "Planificar,
construir y mantener la vialidad urbana".

Art. 129: al parroquial rural, "las facultades de planificar y mantener, en
coordinación con el gobierno autónomo descentralizado provincial la vialidad
parroquial y vecinal, para el efecto se establecerán convenios entre ambos
niveles de gobierno". -/
def titularDeLaVia : ClaseDeVia → TitularDeVia
  | .troncalNacional => .gobiernoCentral
  | .regional => .regional
  | .provincial enZonaUrbana => if enZonaUrbana then .municipal else .provincial
  | .urbana => .municipal
  | .parroquialOVecinal => .parroquialRural

/-- Art. 129: "Cuando la continuidad de una vía del sistema provincial requiera la
intervención o mantenimiento de tramos que pertenezcan al sistema vial urbano",
la provincia y el municipio coordinan o delegan, "sin que ello altere la
titularidad de sus respectivas competencias constitucionales y legales." Si el
tramo se puede intervenir desde el gobierno dado. En la vía parroquial o vecinal la
provincia entra con el convenio. -/
def puedeIntervenir (via : ClaseDeVia) (quien : TitularDeVia) (hayDelegacion : Bool) : Bool :=
  decide (titularDeLaVia via = quien) ||
    (hayDelegacion && decide (via = .provincial true ∨ via = .parroquialOVecinal)
      && decide (quien = .provincial))

/-- El tramo urbano de una vía provincial es del municipio, y la prefectura solo
puede intervenirlo con un acuerdo de coordinación o delegación. -/
theorem tramo_urbano_exige_acuerdo (d : Bool) :
    puedeIntervenir (.provincial true) .provincial d = d := by
  cases d <;> decide

/-- Fuera de la zona urbana la prefectura no necesita acuerdo. -/
theorem tramo_rural_es_provincial (d : Bool) :
    puedeIntervenir (.provincial false) .provincial d = true := by
  cases d <;> decide

end LeyesEcuador.COOTAD
