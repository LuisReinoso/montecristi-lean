import LeyesEcuador.COIP.COIPPropiedadSalud
import LeyesEcuador.Constitucion.Salud

/-!
# Desatención de salud, drogas y sistemas informáticos (COIP, Arts. 218 a 234)

Autor: Daniel Sánchez

Las penas por desatender una emergencia de salud, por producir o traficar sustancias catalogadas
sujetas a fiscalización y por atacar los sistemas de información. En el tráfico (Art. 220) la pena
depende de la escala de la cantidad, que fija otra norma y el modelo recibe como dato. Con varias
sustancias en un mismo hecho rige la escala más grave, sin acumulación: es la regla del concurso
ideal del Art. 21.
-/

namespace LeyesEcuador.COIP

/-! ## Art. 218: desatención del servicio de salud -/

/-- Art. 218: quien se niegue a atender una emergencia "será sancionada con pena privativa de
libertad de uno a tres años."

Art. 218: si se produce la muerte, "la persona será sancionada con pena privativa de libertad de
trece a dieciséis años."

Art. 218: la persona jurídica, "multa de treinta a cincuenta salarios básicos unificados del
trabajador en general y su clausura temporal." -/
def desatencionSalud (muerte : Bool) : Rango :=
  if muerte then rangoAnios 13 16 else rangoAnios 1 3

def multaDesatencionPersonaJuridica : Rango := multaSBU 30 50

/-! ## Arts. 219 a 228: sustancias catalogadas sujetas a fiscalización -/

/-- Art. 219, numeral 1: quien produzca sustancias estupefacientes o psicotrópicas "será sancionada
con pena privativa de libertad de trece a dieciséis años."

Art. 219, numeral 2: quien produzca precursores "será sancionada con pena privativa de libertad de
siete a diez años y multa de veinte a treinta salarios básicos unificados del trabajador en
general." -/
def produccionIlicita (precursores : Bool) : Rango :=
  if precursores then rangoAnios 7 10 else rangoAnios 13 16

def multaProduccionPrecursores : Rango := multaSBU 20 30

/-- Las cuatro escalas del tráfico de sustancias estupefacientes y psicotrópicas. La cantidad que
corresponde a cada una la fija la normativa pertinente, y el modelo la recibe como dato. -/
inductive Escala where
  | minima
  | mediana
  | alta
  | gran
  deriving Repr, DecidableEq

/-- Art. 220, numeral 1, literal a: "Mínima escala: de tres a cinco años."

Art. 220, numeral 1, literal b: "Mediana escala: de cinco a siete años."

Art. 220, numeral 1, literal c: "Alta escala: de diecinueve a veintidós años."

Art. 220, numeral 1, literal d: "Gran escala: de veintidós a veintiséis años". -/
def Escala.pena : Escala → Rango
  | .minima => rangoAnios 3 5
  | .mediana => rangoAnios 5 7
  | .alta => rangoAnios 19 22
  | .gran => rangoAnios 22 26

/-- Art. 220, numeral 2: el tráfico de precursores "será sancionada con pena privativa de libertad
de siete a diez años." -/
def traficoPrecursores : Rango := rangoAnios 7 10

/-- Art. 220: si las sustancias se entregan a niñas, niños o adolescentes, "se impondrá el máximo de
la pena aumentada en un tercio." Es el aumento de la reincidencia (Art. 57). -/
def traficoAMenores (e : Escala) : Nat := penaReincidencia e.pena

/-- El tráfico de gran escala a menores llega a treinta y cuatro años y casi ocho meses: dentro de
los cuarenta del Art. 59. -/
example : traficoAMenores .gran = 12653 ∧ penaValida (traficoAMenores .gran) = true := by decide

/-- Art. 220: "En el caso de tráfico de varias sustancias en un mismo hecho, se iniciará un solo
proceso penal por el delito fin de tráfico y se impondrá la pena que corresponda a la escala de la
sustancia con mayor reproche. En este caso no habrá acumulación de penas." Las penas, en días,
de la escala de cada sustancia. -/
def traficoVariasSustancias (penas : List Nat) : Nat := concursoIdeal penas

/-- Es la regla del concurso ideal (Art. 21), y nunca da más que acumular. -/
theorem varias_sustancias_sin_acumular (penas : List Nat) (h : masGrave penas ≤ penaMaxima) :
    traficoVariasSustancias penas ≤ concursoReal penas [] := by
  have := ideal_no_supera_real penas [] (by simpa using h)
  simpa [traficoVariasSustancias, concursoIdeal] using this

/-- Las escalas crecen, y entre la mediana y la alta hay un salto de doce años. -/
theorem escalas_crecen :
    Escala.minima.pena.max = Escala.mediana.pena.min ∧
    Escala.alta.pena.min = Escala.mediana.pena.max + anios 12 ∧
    Escala.alta.pena.max = Escala.gran.pena.min := by decide

/-- La mínima escala cabe en la conciliación por pena (Art. 663, numeral 1); la mediana ya no. -/
theorem minima_escala_y_conciliacion :
    conciliacionProcede Escala.minima.pena.max false false 0 0 false = true ∧
    conciliacionProcede Escala.mediana.pena.max false false 0 0 false = false := by decide

/-- Art. 220: "La tenencia o posesión de sustancias estupefacientes o psicotrópicas para uso o
consumo personal en las cantidades establecidas por la normativa correspondiente, no será
punible".

Art. 220: "Las cantidades establecidas en los umbrales o escalas previstas en la normativa
correspondiente, serán meramente referenciales para determinar el tráfico o consumo."

Art. 220: la tenencia de fármacos con principio activo del cannabis con fines terapéuticos "no será
punible, siempre que se demuestre el padecimiento de una enfermedad a través de un diagnóstico
profesional."

La tenencia es punible solo si el juez determina el propósito de comercializar; la cantidad es un
indicio que el juez valora, no la regla, y el modelo no la usa. -/
def tenenciaPunible (propositoDeComercializar cannabisTerapeuticoConDiagnostico : Bool) : Bool :=
  propositoDeComercializar && !cannabisTerapeuticoConDiagnostico

/-- Sin propósito de comercializar no hay delito. -/
theorem sin_proposito_no_hay_trafico (c : Bool) : tenenciaPunible false c = false := rfl

/-- El Art. 220 respeta el Art. 364 de la Constitución: si la tenencia es punible, la conducta es
tráfico y no consumo. -/
theorem tenencia_punible_conforme_364 (proposito cannabis : Bool)
    (h : tenenciaPunible proposito cannabis = true) :
    Constitucion.criminalizacionPermitida
      (if proposito then .trafico else .consumoOcasional) = true := by
  cases proposito <;> cases cannabis <;> simp_all [tenenciaPunible] <;> decide

/-- Art. 221: quien financie u organice la producción o el tráfico "será sancionada con pena
privativa de libertad de dieciséis a diecinueve años y multa de seiscientos a mil doscientos
salarios básicos unificados del trabajador en general." -/
def financiamientoTrafico : Rango × Rango := (rangoAnios 16 19, multaSBU 600 1200)

/-- Art. 222: la siembra o cultivo con fines de comercialización "será sancionada con pena privativa
de libertad de uno a tres años". -/
def siembraCultivo : Rango := rangoAnios 1 3

/-- Art. 223: el suministro sin consentimiento "será sancionada con pena privativa de libertad de
uno a tres años." -/
def suministroSustancias : Rango := rangoAnios 1 3

/-- Art. 224: la prescripción injustificada "será sancionado con pena privativa de libertad de uno
a tres años."

Art. 224: a incapaces, embarazadas, personas con discapacidad o adultos mayores, "será sancionado
con pena privativa de libertad de tres a cinco años." -/
def prescripcionInjustificada (grupoProtegido : Bool) : Rango :=
  if grupoProtegido then rangoAnios 3 5 else rangoAnios 1 3

/-- Art. 225: poner sustancias para incriminar a otra persona "será sancionada con pena privativa
de libertad de cinco a siete años."

Art. 225: si quien lo hace "es servidor público o finge cumplir órdenes de autoridad competente, será
sancionada con el máximo de la pena privativa de libertad." -/
def incriminacionMalaFe (servidorPublicoOFingeOrdenes : Bool) : Rango :=
  if servidorPublicoOFingeOrdenes then ⟨anios 7, anios 7⟩ else rangoAnios 5 7

/-- Sembrar droga para incriminar pesa como la mediana escala del tráfico. -/
theorem incriminar_como_mediana_escala : incriminacionMalaFe false = Escala.mediana.pena := rfl

/-! ## Arts. 229 a 234: sistemas de información -/

/-- Art. 229: la revelación ilegal de bases de datos "será sancionada con pena privativa de
libertad de uno a tres años."

Art. 229: si la comete un servidor público o un empleado bancario, "será sancionada con pena
privativa de libertad de tres a cinco años." -/
def revelacionBaseDatos (servidorOBancario : Bool) : Rango :=
  if servidorOBancario then rangoAnios 3 5 else rangoAnios 1 3

/-- Art. 230: "Será sancionada con pena privativa de libertad de tres a cinco años" la
interceptación ilegal de datos. -/
def interceptacionDatos : Rango := rangoAnios 3 5

/-- Art. 231: la transferencia electrónica no consentida "será sancionada con pena privativa de
libertad de tres a cinco años." -/
def transferenciaElectronica : Rango := rangoAnios 3 5

/-- Art. 232: el ataque a sistemas informáticos "será sancionada con pena privativa de libertad de
tres a cinco años."

Art. 232: sobre bienes de un servicio público o de seguridad ciudadana, "la pena será de cinco a
siete años de privación de libertad." -/
def ataqueSistemas (servicioPublico : Bool) : Rango :=
  if servicioPublico then rangoAnios 5 7 else rangoAnios 3 5

/-- Art. 233: quien destruya información clasificada "será sancionada con pena privativa de libertad
de cinco a siete años."

Art. 233: el servidor que la obtenga por medios electrónicos "será sancionado con pena privativa de
libertad de tres a cinco años."

Art. 233: el custodio que revele información que compromete la seguridad del Estado "será
sancionado con pena privativa de libertad de siete a diez años y la inhabilitación para ejercer un
cargo o función pública por seis meses". -/
def informacionReservada : Fin 3 → Rango
  | 0 => rangoAnios 5 7
  | 1 => rangoAnios 3 5
  | 2 => rangoAnios 7 10

def inhabilitacionInformacionReservada : Nat := meses 6

/-- Art. 234, numeral 1: el acceso no consentido "será sancionada con la pena privativa de la
libertad de tres a cinco años."

Art. 234, numeral 2: el acceso para explotarlo "será sancionada con la pena privativa de la libertad
de tres a cinco años." -/
def accesoNoConsentido : Rango := rangoAnios 3 5

def drogasInformatica : List Rango :=
  [desatencionSalud false, desatencionSalud true, produccionIlicita false, produccionIlicita true,
    Escala.minima.pena, Escala.mediana.pena, Escala.alta.pena, Escala.gran.pena,
    traficoPrecursores, financiamientoTrafico.1, siembraCultivo, suministroSustancias,
    prescripcionInjustificada false, prescripcionInjustificada true, incriminacionMalaFe false,
    revelacionBaseDatos false, revelacionBaseDatos true, interceptacionDatos,
    transferenciaElectronica, ataqueSistemas false, ataqueSistemas true, informacionReservada 0,
    informacionReservada 1, informacionReservada 2, accesoNoConsentido]

/-- Todos los rangos de los Arts. 218 a 234 están bien formados y caben en el Art. 59. -/
theorem drogas_informatica_validos : rangosValidos drogasInformatica = true := by decide

/-- Todos tienen numeral en el Art. 70. -/
theorem drogas_informatica_con_multa : rangosConMulta drogasInformatica = true := by decide

end LeyesEcuador.COIP
