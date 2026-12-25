import LeyesEcuador.COIP.COIPLibertadSexual

/-!
# Integridad sexual (cierre), igualdad, intimidad, honor y libertades (COIP, Arts. 172 a 184)

Autor: Daniel Sánchez

Las últimas penas de la sección de integridad sexual y sus disposiciones comunes (Art. 175), y las
de los delitos de discriminación, odio, violación a la intimidad, revelación de secreto, difusión de
información restringida, violación de propiedad privada, calumnia y restricción de las libertades de
expresión y de culto.
-/

namespace LeyesEcuador.COIP

/-- Art. 172: la exhibición pública con fines sexuales de menores, mayores de sesenta y cinco años o
personas con discapacidad "será sancionada con pena privativa de libertad de de siete a diez
años." -/
def exhibicionSexual : Rango := rangoAnios 7 10

/-- Art. 172.1: la extorsión sexual "será sancionada con pena privativa de libertad de tres a cinco
años." -/
def extorsionSexual : Rango := rangoAnios 3 5

/-- Art. 173: el contacto con finalidad sexual con menores por medios electrónicos "será sancionada
con pena privativa de libertad de uno a tres años."

Art. 173: "Cuando el acercamiento se obtenga mediante coacción o intimidación, será sancionada con
pena privativa de libertad de tres a cinco años."

Art. 173: quien suplante una identidad para comunicaciones sexuales con un menor "será sancionada
con pena privativa de libertad de tres a cinco años." -/
def contactoSexualMenores (coaccionOSuplantacion : Bool) : Rango :=
  if coaccionOSuplantacion then rangoAnios 3 5 else rangoAnios 1 3

/-- Art. 174: la oferta de servicios sexuales con menores por medios electrónicos "será sancionada
con pena privativa de libertad de siete a diez años." -/
def ofertaServiciosSexualesMenores : Rango := rangoAnios 7 10

/-- Art. 175, numeral 5: "En los delitos sexuales, el consentimiento dado por la víctima menor de
dieciocho años de edad es irrelevante, excepto en los casos de personas mayores de catorce años que
se encuentren en capacidad de consentir en una relación sexual." La edad en años cumplidos
(I-04, I-511). -/
def consentimientoRelevante (edad : Nat) (capazDeConsentir : Bool) : Bool :=
  decide (18 ≤ edad) || (decide (14 ≤ edad) && capazDeConsentir)

/-- Por debajo de catorce años el consentimiento nunca cuenta: es la misma frontera de la violación
por edad (Art. 171, numeral 3). -/
theorem consentimiento_y_violacion_por_edad (e : Nat) (c : Bool) :
    consentimientoRelevante e c = true → violacionPorEdad e = false := by
  simp only [consentimientoRelevante, violacionPorEdad]
  cases c <;> by_cases h : 14 ≤ e <;> simp [h] <;> omega

/-- Art. 175, numeral 3: "Para estos delitos no será aplicable la atenuante prevista en el número 2
del artículo 45 de este Código." Los numerales del Art. 45 que cuentan en un delito sexual. -/
def atenuanteAplicableDelitoSexual (numeralArt45 : Nat) : Bool := numeralArt45 != 2

/-- Art. 176: la discriminación "será sancionada con pena privativa de libertad de uno a tres
años."

Art. 176: "Si la infracción puntualizada en este artículo es ordenada o ejecutada por las o los
servidores públicos, será sancionada con pena privativa de libertad de tres a cinco años." -/
def discriminacion (servidorPublico : Bool) : Rango :=
  if servidorPublico then rangoAnios 3 5 else rangoAnios 1 3

/-- Art. 177: los actos de odio "será sancionada con pena privativa de libertad de uno a tres
años."

Art. 177: "Si los actos de violencia provocan heridas a la persona, se sancionará con las penas
privativas de libertad previstas para el delito de lesiones agravadas en un tercio."

Art. 177: "Si los actos de violencia producen la muerte de una persona, será sancionada con pena
privativa de libertad de veintidós a veintiséis años." -/
def actosOdio : Rango := rangoAnios 1 3

def actosOdioConHeridas (lesiones : Rango) : Rango := lesionesPorAbandono lesiones

def actosOdioConMuerte : Rango := rangoAnios 22 26

/-- Los actos de odio con muerte pesan como el femicidio (Art. 141). -/
theorem odio_con_muerte_como_femicidio : actosOdioConMuerte = femicidio := rfl

/-- Art. 178: la violación a la intimidad "será sancionada con pena privativa de libertad de uno a
tres años." -/
def violacionIntimidad : Rango := rangoAnios 1 3

/-- Art. 179: quien revele un secreto conocido por su oficio "será sancionada con pena privativa de
libertad de seis meses a un año."

Art. 179: "Será sancionada con pena privativa de libertad de uno a tres años quien revele o divulgue
a terceros contenido digital, mensajes, correos, imágenes, audios o vídeos o cualquier otro
contenido íntimo de carácter sexual de una persona en contra de su voluntad." -/
def revelacionSecreto (contenidoIntimoSexual : Bool) : Rango :=
  if contenidoIntimoSexual then rangoAnios 1 3 else ⟨meses 6, anios 1⟩

/-- Art. 180: "La persona que difunda información de circulación restringida será sancionada con
pena privativa de libertad de uno a tres años." -/
def difusionInformacionRestringida : Rango := rangoAnios 1 3

/-- Art. 181: la violación de propiedad privada "será sancionada con pena privativa de libertad de
seis meses a un año."

Art. 181: "Si el hecho se ejecuta con violencia o intimidación, será sancionada con pena privativa
de libertad de uno a tres años."

Art. 181: quien lo haga en ejercicio de un servicio público o con orden falsa "será sancionada con
pena privativa de libertad de tres a cinco años." -/
inductive ViolacionPropiedad where
  | simple
  | conViolencia
  | porServidorPublico
  deriving Repr, DecidableEq

def ViolacionPropiedad.pena : ViolacionPropiedad → Rango
  | .simple => ⟨meses 6, anios 1⟩
  | .conViolencia => rangoAnios 1 3
  | .porServidorPublico => rangoAnios 3 5

/-- Art. 182: la calumnia "será sancionada con pena privativa de libertad de seis meses a dos
años."

Art. 182: "No habrá lugar a responsabilidad penal si el autor de calumnias, se retractare
voluntariamente antes de proferirse sentencia ejecutoriada". -/
def calumnia : Rango := ⟨meses 6, anios 2⟩

/-- Art. 182: "No será responsable de calumnias quien probare la veracidad de las imputaciones."
La prueba de la verdad no se admite si el delito imputado terminó en inocencia, sobreseimiento o
archivo.

Art. 182: la retractación antes de la sentencia ejecutoriada libera "siempre que la publicación de la
retractación se haga a costa del responsable, se cumpla en el mismo medio y con las mismas
características en que se difundió la imputación." -/
def calumniaPunible (pruebaVeracidad imputacionYaJuzgadaInocente retractacionAntesDeEjecutoria
    publicadaASuCostaEnElMismoMedio : Bool) : Bool :=
  !(pruebaVeracidad && !imputacionYaJuzgadaInocente) &&
    !(retractacionAntesDeEjecutoria && publicadaASuCostaEnElMismoMedio)

/-- Si el delito imputado ya terminó en inocencia, probar la veracidad no salva; retractarse a
tiempo y publicarlo en el mismo medio, sí. -/
theorem calumnia_sobre_inocente :
    calumniaPunible true true false false = true ∧ calumniaPunible true true true false = true ∧
      calumniaPunible true true true true = false := by decide

/-- Art. 183: quien coarte por medios violentos la libertad de expresión "será sancionada con pena
privativa de libertad de seis meses a dos años." -/
def restriccionExpresion : Rango := ⟨meses 6, anios 2⟩

/-- Art. 184: quien impida profesar un culto "será sancionada con pena privativa de libertad de seis
meses a dos años." -/
def restriccionCulto : Rango := ⟨meses 6, anios 2⟩

def igualdadIntimidad : List Rango :=
  [exhibicionSexual, extorsionSexual, contactoSexualMenores false, contactoSexualMenores true,
    ofertaServiciosSexualesMenores, discriminacion false, discriminacion true, actosOdio,
    actosOdioConMuerte, violacionIntimidad, revelacionSecreto false, revelacionSecreto true,
    difusionInformacionRestringida, ViolacionPropiedad.simple.pena,
    ViolacionPropiedad.conViolencia.pena, ViolacionPropiedad.porServidorPublico.pena, calumnia,
    restriccionExpresion, restriccionCulto]

/-- Todos los rangos de los Arts. 172 a 184 están bien formados y caben en el Art. 59. -/
theorem igualdad_intimidad_validos : rangosValidos igualdadIntimidad = true := by decide

/-- Todos tienen numeral en el Art. 70. -/
theorem igualdad_intimidad_con_multa : rangosConMulta igualdadIntimidad = true := by decide

end LeyesEcuador.COIP
