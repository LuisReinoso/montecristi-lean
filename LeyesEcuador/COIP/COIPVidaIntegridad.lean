import LeyesEcuador.COIP.COIPDerechoHumanitario

/-!
# Delitos contra la vida y la integridad personal (COIP, Arts. 141 a 154.2)

Autor: Daniel Sánchez

Las penas del femicidio, el sicariato, el homicidio culposo, el aborto, la tortura, las lesiones,
el abandono, la intimidación, la instigación al suicidio y el hostigamiento. El asesinato
(Art. 140) y el homicidio (Art. 144) están en `Penas.lean`.

Las lesiones del Art. 152 se gradúan por los días de incapacidad. Su numeral 2 (dos meses a un
año) no tiene numeral en la tabla del Art. 70, y el modelo no le asigna multa (I-506). Los tercios y cuartos se redondean hacia abajo al día (I-502).
-/

namespace LeyesEcuador.COIP

/-! ## Sección Primera: delitos contra la inviolabilidad de la vida -/

/-- Art. 141: el femicidio "será sancionada con pena privativa de libertad de veintidós a veintiséis
años." -/
def femicidio : Rango := rangoAnios 22 26

/-- Art. 142: "Cuando concurran una o más de las siguientes circunstancias se impondrá el máximo de
la pena prevista en el artículo anterior". La pena del femicidio, en días, con o sin agravante
propia. -/
def penaFemicidio (circunstanciasDelArt142 : Nat) : Rango :=
  if 1 ≤ circunstanciasDelArt142 then ⟨femicidio.max, femicidio.max⟩ else femicidio

/-- Con una circunstancia del Art. 142 el femicidio llega a veintiséis años, el mínimo del
asesinato. -/
theorem femicidio_agravado_toca_el_asesinato : (penaFemicidio 1).min = asesinato.min := by decide

/-- Art. 143: el sicariato "será sancionada con pena privativa de libertad de veintiséis a treinta
años."

Art. 143: "La sola publicidad u oferta de sicariato será sancionada con pena privativa de libertad
de siete a diez años." -/
def sicariato : Rango := rangoAnios 26 30

def publicidadSicariato : Rango := rangoAnios 7 10

/-- Art. 143: "La misma pena será aplicable a la persona, que en forma directa o por intermediación,
encargue u ordene el cometimiento de este ilícito." El sicariato pesa como el asesinato. -/
theorem sicariato_como_asesinato : sicariato = asesinato := rfl

/-- Art. 145: "La persona que por culpa mate a otra, será sancionada con pena privativa de libertad
de tres a cinco años." -/
def homicidioCulposo : Rango := rangoAnios 3 5

/-- Art. 146: la muerte por infringir un deber objetivo de cuidado en la profesión "será sancionada
con pena privativa de libertad de uno a tres años."

Art. 146: "Será sancionada con pena privativa de libertad de tres a cinco años si la muerte se
produce por acciones innecesarias, peligrosas e ilegítimas." -/
def malaPractica (accionesInnecesariasPeligrosasEIlegitimas : Bool) : Rango :=
  if accionesInnecesariasPeligrosasEIlegitimas then rangoAnios 3 5 else rangoAnios 1 3

/-- La mala práctica calificada pesa como el homicidio culposo; la simple, menos. -/
theorem mala_practica_y_culposo :
    malaPractica true = homicidioCulposo ∧ (malaPractica false).max = homicidioCulposo.min := by
  decide

/-- Art. 147: si el aborto causa la muerte de la mujer, la pena es "de siete a diez años, si la
mujer ha consentido en el aborto; y, con pena privativa de libertad de trece a dieciséis años, si
ella no lo ha consentido." -/
def abortoConMuerte (consintio : Bool) : Rango :=
  if consintio then rangoAnios 7 10 else rangoAnios 13 16

/-- Art. 148: el aborto no consentido "será sancionada con pena privativa de libertad de cinco a
siete años."

Art. 148: "Si los medios empleados no han tenido efecto, se sancionará como tentativa." -/
def abortoNoConsentido : Rango := rangoAnios 5 7

/-- La tentativa de aborto no consentido, sobre el máximo: de veintiocho meses a cuatro años y
casi siete meses (Art. 39). -/
example : penaTentativa abortoNoConsentido.max = ⟨851, 1703⟩ := by decide

/-- Art. 149: "La persona que haga abortar a una mujer que ha consentido en ello, será sancionada
con pena privativa de libertad de uno a tres años."

Art. 149: "La mujer que cause su aborto o permita que otro se lo cause, será sancionada con pena
privativa de libertad de seis meses a dos años." -/
def abortoConsentidoTercero : Rango := rangoAnios 1 3

def abortoConsentidoMujer : Rango := ⟨meses 6, anios 2⟩

/-- Art. 150: el aborto practicado por un médico u otro profesional de la salud capacitado, con el
consentimiento de la mujer o de su representante, "no será punible en los siguientes casos".

Art. 150, numeral 1: "Si se ha practicado para evitar un peligro para la vida o salud de la mujer
embarazada y si este peligro no puede ser evitado por otros medios."

Art. 150, numeral 2: "Si el embarazo es consecuencia de una violación". La Corte Constitucional
declaró inconstitucional el resto del numeral (sentencia 34-19-IN/21): vale para toda mujer. -/
def abortoNoPunible (profesionalSalud consentimiento peligroInevitable violacion : Bool) : Bool :=
  profesionalSalud && consentimiento && (peligroInevitable || violacion)

/-- Sin profesional de la salud o sin consentimiento, ninguna causal vuelve no punible el
aborto. -/
theorem aborto_no_punible_pide_profesional_y_consentimiento (p c v : Bool) :
    abortoNoPunible false c p v = false ∧ abortoNoPunible true false p v = false := by
  cases p <;> cases c <;> cases v <;> decide

/-! ## Sección Segunda: delitos contra la integridad personal -/

/-- Art. 151: la tortura "será sancionada con pena privativa de libertad de siete a diez años."

Art. 151: "La persona que incurra en alguna de las siguientes circunstancias será sancionada con
pena privativa de libertad de diez a trece años".

Art. 151: "La o el servidor público que tenga competencia para evitar la comisión de la infracción
de tortura y omita hacerlo, será sancionado con pena privativa de libertad de cinco a siete años." -/
def tortura (agravada : Bool) : Rango := if agravada then rangoAnios 10 13 else rangoAnios 7 10

def omisionDeEvitarTortura : Rango := rangoAnios 5 7

/-- Art. 151, numeral 4: "Se cometa en persona con discapacidad, menor de dieciocho años, mayor de
sesenta y cinco años o mujer embarazada." La edad en años cumplidos (I-511, I-513). -/
def torturaAgravadaPorVictima (edad : Nat) (discapacidad embarazada : Bool) : Bool :=
  decide (edad < 18) || decide (65 ≤ edad) || discapacidad || embarazada

/-- La tortura en conflicto armado (Art. 119) parte donde termina la tortura agravada. -/
theorem tortura_en_conflicto_mas_grave : (tortura true).max = torturaPersonaProtegida.min := by
  decide

/-- Art. 152, numeral 1: "Si como resultado de las lesiones se produce en la víctima un daño,
enfermedad o incapacidad de cuatro a ocho días, será sancionada con pena privativa de libertad de
treinta a sesenta días."

Art. 152, numeral 2: "Si produce a la víctima un daño, incapacidad o enfermedad de nueve a treinta
días, será sancionada con pena privativa de libertad de dos meses a un año."

Art. 152, numeral 3: "Si produce a la víctima un daño, incapacidad o enfermedad de treinta y uno a
noventa días, será sancionada con pena privativa de libertad de uno a tres años."

Art. 152, numeral 4: una incapacidad o enfermedad "que no siendo permanente, supere los noventa
días, será sancionada con pena privativa de libertad de tres a cinco años."

La pena según los días de incapacidad. Con menos de cuatro días no hay delito de lesiones. -/
def lesionesPorDias (dias : Nat) : Option Rango :=
  if dias < 4 then none
  else if dias ≤ 8 then some ⟨30, 60⟩
  else if dias ≤ 30 then some ⟨meses 2, anios 1⟩
  else if dias ≤ 90 then some (rangoAnios 1 3)
  else some (rangoAnios 3 5)

/-- Art. 152, numeral 5: la enajenación mental, la incapacidad permanente o la pérdida de un órgano
"será sancionada con pena privativa de libertad de cinco a siete años." -/
def lesionesPermanentes : Rango := rangoAnios 5 7

/-- Art. 152: "Si la lesión se produce durante concentraciones masivas, tumulto, conmoción popular,
evento deportivo o calamidad pública, será sancionada con el máximo de la pena privativa de
libertad prevista para cada caso, aumentada en un tercio." Es el mismo aumento que el de la
reincidencia (Art. 57). -/
def lesionesEnTumulto (r : Rango) : Nat := penaReincidencia r

/-- Art. 152: "La lesión causada por infringir un deber objetivo de cuidado, en cualquiera de los
casos anteriores, será sancionada con pena privativa de libertad de un cuarto de la pena mínima
prevista en cada caso." -/
def lesionesCulposas (r : Rango) : Nat := r.min / 4

/-- Treinta y un días de incapacidad ya son el numeral 3. -/
example : lesionesPorDias 30 = some ⟨60, 365⟩ ∧ lesionesPorDias 31 = some (rangoAnios 1 3) := by
  decide

/-- Una lesión permanente por culpa: un cuarto de cinco años, 456 días. -/
example : lesionesCulposas lesionesPermanentes = 456 := by decide

/-- La pena de las lesiones nunca baja al crecer los días de incapacidad. -/
theorem lesiones_crecen (d : Nat) :
    ((lesionesPorDias d).map Rango.max).getD 0 ≤ ((lesionesPorDias (d + 1)).map Rango.max).getD 0 := by
  simp only [lesionesPorDias, rangoAnios, meses, anios]
  repeat' split
  all_goals simp_all <;> omega

/-- Treinta a sesenta días son uno a dos meses (I-501): el numeral 2 del Art. 70. Las lesiones de
nueve a treinta días de incapacidad (dos meses a un año) no tienen numeral en la tabla (I-506); las
demás sí. -/
theorem lesiones_y_multa :
    escalaDe ⟨30, 60⟩ = some .unoADosMeses ∧ escalaDe ⟨meses 2, anios 1⟩ = none ∧
    rangosConMulta [rangoAnios 1 3, rangoAnios 3 5, lesionesPermanentes] = true := by decide

/-- Art. 117: lesiones permanentes a una persona protegida en conflicto armado: siete años más la
mitad, diez años y medio. -/
example : lesionPersonaProtegida lesionesPermanentes.max = 3832 := by decide

/-- Art. 153: el abandono de persona "será sancionada con pena privativa de libertad de uno a tres
años."

Art. 153: "Las lesiones producto del abandono de persona, se sancionarán con las mismas penas
previstas para el delito de lesiones, aumentadas en un tercio."

Art. 153: "Si se produce la muerte, la pena privativa de libertad será de dieciséis a diecinueve
años." -/
def abandonoPersona : Rango := rangoAnios 1 3

/-- Cada extremo del rango de las lesiones sube un tercio (I-518). -/
def lesionesPorAbandono (r : Rango) : Rango := ⟨r.min + r.min / 3, r.max + r.max / 3⟩

def abandonoConMuerte : Rango := rangoAnios 16 19

/-- El aumento de las lesiones por abandono es el del atentado a persona protegida (Art. 116). -/
theorem abandono_y_protegida (r : Rango) :
    lesionesPorAbandono r = atentadoSexualPersonaProtegida r := rfl

/-- Art. 154: la intimidación "será sancionada con pena privativa de libertad de uno a tres años."

Art. 154: "La pena será de tres a cinco años si la amenaza o intimidación se realiza contra una
servidora o servidor público". -/
def intimidacion (contraServidorPublico : Bool) : Rango :=
  if contraServidorPublico then rangoAnios 3 5 else rangoAnios 1 3

/-- Art. 154.1: "Será sancionada con pena privativa de la libertad de uno a tres años, la persona
que induzca o dirija" a otra a hacerse daño o poner fin a su vida. -/
def instigacionSuicidio : Rango := rangoAnios 1 3

/-- Art. 154.2: el hostigamiento "será sancionada con una pena privativa de la libertad de seis
meses a un año".

Art. 154.2: "Cuando la víctima sea menor de dieciocho años de edad, o persona con discapacidad o
cuando la persona no pueda comprender el significado del hecho o por cualquier causa no pueda
resistirlo, será sancionada con pena privativa de libertad de uno a tres años."

Art. 154.2: si de la afectación se derivan conductas autolesivas, se sancionará "con el máximo de
la pena establecida". -/
def hostigamiento (victimaVulnerable autolesion : Bool) : Rango :=
  let r := if victimaVulnerable then rangoAnios 1 3 else ⟨meses 6, anios 1⟩
  if autolesion then ⟨r.max, r.max⟩ else r

example : hostigamiento false true = ⟨365, 365⟩ := by decide

def vidaIntegridad : List Rango :=
  [femicidio, sicariato, publicidadSicariato, homicidioCulposo, malaPractica false,
    malaPractica true, abortoConMuerte true, abortoConMuerte false, abortoNoConsentido,
    abortoConsentidoTercero, abortoConsentidoMujer, tortura false, tortura true,
    omisionDeEvitarTortura, rangoAnios 1 3, rangoAnios 3 5, lesionesPermanentes, abandonoPersona,
    abandonoConMuerte, intimidacion false, intimidacion true, instigacionSuicidio,
    hostigamiento true false, hostigamiento false false]

/-- Todos los rangos de los Arts. 141 a 154.2 están bien formados y caben en el Art. 59. -/
theorem vida_integridad_validos : rangosValidos (⟨30, 60⟩ :: ⟨meses 2, anios 1⟩ :: vidaIntegridad) = true := by
  decide

/-- Fuera de las lesiones de nueve a treinta días, todos tienen numeral en el Art. 70. -/
theorem vida_integridad_con_multa : rangosConMulta (⟨30, 60⟩ :: vidaIntegridad) = true := by decide

end LeyesEcuador.COIP
