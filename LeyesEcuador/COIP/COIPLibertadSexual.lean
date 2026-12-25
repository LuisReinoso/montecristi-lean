import LeyesEcuador.COIP.COIPVidaIntegridad
import LeyesEcuador.COIP.COIPGravesViolaciones

/-!
# Violencia intrafamiliar, libertad personal e integridad sexual (COIP, Arts. 156 a 171.1)

Autor: Daniel Sánchez

Las penas de la violencia contra la mujer o miembros del núcleo familiar (delitos y
contravenciones), de los delitos contra la libertad personal (privación ilegal de libertad,
secuestro, desaparición involuntaria) y de los delitos contra la integridad sexual y reproductiva
hasta la violación incestuosa.

Las edades se cuentan en años cumplidos: "menor de catorce" es no haber cumplido catorce y "mayor
de catorce" es haberlos cumplido (I-04, I-511). Los tercios se redondean hacia abajo al día (I-502).
El acoso sexual (Art. 166) tiene un rango de uno a cinco años, que no está en la tabla del Art. 70
(I-506).
-/

namespace LeyesEcuador.COIP

/-! ## Violencia contra la mujer o miembros del núcleo familiar -/

/-- Art. 156: la violencia física "será sancionada con las mismas penas previstas para el delito de
lesiones aumentadas en un tercio." Es el mismo aumento que el de las lesiones por abandono
(Art. 153). -/
def violenciaFisica (lesiones : Rango) : Rango := lesionesPorAbandono lesiones

/-- Lesiones de treinta y uno a noventa días como violencia física: de un año y cuatro meses a
cuatro años. -/
example : violenciaFisica (rangoAnios 1 3) = ⟨486, 1460⟩ := by decide

/-- Art. 157: la violencia psicológica "será sancionada con pena privativa de libertad de seis meses
a un año."

Art. 157: con víctimas de grupos de atención prioritaria o si se produce enfermedad o trastorno
mental, "la sanción será pena privativa de libertad de uno a tres años." -/
def violenciaPsicologica (agravada : Bool) : Rango :=
  if agravada then rangoAnios 1 3 else ⟨meses 6, anios 1⟩

/-- Art. 158: la violencia sexual "será sancionada con el máximo de las penas previstas en los
delitos contra la integridad sexual y reproductiva, cuando se trate de niños, niñas y adolescentes,
personas adultas mayores y personas con discapacidad." -/
def violenciaSexual (delitoSexual : Rango) (victimaProtegida : Bool) : Rango :=
  if victimaProtegida then ⟨delitoSexual.max, delitoSexual.max⟩ else delitoSexual

/-- Art. 159: "Será sancionada conpena privativa de libertad de quince a treinta días, persona que
hiera, lesione golpee a la mujer o miembros del núcleo familiar, causando daño o enfermedad que
limite o condicione sus actividades cotidianas, por un lapso no mayor a tres días."

Art. 159: quien agreda sin causar lesión "será sancionada con pena privativa de libertad de cinco a
diez días o trabajo comunitario de sesenta a ciento veinte horas".

Art. 159: la sustracción o destrucción de bienes "será sancionada con trabajo comunitario de
cuarenta a ochenta horas".

Art. 159: los improperios "será sancionada con cincuenta a cien horas de trabajo comunitario". -/
inductive ContravencionViolencia where
  | lesionHastaTresDias
  | agresionSinLesion
  | sustraccionDeBienes
  | improperios
  deriving Repr, DecidableEq

/-- Días de privación de libertad de cada contravención; `none` si no la tiene. -/
def ContravencionViolencia.dias : ContravencionViolencia → Option Rango
  | .lesionHastaTresDias => some ⟨15, 30⟩
  | .agresionSinLesion => some ⟨5, 10⟩
  | _ => none

/-- Horas de trabajo comunitario de cada contravención; `none` si no lo tiene. -/
def ContravencionViolencia.horas : ContravencionViolencia → Option Rango
  | .agresionSinLesion => some ⟨60, 120⟩
  | .sustraccionDeBienes => some ⟨40, 80⟩
  | .improperios => some ⟨50, 100⟩
  | _ => none

/-- Las horas de trabajo comunitario del Art. 159 respetan el tope de ciento veinte horas de las
contravenciones (Art. 63). -/
theorem contravenciones_violencia_hasta_120_horas (c : ContravencionViolencia) :
    ((c.horas.map Rango.max).getD 0) ≤ horasMaximasServicioComunitario .contravencion 0 := by
  cases c <;> decide

/-- Las lesiones de hasta tres días son contravención; desde cuatro días, delito (Art. 152). -/
theorem tres_dias_contravencion_cuatro_delito :
    lesionesPorDias 3 = none ∧ (lesionesPorDias 4).isSome = true := by decide

/-! ## Sección Tercera: delitos contra la libertad personal -/

/-- Art. 160: el servidor público que prive ilegalmente de libertad "será sancionado con pena
privativa de libertad de uno a tres años."

Art. 160: si la dispone en lugares no destinados para ello, "será sancionado con pena privativa de
libertad de tres a cinco años." -/
def privacionIlegalLibertad (lugarNoAutorizado : Bool) : Rango :=
  if lugarNoAutorizado then rangoAnios 3 5 else rangoAnios 1 3

/-- Art. 161: el secuestro "será sancionada con pena privativa de libertad de cinco a siete
años." -/
def secuestro : Rango := rangoAnios 5 7

/-- Art. 162: el secuestro extorsivo "será sancionada con pena privativa de libertad de trece a
dieciséis años."

Art. 162: "Se aplicará la pena al máximo previsto en el párrafo anterior, aumentada en un tercio en
los siguientes casos".

Art. 162, numeral 1: "Si la privación de libertad de la víctima se prolonga por más de ocho días."

Art. 162: si sobreviene la muerte, "se sancionará ccon pena privativa de libertad de veintiséis a
treinta años." -/
def secuestroExtorsivo (agravado muerte : Bool) : Rango :=
  if muerte then rangoAnios 26 30
  else if agravado then
    let p := penaReincidencia (rangoAnios 13 16)
    ⟨p, p⟩
  else rangoAnios 13 16

/-- Más de ocho días de privación de libertad agravan el secuestro extorsivo. -/
def secuestroProlongado (diasPrivado : Nat) : Bool := decide (8 < diasPrivado)

/-- El secuestro extorsivo agravado: dieciséis años más un tercio, 7786 días (unos veintiún
años). -/
example : secuestroExtorsivo true false = ⟨7786, 7786⟩ := by decide

/-- Art. 163: la simulación de secuestro "será sancionada con pena privativa de libertad de seis
meses a dos años." -/
def simulacionSecuestro : Rango := ⟨meses 6, anios 2⟩

/-- Art. 163.1: la desaparición involuntaria "será sancionada con pena privativa de libertad de
siete a diez años."

Art. 163.1: "Será sancionada con pena privativa de libertad de diez a trece años, cuando concurra
alguna de las siguientes circunstancias".

Art. 163.1: "Si se produce la muerte de la víctima, será sancionada con pena privativa de libertad
de veintidós a veintiséis años." -/
def desaparicionInvoluntaria (agravada muerte : Bool) : Rango :=
  if muerte then rangoAnios 22 26 else if agravada then rangoAnios 10 13 else rangoAnios 7 10

/-- Con la muerte, la desaparición involuntaria se castiga como la desaparición forzada
(Art. 84). -/
theorem desaparicion_involuntaria_con_muerte (a : Bool) :
    desaparicionInvoluntaria a true = desaparicionForzada := by cases a <;> rfl

/-- Dos leyes de noviembre de 2026 agregaron cada una un Art. 163.2 distinto, y los dos rigen.

Art. 163.2 (R.O.-6S. 405): obligar a otra persona a casarse o a una unión de hecho "será sancionada con
pena privativa de libertad de tres a cinco años."

Art. 163.2 (R.O.-6S. 405): "La pena privativa de libertad será de cinco a siete años cuando concurra
cualquiera de las siguientes circunstancias agravantes", entre ellas que la víctima sea menor de
dieciocho años. -/
def matrimonioForzoso (agravado : Bool) : Rango :=
  if agravado then rangoAnios 5 7 else rangoAnios 3 5

/-- Art. 163.2 (R.O.-8S. 407): el desplazamiento interno forzado por violencia criminal "será sancionada
con pena privativa de libertad de siete a diez años." La misma pena lleva impedir el retorno. -/
def desplazamientoForzado : Rango := rangoAnios 7 10

/-- Art. 163.3: el confinamiento forzado por violencia criminal "será sancionada con pena privativa de
libertad de cinco a siete años". -/
def confinamientoForzado : Rango := rangoAnios 5 7

/-- Expulsar a una comunidad pesa más que encerrarla en su territorio. -/
theorem desplazar_mas_que_confinar : confinamientoForzado.max = desplazamientoForzado.min := rfl

/-! ## Sección Cuarta: delitos contra la integridad sexual y reproductiva -/

/-- Art. 164: la inseminación no consentida "será sancionada con pena privativa de libertad de
cinco a siete años."

Art. 164: "Cuando la víctima sea menor de dieciocho años de edad o no tenga capacidad para
comprender el significado del hecho o por cualquier causa no pueda resistirlo, quien la ocasione
será sancionada con pena privativa de libertad de siete a diez años." -/
def inseminacionNoConsentida (victimaVulnerable : Bool) : Rango :=
  if victimaVulnerable then rangoAnios 7 10 else rangoAnios 5 7

/-- Art. 165: la privación forzada de la capacidad de reproducción "será sancionada con pena
privativa de libertad de siete a diez años."

Art. 165: con víctima menor de dieciocho años o que no puede resistir, "la pena privativa de
libertad será de diez a trece años." -/
def privacionReproduccion (victimaVulnerable : Bool) : Rango :=
  if victimaVulnerable then rangoAnios 10 13 else rangoAnios 7 10

/-- Art. 166: el acoso sexual "será sancionada con pena privativa de libertad de uno a cinco años."

Art. 166: el ciberacoso sexual "será sancionado con una pena privativa de libertad de uno a cinco
años."

Art. 166: con víctima menor de dieciocho años o con discapacidad, "será sancionada con pena
privativa de libertad de tres a cinco años."

Art. 166: si lo comete un miembro del núcleo familiar, "se aplicará el máximo de pena establecida
en este artículo, según el caso que corresponda."

Art. 166: "Las sanciones aumentarán en un tercio en los siguientes casos". -/
def acosoSexual (victimaVulnerable maximo aumento : Bool) : Rango :=
  let r := if victimaVulnerable then rangoAnios 3 5 else rangoAnios 1 5
  let r := if maximo then ⟨r.max, r.max⟩ else r
  if aumento then ⟨r.min + r.min / 3, r.max + r.max / 3⟩ else r

/-- El rango del acoso sexual simple no tiene numeral en el Art. 70 (I-506). -/
theorem acoso_sexual_sin_multa_de_tabla : escalaDe (acosoSexual false false false) = none := by
  decide

/-- El acoso a una víctima vulnerable con aumento: de cuatro a seis años y casi ocho meses. -/
example : acosoSexual true false true = ⟨1460, 2433⟩ := by decide

/-- Art. 167: "La persona mayor de dieciocho años que recurriendo al engaño tenga relaciones
sexuales con otra, mayor de catorce y menor de dieciocho años, será sancionada con pena privativa
de libertad de uno a tres años." -/
def estupro : Rango := rangoAnios 1 3

/-- Las edades del Art. 167, en años cumplidos (I-04, I-511). -/
def edadesEstupro (edadAgresor edadVictima : Nat) : Bool :=
  decide (18 ≤ edadAgresor) && decide (14 ≤ edadVictima) && decide (edadVictima < 18)

/-- Art. 171, numeral 3: es violación "Cuando la víctima sea menor de catorce años." Las edades del
estupro empiezan justo donde termina la violación por edad: no hay edad que caiga en los dos tipos
ni hueco entre ellos. -/
def violacionPorEdad (edadVictima : Nat) : Bool := decide (edadVictima < 14)

theorem estupro_y_violacion_no_se_cruzan (a v : Nat) :
    !(edadesEstupro a v && violacionPorEdad v) = true := by
  simp only [edadesEstupro, violacionPorEdad]
  by_cases h : v < 14 <;> simp [h] <;> omega

/-- Art. 168: la distribución de material pornográfico a menores "será sancionada con pena
privativa de libertad de uno a tres años." -/
def distribucionPornografiaMenores : Rango := rangoAnios 1 3

/-- Art. 169, numeral 1: el acceso de menores a contenido nocivo "será sancionada con pena
privativa de libertad de uno a tres años."

Art. 169, numeral 2: la entrada de menores a prostíbulos "será sancionada con pena privativa de
libertad de tres a cinco años." -/
def corrupcionMenores (prostibulos : Bool) : Rango :=
  if prostibulos then rangoAnios 3 5 else rangoAnios 1 3

/-- Art. 170: el abuso sexual "será sancionada con pena privativa de libertad de tres a cinco
años."

Art. 170: "Cuando la víctima sea menor de catorce años de edad o con discapacidad"; "será
sancionada con pena privativa de libertad de siete a diez años."

Art. 170: "Si la víctima es menor de seis años, se sancionará con pena privativa de libertad de
diez a trece años."

Art. 170: "Se sancionará con el máximo de las penas establecidas en los incisos precedentes, cuando
dicho abuso sexual fuese grabado o transmitido en vivo". -/
def abusoSexual (edadVictima : Nat) (otraVulnerabilidad grabado : Bool) : Rango :=
  let r :=
    if edadVictima < 6 then rangoAnios 10 13
    else if edadVictima < 14 || otraVulnerabilidad then rangoAnios 7 10
    else rangoAnios 3 5
  if grabado then ⟨r.max, r.max⟩ else r

example : abusoSexual 5 false false = rangoAnios 10 13 ∧ abusoSexual 13 false false = rangoAnios 7 10 ∧
    abusoSexual 20 false true = ⟨anios 5, anios 5⟩ := by decide

/-- Art. 171: quien comete violación "será sancionado con pena privativa de libertad de diecinueve a
veintidós años en cualquiera de los siguientes casos".

Art. 171: "Se sancionará con el máximo de la pena prevista en el primer inciso, cuando".

Art. 171: "En todos los casos, si se produce la muerte de la víctima se sancionará con pena
privativa de libertad de veintidós a veintiséis años." -/
def violacion (agravada muerte : Bool) : Rango :=
  if muerte then rangoAnios 22 26
  else if agravada then ⟨anios 22, anios 22⟩
  else rangoAnios 19 22

/-- Art. 171, numeral 3 del inciso segundo: "La víctima es menor de diez años." -/
def violacionAgravadaPorEdad (edadVictima : Nat) : Bool := decide (edadVictima < 10)

/-- Art. 171.1: la violación incestuosa "será sancionada con el máximo de la pena privativa de
libertad prevista en el artículo anterior."

Art. 171.1: "Si se produce la muerte de la víctima se sancionará con pena privativa de libertad de
veintidós a veintiséis años." -/
def violacionIncestuosa (muerte : Bool) : Rango := violacion true muerte

/-- La violación con muerte se castiga como el femicidio (Art. 141). -/
theorem violacion_con_muerte_como_femicidio (a : Bool) : violacion a true = femicidio := by
  cases a <;> rfl

/-- La violación agravada llega al mínimo de la violación con muerte. -/
theorem violacion_escalonada :
    (violacion false false).max = (violacion true false).min ∧
      (violacion true false).max = (violacion false true).min := by decide

def libertadSexual : List Rango :=
  [violenciaPsicologica false, violenciaPsicologica true, privacionIlegalLibertad false,
    privacionIlegalLibertad true, secuestro, secuestroExtorsivo false false,
    secuestroExtorsivo false true, simulacionSecuestro, desaparicionInvoluntaria false false,
    desaparicionInvoluntaria true false, matrimonioForzoso false,
    matrimonioForzoso true, desplazamientoForzado, confinamientoForzado, inseminacionNoConsentida false,
    inseminacionNoConsentida true, privacionReproduccion false, privacionReproduccion true,
    acosoSexual true false false, estupro, distribucionPornografiaMenores, corrupcionMenores false,
    corrupcionMenores true, abusoSexual 20 false false, abusoSexual 10 false false,
    abusoSexual 5 false false, violacion false false]

/-- Todos los rangos de los Arts. 156 a 171.1 están bien formados y caben en el Art. 59. -/
theorem libertad_sexual_validos :
    rangosValidos (acosoSexual false false false :: secuestroExtorsivo true false ::
      libertadSexual) = true := by decide

/-- Todos los de la lista tienen numeral en el Art. 70. -/
theorem libertad_sexual_con_multa : rangosConMulta libertadSexual = true := by decide

end LeyesEcuador.COIP
