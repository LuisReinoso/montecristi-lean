import LeyesEcuador.COIP.COIPAduanaEconomia

/-!
# Sistema financiero, fe pública, participación y estructura del Estado (COIP, Arts. 321 a 345)

Autor: Daniel Sánchez

Las penas de la contravención de alza de precios, de los delitos contra el sistema financiero con
la escala de multas de la persona jurídica (Art. 325), de los delitos contra la fe pública, contra
los derechos de participación y contra la seguridad pública (rebelión, sedición, insubordinación,
sabotaje).

El Art. 325 asigna la multa de la persona jurídica según la pena "prevista" del delito; el modelo la
compara con el máximo del rango (I-521).
-/

namespace LeyesEcuador.COIP

open Acuerdos

/-- Art. 321: quien incremente los precios oficiales sin autorización "será sancionada con pena
privativa de libertad de quince a treinta días." -/
def alzaPrecioOficial : Rango := ⟨15, 30⟩

/-- Art. 322: el pánico financiero "será sancionada con pena privativa de libertad de cinco a siete
años." -/
def panicoFinanciero : Rango := rangoAnios 5 7

/-- Art. 323: la captación ilegal de dinero "será sancionada con pena privativa de libertad de cinco
a siete años."

Art. 323: las operaciones cambiarias sin autorización "será sancionada con pena privativa de
libertad de tres a cinco años." -/
def captacionIlegal (cambiaria : Bool) : Rango :=
  if cambiaria then rangoAnios 3 5 else rangoAnios 5 7

/-- Art. 324: la falsedad de información financiera "será sancionada con pena privativa de libertad
de tres a cinco años." -/
def falsedadInformacionFinanciera : Rango := rangoAnios 3 5

/-- Art. 325, numeral 1: "Multa de cien a doscientos salarios básicos unificados del trabajador en
general, si el delito tiene prevista una pena de privación de libertad de menos de cinco años."

Art. 325, numeral 2: "Multa de doscientos a quinientos salarios básicos unificados del trabajador
en general, si el delito tiene prevista una pena de privación de libertad igual o menor a diez
años."

Art. 325, numeral 3: "Clausura definitiva de sus locales o establecimientos y multa de quinientos a
mil salarios básicos unificados del trabajador en general, si el delito cometido tiene prevista una
pena de privación de libertad igual o menor a trece años."

Art. 325, numeral 4: "Extinción y multa de mil a cinco mil salarios básicos unificados del
trabajador en general, si el delito cometido tiene prevista una pena privativa de libertad mayor de
trece años." La pena prevista se mide por el máximo del rango (I-521). -/
def multaFinancieraPersonaJuridica (r : Rango) : Rango :=
  if r.max < anios 5 then multaSBU 100 200
  else if r.max ≤ anios 10 then multaSBU 200 500
  else if r.max ≤ anios 13 then multaSBU 500 1000
  else multaSBU 1000 5000

/-- Los delitos del parágrafo caen en los dos primeros numerales. -/
example : multaFinancieraPersonaJuridica (rangoAnios 1 3) = multaSBU 100 200 ∧
    multaFinancieraPersonaJuridica panicoFinanciero = multaSBU 200 500 ∧
    multaFinancieraPersonaJuridica falsedadInformacionFinanciera = multaSBU 200 500 := by decide

/-- Los cortes del Art. 325: cinco años exactos ya pasan al numeral 2, diez años exactos se quedan en
él, trece años exactos en el numeral 3 y un día más pasa al numeral 4. -/
theorem cortes_multa_financiera :
    multaFinancieraPersonaJuridica ⟨0, anios 5 - 1⟩ = multaSBU 100 200 ∧
    multaFinancieraPersonaJuridica ⟨0, anios 5⟩ = multaSBU 200 500 ∧
    multaFinancieraPersonaJuridica ⟨0, anios 10⟩ = multaSBU 200 500 ∧
    multaFinancieraPersonaJuridica ⟨0, anios 13⟩ = multaSBU 500 1000 ∧
    multaFinancieraPersonaJuridica ⟨0, anios 13 + 1⟩ = multaSBU 1000 5000 := by decide

/-- Art. 326: la entidad financiera que descuente valores sin autorización "serán sancionadas con
multa de diez a veinte salarios básicos unificados del trabajador en general."

Art. 326: quien autorice los descuentos "será sancionada con pena privativa de libertad de uno a
tres años." -/
def multaDescuentoIndebido : Rango := multaSBU 10 20

def descuentoIndebido : Rango := rangoAnios 1 3

/-! ## Arts. 327 a 330: fe pública -/

/-- Art. 327: quien falsifique la firma de otra en un instrumento privado "será sancionada con pena
privativa de libertad de uno a tres años."

Art. 327: en un instrumento público, "será sancionada con pena privativa de libertad de tres a cinco
años." -/
def falsificacionFirma (instrumentoPublico : Bool) : Rango :=
  if instrumentoPublico then rangoAnios 3 5 else rangoAnios 1 3

/-- Art. 328: quien falsifique documentos públicos "será sancionada con pena privativa de libertad
de cinco a siete años."

Art. 328: "Cuando se trate de documentos privados la pena será de tres a cinco años."

Art. 328: "El uso de estos documentos falsos, será sancionado con las mismas penas previstas en
cada caso." -/
def falsificacionDocumento (publico : Bool) : Rango :=
  if publico then rangoAnios 5 7 else rangoAnios 3 5

/-- Falsificar el documento entero pesa un escalón más que falsificar solo la firma. -/
theorem documento_mas_que_firma (p : Bool) :
    (falsificacionFirma p).max = (falsificacionDocumento p).min := by cases p <;> decide

/-- Art. 328.1: el profesional de la salud que consigne datos falsos "será sancionado con multa de
cinco a diez salarios básicos unificados del trabajador en general." Es el único delito del grupo
sin pena privativa de libertad. -/
def multaFalsedadMedica : Rango := multaSBU 5 10

/-- Art. 329: la falsificación de recetas "será sancionada con pena privativa de libertad de seis
meses a dos años." -/
def falsificacionRecetas : Rango := ⟨meses 6, anios 2⟩

/-- Art. 330: el ejercicio de la profesión sin título "será sancionada con pena privativa de
libertad de seis meses a dos años."

Art. 330: los profesionales que lo favorezcan "serán sancionadas o sancionados con pena privativa de
libertad de tres meses a un año e inhabilitación del ejercicio de la profesión por seis meses." -/
def ejercicioIlegalProfesion (favorece : Bool) : Rango :=
  if favorece then ⟨meses 3, anios 1⟩ else ⟨meses 6, anios 2⟩

/-- Tres meses a un año no es un rango de la tabla del Art. 70 (I-506). -/
theorem favorecer_sin_multa_de_tabla : escalaDe (ejercicioIlegalProfesion true) = none := by decide

/-! ## Arts. 331 a 335: derechos de participación -/

/-- Art. 331: la obstaculización de un proceso electoral "será sancionada con pena privativa de
libertad de tres a cinco años."

Art. 331: el servidor público "quedará, además, inhabilitada para ejercer cargo público por el doble
del tiempo que dure la pena privativa de libertad." -/
def obstaculizacionElectoral : Rango := rangoAnios 3 5

def inhabilitacionElectoral (penaImpuesta : Nat) : Nat := 2 * penaImpuesta

/-- Art. 332: la sustracción de papeletas "será sancionada con pena privativa libertad de seis meses
a dos años." -/
def sustraccionPapeletas : Rango := ⟨meses 6, anios 2⟩

/-- Art. 333: el falso sufragio "será sancionada con pena privativa de libertad de uno a tres
años." -/
def falsoSufragio : Rango := rangoAnios 1 3

/-- Art. 334: el fraude electoral "será sancionada con pena privativa de libertad de cinco a siete
años." El servidor público queda inhabilitado "por el doble de tiempo de la condena." -/
def fraudeElectoral : Rango := rangoAnios 5 7

/-- Art. 335: "En todos los delitos de esta Sección, se impondrá además, la pena de pérdida de los
derechos de participación por seis meses." -/
def perdidaDerechosParticipacion : Nat := meses 6

/-- Un servidor condenado a siete años por fraude electoral queda inhabilitado catorce. -/
example : inhabilitacionElectoral fraudeElectoral.max = anios 14 := by decide

/-! ## Arts. 336 a 345: seguridad pública -/

/-- Art. 336: la rebelión "será sancionada con pena privativa de libertad de cinco a siete años."

Art. 336: quien se levante en armas o impida las elecciones "será sancionado con pena privativa de
libertad de siete a diez años." -/
def rebelion (agravada : Bool) : Rango := if agravada then rangoAnios 7 10 else rangoAnios 5 7

/-- Art. 337: la destrucción de bienes de seguridad pública "será sancionado con pena privativa de
libertad de uno a tres años." -/
def destruccionBienesSeguridad : Rango := rangoAnios 1 3

/-- Art. 338: la usurpación de mando "será sancionada con pena privativa de libertad de cinco a siete
años y la inhabilitación para el ejercicio de cargo público por seis meses." -/
def usurpacionMando : Rango := rangoAnios 5 7

/-- Art. 339: los actos hostiles contra el Estado "será sancionada con pena privativa de libertad de
diez a trece años". -/
def actosHostiles : Rango := rangoAnios 10 13

/-- Art. 340: el quebrantamiento de tregua "será sancionada con pena privativa de libertad de tres a
cinco años." -/
def quebrantamientoTregua : Rango := rangoAnios 3 5

/-- Art. 341: "La tentativa de asesinato contra la o el Presidente de la República o la persona que
se halle ejerciendo esa Función, se sancionará con pena privativa de libertad de diez a trece años."
-/
def tentativaContraPresidente : Rango := rangoAnios 10 13

/-- El Art. 341 desplaza la regla general de la tentativa (Art. 39): sobre la pena máxima del
asesinato, la tentativa común iría de diez a veinte años; contra el Presidente, el techo es trece. -/
theorem tentativa_presidente_y_general :
    (penaTentativa asesinato.max).min = tentativaContraPresidente.min ∧
    tentativaContraPresidente.max < (penaTentativa asesinato.max).max := by decide

/-- Art. 342: la sedición "serán sancionados con pena de privación de libertad de uno a tres años".

Art. 342: quien incite a la sedición "será sancionado con pena privativa de libertad de uno a tres
años."

Art. 342: quien haga apología o no la evite "será sancionado con pena privativa de libertad de seis
meses a un año."

Art. 342: en situación de peligro, conflicto armado o estado de excepción, "será sancionado con pena
privativa de libertad de cinco a siete años." -/
def sedicion : Fin 3 → Rango
  | 0 => rangoAnios 1 3
  | 1 => ⟨meses 6, anios 1⟩
  | 2 => rangoAnios 5 7

/-- Art. 343: la insubordinación "será sancionado con pena privativa de libertad de uno a tres años
cuando".

Art. 343: "Si el delito se comete con el uso de armas, será sancionado con pena privativa de
libertad de tres a cinco años." -/
def insubordinacion (armas : Bool) : Rango := if armas then rangoAnios 3 5 else rangoAnios 1 3

/-- Art. 344: la abstención en conmoción interna "será sancionado con pena privativa de libertad de
uno a tres años." -/
def abstencionOperaciones : Rango := rangoAnios 1 3

/-- Art. 345: el sabotaje "será sancionada con pena privativa de libertad de cinco a siete años."

Art. 345: "La pena será privativa de libertad de siete a diez años si se destruye infraestructura de
los sectores estratégicos." -/
def sabotaje (sectoresEstrategicos : Bool) : Rango :=
  if sectoresEstrategicos then rangoAnios 7 10 else rangoAnios 5 7

def financieroEstado : List Rango :=
  [panicoFinanciero, captacionIlegal false, captacionIlegal true, falsedadInformacionFinanciera,
    descuentoIndebido, falsificacionFirma false, falsificacionFirma true,
    falsificacionDocumento true, falsificacionDocumento false, falsificacionRecetas,
    ejercicioIlegalProfesion false, obstaculizacionElectoral, sustraccionPapeletas, falsoSufragio,
    fraudeElectoral, rebelion false, rebelion true, destruccionBienesSeguridad, usurpacionMando,
    actosHostiles, quebrantamientoTregua, tentativaContraPresidente, sedicion 0, sedicion 1,
    sedicion 2, insubordinacion false, insubordinacion true, abstencionOperaciones,
    sabotaje false, sabotaje true]

/-- Todos los rangos de los Arts. 321 a 345 están bien formados y caben en el Art. 59. -/
theorem financiero_estado_validos :
    rangosValidos (alzaPrecioOficial :: ejercicioIlegalProfesion true :: financieroEstado) =
      true := by decide

/-- Todos los de la lista tienen numeral en el Art. 70. -/
theorem financiero_estado_con_multa : rangosConMulta financieroEstado = true := by decide

end LeyesEcuador.COIP
