import LeyesEcuador.COIP.COIPPropiedad
import LeyesEcuador.COIP.Procedimientos

/-!
# Receptación, daños, quiebra, propiedad intelectual, contravenciones de hurto, identidad, migración y salud (COIP, Arts. 202 a 217.1)

Autor: Daniel Sánchez

El cierre de la Sección Novena (delitos contra la propiedad) con sus dos contravenciones, los
delitos contra la identidad y la migración, y los primeros delitos contra la salud. Las
contravenciones de hurto y abigeato se separan del delito por el valor de lo sustraído, en
salarios básicos unificados; aquí se prueba en qué valor cambia la pena.
-/

namespace LeyesEcuador.COIP

open Acuerdos

/-! ## Arts. 202 a 208C -/

/-- Art. 202: quien negocie bienes "conociendo que son producto de hurto, robo o abigeato" es
"sancionada con pena privativa de libertad de seis meses a dos años." -/
def receptacion : Rango := ⟨meses 6, anios 2⟩

/-- La receptación pesa como el hurto simple (Art. 196). -/
theorem receptacion_como_hurto : receptacion = hurto false := rfl

/-- Art. 203: el servidor policial o militar que comercialice bienes institucionales robados "será
sancionado con pena privativa de libertad de tres a cinco años." -/
def comercializacionBienesPoliciales : Rango := rangoAnios 3 5

/-- Art. 204: el daño a bien ajeno "será sancionada con pena privativa de libertad de dos a seis
meses."

Art. 204: "Será sancionada con pena privativa de libertad de uno a tres años, en cualquiera de los
siguientes casos".

Art. 204: "Será sancionada con pena privativa de libertad de tres a cinco años, en cualquiera de
los siguientes casos".

Art. 204: "Si se utiliza explosivos para el daño o la destrucción de bienes inmuebles, será
sancionada con pena privativa de libertad de cinco a siete años." -/
def danioBienAjeno : Fin 4 → Rango
  | 0 => rangoMeses 2 6
  | 1 => rangoAnios 1 3
  | 2 => rangoAnios 3 5
  | 3 => rangoAnios 5 7

/-- Art. 205: la insolvencia fraudulenta "será sancionada con pena privativa de libertad de tres a
cinco años."

Art. 205: a la persona jurídica, "clausura definitiva de sus locales o establecimientos y multa de
cincuenta a cien salarios básicos unificados del trabajador en general." -/
def insolvenciaFraudulenta : Rango := rangoAnios 3 5

def multaInsolvenciaPersonaJuridica : Rango := multaSBU 50 100

/-- Art. 206: el alzamiento o quiebra fraudulenta del comerciante "será sancionada con pena
privativa de libertad de uno a tres años." -/
def quiebraComerciante : Rango := rangoAnios 1 3

/-- Art. 207: el director o gerente que coopere en la quiebra fraudulenta de una sociedad "será
sancionada con pena privativa de libertad de tres a cinco años." -/
def quiebraPersonaJuridica : Rango := rangoAnios 3 5

/-- Art. 208: "Será sancionado con pena privativa de libertad de seis meses a dos años" el
ocultamiento en beneficio del fallido. -/
def ocultamientoFallido : Rango := ⟨meses 6, anios 2⟩

/-- Art. 208A: los actos lesivos a la propiedad intelectual: "Será sancionada con pena privativa
de libertad de seis meses a un año, comiso y multa de ocho hasta trescientos salarios básicos
unificados del trabajador en general".

Art. 208B: los actos lesivos a los derechos de autor reciben la misma pena. -/
def actosLesivosPropiedadIntelectual : Rango × Rango := (⟨meses 6, anios 1⟩, multaSBU 8 300)

/-- Art. 208C, numeral 1: la mercadería importada o exportada se tiene a escala comercial "cuando
la mercadería esté valorada en más de cincuenta salarios básicos unificados del trabajador en
general." Valor y salario básico en centavos. -/
def escalaComercialImportacion (valor sbu : Nat) : Bool := decide (50 * sbu < valor)

/-- Art. 208B, literal c: reproducir una obra sin autorización es delito "siempre que el perjuicio
económico causado al titular sea mayor a cincuenta salarios básicos unificados del trabajador en
general". Es el mismo umbral de la escala comercial del Art. 208C. -/
def reproduccionDelictiva (sinAutorizacion : Bool) (perjuicio sbu : Nat) : Bool :=
  sinAutorizacion && escalaComercialImportacion perjuicio sbu

/-- Art. 208C, numeral 4: "El juez correrá traslado de la petición al titular de los objetos por
el término de cinco días". -/
def terminoTrasladoDestruccion : Nat := 5

/-- Art. 208C, numeral 7: "En esta clase de delitos cabe la conciliación en los términos
establecidos por este Código aún si el monto de la infracción supera los treinta salarios básicos
unificados del trabajador en general." Con una pena máxima de un año, el numeral 1 del Art. 663 ya
admite la conciliación, sea cual sea el monto. -/
theorem conciliacion_propiedad_intelectual (monto sbu : Nat) :
    conciliacionProcede actosLesivosPropiedadIntelectual.1.max false true monto sbu false = true := by
  simp [conciliacionProcede, actosLesivosPropiedadIntelectual, meses, anios]

/-- Con el salario de 2026, US$ 24.100 (cincuenta salarios) todavía no son escala comercial. -/
example : (salarioBasico 2026).map (escalaComercialImportacion (usd 24100)) = some false ∧
    (salarioBasico 2026).map (escalaComercialImportacion (usd 24101)) = some true := by decide

/-! ## Arts. 209 y 210: contravenciones contra la propiedad -/

/-- Art. 209: "En caso de que lo hurtado no supere el cincuenta por ciento de un salario básico
unificado del trabajador en general, la persona será sancionada con pena privativa de libertad de
quince a treinta días." Si pasa de ese valor, es el delito de hurto (Art. 196). Valor y salario en
centavos. -/
def penaHurtoPorValor (valor sbu : Nat) : Rango :=
  if valor ≤ porcentaje 50 sbu then ⟨15, 30⟩ else hurto false

/-- Art. 210: "En caso de que lo sustraído no supere un salario básico unificado del trabajador en
general, la persona será sancionada con pena privativa de libertad de quince a treinta días." Si
pasa, es el abigeato simple (Art. 199). -/
def penaAbigeatoPorValor (valor sbu : Nat) : Rango :=
  if valor ≤ sbu then ⟨15, 30⟩ else abigeato 0

/-- Con el salario de 2026 (US$ 482), hurtar US$ 241 es contravención; US$ 241,01 ya es delito. -/
example : (salarioBasico 2026).map (penaHurtoPorValor (usd 241)) = some ⟨15, 30⟩ ∧
    (salarioBasico 2026).map (penaHurtoPorValor (usd 241 + 1)) = some (hurto false) := by decide

/-- El umbral del abigeato (un salario) es el doble del umbral del hurto (medio salario), salvo el centavo del redondeo (I-01). -/
theorem umbral_abigeato_doble (s : Nat) :
    2 * porcentaje 50 s ≤ s ∧ s ≤ 2 * porcentaje 50 s + 1 := by
  show 2 * (s * 50 / 100) ≤ s ∧ s ≤ 2 * (s * 50 / 100) + 1
  omega

/-- La contravención de hurto pesa menos que el mínimo del delito. -/
theorem contravencion_menor_que_delito : (⟨15, 30⟩ : Rango).max < (hurto false).min := by decide

/-! ## Arts. 211 a 213: identidad y migración -/

/-- Art. 211: la alteración de los datos de identidad "será sancionada con pena privativa de
libertad de uno a tres años."

Art. 211: la alteración de la identidad de una niña o niño "será sancionada con pena privativa de
libertad de tres a cinco años." -/
def alteracionIdentidad (deNinaONino : Bool) : Rango :=
  if deNinaONino then rangoAnios 3 5 else rangoAnios 1 3

/-- Art. 212: la suplantación de identidad "será sancionada con pena privativa de libertad de uno
a tres años." -/
def suplantacionIdentidad : Rango := rangoAnios 1 3

/-- Art. 213: el tráfico ilícito de migrantes "será sancionada con pena privativa de libertad de
siete a diez años."

Art. 213: "Si el tráfico de migrantes recae sobre niñas, niños o adolescentes o personas en
situación de vulnerabilidad, se sancionará con pena privativa de libertad de diez a trece años."

Art. 213: "Cuando como producto de la infracción se provoque la muerte de la víctima, se sancionará
con pena privativa de libertad de veintidós a veintiséis años." -/
def traficoMigrantes (vulnerable muerte : Bool) : Rango :=
  if muerte then rangoAnios 22 26 else if vulnerable then rangoAnios 10 13 else rangoAnios 7 10

/-! ## Arts. 214 a 217.1: salud -/

/-- Art. 214: quien manipule genes humanos "será sancionada con pena privativa de libertad de tres a
cinco años."

Art. 214: la terapia génica en células germinales "será sancionada con pena privativa de libertad
de cinco a siete años."

Art. 214: "La persona que genere seres humanos por clonación, será sancionada con pena privativa de
libertad de siete a diez años." -/
def manipulacionGenetica : Fin 3 → Rango
  | 0 => rangoAnios 3 5
  | 1 => rangoAnios 5 7
  | 2 => rangoAnios 7 10

/-- Art. 215: el daño permanente a la salud "será sancionada con pena privativa de libertad de siete
a diez años." -/
def danioPermanenteSalud : Rango := rangoAnios 7 10

/-- Art. 216: la contaminación de alimentos o bebidas "será sancionada con pena privativa de
libertad de tres a cinco años."

Art. 216: "La comisión de esta infracción de manera culposa, será sancionada con pena privativa de
libertad de dos a seis meses." -/
def contaminacionAlimentos (culposa : Bool) : Rango :=
  if culposa then rangoMeses 2 6 else rangoAnios 3 5

/-- Art. 217, numeral 1: "Medicamentos o dispositivos médicos caducados, será sancionada con pena
privativa de libertad de seis meses a dos años."

Art. 217, numeral 2: "Productos de uso o consumo humano caducados, será sancionada con pena
privativa de libertad de seis meses a un año."

Art. 217: el profesional de la salud "será sancionada con pena privativa de libertad de tres a
cinco años e inhabilitación para el ejercicio de la profesión, empleo u oficio por seis meses una
vez cumplida la pena privativa de la libertad."

Art. 217: si se produce la muerte, "será sancionada con pena privativa de libertad de diez a trece
años."

Art. 217: la persona jurídica, "multa de treinta a cincuenta salarios básicos unificados del
trabajador en general y la extinción de la misma." -/
inductive CasoCaducados where
  | medicamentos
  | productosDeConsumo
  | profesionalSalud
  | muerte
  deriving Repr, DecidableEq

def CasoCaducados.pena : CasoCaducados → Rango
  | .medicamentos => ⟨meses 6, anios 2⟩
  | .productosDeConsumo => ⟨meses 6, anios 1⟩
  | .profesionalSalud => rangoAnios 3 5
  | .muerte => rangoAnios 10 13

/-- Días de inhabilitación profesional después de la pena (Art. 217). -/
def inhabilitacionCaducados : Nat := meses 6

def multaCaducadosPersonaJuridica : Rango := multaSBU 30 50

/-- Art. 217.1: los medicamentos falsificados o adulterados, "será sancionada con pena privativa
de libertad de cinco a siete años."

Art. 217.1: el profesional de la salud "será sancionada con pena privativa de libertad de siete a
diez años e inhabilitación para el ejercicio de la profesión u oficio por un año".

Art. 217.1: "Si como consecuencia del consumo de estos productos se produce la muerte, será
sancionada con pena privativa de libertad de diez a trece años."

Art. 217.1: la persona jurídica, "multa de cincuenta a cien salarios básicos unificados del
trabajador en general y la extinción de la misma." -/
def falsificados (profesionalSalud muerte : Bool) : Rango :=
  if muerte then rangoAnios 10 13 else if profesionalSalud then rangoAnios 7 10 else rangoAnios 5 7

def inhabilitacionFalsificados : Nat := anios 1

def multaFalsificadosPersonaJuridica : Rango := multaSBU 50 100

/-- Falsificar pesa más que vender caducados, en la pena, en la inhabilitación y en la multa de la
persona jurídica; con muerte, la pena es la misma. -/
theorem falsificados_mas_graves :
    CasoCaducados.profesionalSalud.pena.max < (falsificados true false).max ∧
    inhabilitacionCaducados < inhabilitacionFalsificados ∧
    multaCaducadosPersonaJuridica.max ≤ multaFalsificadosPersonaJuridica.min ∧
    CasoCaducados.muerte.pena = falsificados false true := by decide

def propiedadSalud : List Rango :=
  [receptacion, comercializacionBienesPoliciales, danioBienAjeno 0, danioBienAjeno 1,
    danioBienAjeno 2, danioBienAjeno 3, insolvenciaFraudulenta, quiebraComerciante,
    quiebraPersonaJuridica, ocultamientoFallido, actosLesivosPropiedadIntelectual.1,
    alteracionIdentidad false, alteracionIdentidad true, suplantacionIdentidad,
    traficoMigrantes false false, traficoMigrantes true false, traficoMigrantes false true,
    manipulacionGenetica 0, manipulacionGenetica 1, manipulacionGenetica 2, danioPermanenteSalud,
    contaminacionAlimentos false, contaminacionAlimentos true, CasoCaducados.medicamentos.pena,
    CasoCaducados.productosDeConsumo.pena, CasoCaducados.profesionalSalud.pena,
    CasoCaducados.muerte.pena, falsificados false false, falsificados true false,
    falsificados false true]

/-- Todos los rangos de los Arts. 202 a 217.1 están bien formados y caben en el Art. 59. -/
theorem propiedad_salud_validos : rangosValidos (⟨15, 30⟩ :: propiedadSalud) = true := by decide

/-- Todos, salvo las contravenciones de quince a treinta días (I-506), tienen numeral en el
Art. 70. -/
theorem propiedad_salud_con_multa : rangosConMulta propiedadSalud = true := by decide

end LeyesEcuador.COIP
