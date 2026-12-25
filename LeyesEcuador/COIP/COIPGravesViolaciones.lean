import LeyesEcuador.COIP.COIPRangos

/-!
# Graves violaciones a los derechos humanos, trata y explotación (COIP, Arts. 79 a 109)

Autor: Daniel Sánchez

Las penas de la Sección Primera (genocidio, lesa humanidad y otros delitos del derecho
internacional), de la trata de personas (Sección Segunda) y de las formas de explotación (Sección
Tercera). Cada rango se guarda en días (I-501). Se prueba que todos caben en los cuarenta años del
Art. 59 y que todos tienen numeral en la tabla de multas del Art. 70.
-/

namespace LeyesEcuador.COIP

open Acuerdos

/-! ## Sección Primera: graves violaciones a los derechos humanos -/

/-- Art. 79: quien cometa genocidio "será sancionada con pena privativa de libertad de veintiséis a
treinta años". -/
def genocidio : Rango := rangoAnios 26 30

/-- Art. 80: quien destruya la identidad cultural de pueblos en aislamiento voluntario "será
sancionada con pena privativa de libertad de dieciséis a diecinueve años." -/
def etnocidio : Rango := rangoAnios 16 19

/-- Art. 81: "encaminados a la destrucción de una población civil o una parte de ella, será
sancionada con pena privativa de libertad de veintiséis a treinta años." -/
def exterminio : Rango := rangoAnios 26 30

/-- Art. 82: "constituyendo esclavitud, será sancionada con pena privativa de libertad de veintidós
a veintiséis años." -/
def esclavitud : Rango := rangoAnios 22 26

/-- Art. 83: la deportación o traslado forzoso de población "será sancionada con pena privativa de
libertad de veintidós a veintiséis años." -/
def deportacion : Rango := rangoAnios 22 26

/-- Art. 84: la desaparición forzada "será sancionada con pena privativa de libertad de veintidós a
veintiséis años." -/
def desaparicionForzada : Rango := rangoAnios 22 26

/-- Art. 85: el agente del Estado que "prive de la vida a otra persona, será sancionada con pena
privativa de libertad de veintidós a veintiséis años." -/
def ejecucionExtrajudicial : Rango := rangoAnios 22 26

/-- Art. 86: la persecución "fundada en razones de la identidad del grupo o de la colectividad, será
sancionada con pena privativa de libertad de veintiséis a treinta años." -/
def persecucion : Rango := rangoAnios 26 30

/-- Art. 87: el apartheid "será sancionada con pena privativa de veintiséis a treinta años." -/
def apartheid : Rango := rangoAnios 26 30

/-- Art. 88: la agresión, "fuera de los casos previstos en la Carta de la Organización de las
Naciones Unidas, será sancionada con pena privativa de libertad de veintiséis a treinta años." -/
def agresion : Rango := rangoAnios 26 30

/-- Art. 89: los delitos de lesa humanidad "serán sancionados con pena privativa de libertad de
veintiséis a treinta años." -/
def lesaHumanidad : Rango := rangoAnios 26 30

/-- Art. 89: la ejecución extrajudicial y la desaparición forzada son "delitos de lesa humanidad
aquellos que se cometan como parte de un ataque generalizado o sistemático contra una población
civil". Cometidas así, su pena empieza donde termina la de los Arts. 84 y 85. -/
theorem lesa_humanidad_agrava_la_ejecucion :
    ejecucionExtrajudicial.max = lesaHumanidad.min ∧
      desaparicionForzada.max = lesaHumanidad.min := by
  decide

def gravesViolaciones : List Rango :=
  [genocidio, etnocidio, exterminio, esclavitud, deportacion, desaparicionForzada,
    ejecucionExtrajudicial, persecucion, apartheid, agresion, lesaHumanidad]

/-! ## Sección Segunda: trata de personas -/

/-- Art. 92, numeral 1: la trata de personas se sanciona "Con pena privativa de libertad de diecinueve a
veintidós años."

Art. 92, numeral 2: "Con pena privativa de libertad de veintidós a veintiséis años, si la infracción
recae en una persona perteneciente a un grupo de atención prioritaria o en situación de doble
vulnerabilidad".

Art. 92, numeral 3: "Con pena privativa de libertad de veintiséis a treinta años, si como consecuencia de
la trata de personas, la víctima sufre lesiones, enfermedades o daños psicológicos o físicos graves,
permanentes o irreversibles."

Art. 92, numeral 4: "Con pena privativa de libertad de treinta a treinta y cinco años, si como
consecuencia de la trata de personas se produce la muerte de la víctima."

Son las penas de la ley del R.O.-6S. 405, desde el 9 de noviembre de 2026. -/
def trata (prioritariaOVinculo danioGrave muerte : Bool) : Rango :=
  if muerte then rangoAnios 30 35
  else if danioGrave then rangoAnios 26 30
  else if prioritariaOVinculo then rangoAnios 22 26
  else rangoAnios 19 22

/-- La trata que causa la muerte empieza donde termina la pena del asesinato (Art. 140). -/
theorem trata_con_muerte_sobre_asesinato (p d : Bool) : (trata p d true).min = asesinato.max := by
  cases p <;> cases d <;> decide

/-- Treinta a treinta y cinco años no tiene numeral en la tabla de multas del Art. 70 (I-506). -/
theorem trata_con_muerte_sin_multa (p d : Bool) : escalaDe (trata p d true) = none := by
  cases p <;> cases d <;> decide

/-- Cada circunstancia del Art. 92 sube el rango un escalón entero: el mínimo de una es el máximo
de la anterior. -/
theorem trata_escalonada :
    (trata false false false).max = (trata true false false).min ∧
    (trata true false false).max = (trata false true false).min ∧
    (trata false true false).max = (trata false false true).min := by decide

/-- Art. 94: la persona jurídica responsable de trata "será sancionada con multa de cien a mil
salarios básicos unificados del trabajador en general y la extinción de la misma." -/
def multaTrataPersonaJuridica : Rango := multaSBU 100 1000

/-- Con el salario básico de 2026 (US$ 482), de US$ 48.200 a US$ 482.000. -/
example : (salarioBasico 2026).map (multaSBU.enCentavos multaTrataPersonaJuridica) =
    some ⟨usd 48200, usd 482000⟩ := by decide

/-! ## Sección Tercera: diversas formas de explotación -/

/-- Art. 95: quien extraiga o manipule órganos o tejidos de personas vivas "será sancionada con pena
privativa de libertad de diez a trece años."

Art. 95: "Si la infracción se ha cometido en personas de grupos de atención prioritaria, se
sancionará con pena privativa de libertad de trece a dieciséis años."

Art. 95: "Si se trata de componentes anatómicos no vitales o tejidos reproductibles, será
sancionada con pena privativa de libertad de siete a diez años."

Art. 95: "Cuando se produzca la muerte de la víctima se sancionará con pena privativa de libertad
de veintidós a veintiséis años."

Art. 95: "Si la infracción se comete sobre un cadáver, será sancionada con pena privativa de
libertad de siete a diez años." -/
inductive ExtraccionOrganos where
  | basica
  | grupoPrioritario
  | noVitales
  | muerte
  | cadaver
  deriving Repr, DecidableEq

def ExtraccionOrganos.pena : ExtraccionOrganos → Rango
  | .basica => rangoAnios 10 13
  | .grupoPrioritario => rangoAnios 13 16
  | .noVitales => rangoAnios 7 10
  | .muerte => rangoAnios 22 26
  | .cadaver => rangoAnios 7 10

/-- Art. 95: el profesional de la salud "quedará además inhabilitado para el ejercicio de su
profesión por el mismo tiempo de la condena, una vez cumplida ésta." Días de inhabilitación. -/
def inhabilitacionProfesionalSalud (condena : Nat) (esProfesionalSalud : Bool) : Nat :=
  if esProfesionalSalud then condena else 0

/-- Art. 96: el tráfico de órganos "será sancionada con pena privativa de libertad de trece a
dieciséis años." -/
def traficoOrganos : Rango := rangoAnios 13 16

/-- Art. 97: la publicidad del tráfico de órganos "será sancionada con pena privativa de libertad de
siete a diez años." -/
def publicidadTraficoOrganos : Rango := rangoAnios 7 10

/-- Art. 98: el trasplante sin autorización "será sancionada con pena privativa de libertad de tres
a cinco años."

Art. 98: "Si los componentes anatómicos extraídos o implantados provienen de niñas, niños o
adolescentes, personas con discapacidad o adultos mayores, será sancionada con pena privativa de
libertad de cinco a siete años." -/
def trasplanteSinAutorizacion (grupoProtegido : Bool) : Rango :=
  if grupoProtegido then rangoAnios 5 7 else rangoAnios 3 5

/-- Art. 99: el turismo para el tráfico de órganos "será sancionada con pena privativa de libertad
de siete a diez años." -/
def turismoOrganos : Rango := rangoAnios 7 10

/-- Art. 100: la explotación sexual "será sancionada con pena privativa de libertad de trece a
dieciséis años."

Art. 100: con víctimas de los grupos que enumera o con vínculo con el agresor, "la pena privativa de
libertad será de dieciséis a diecinueve años." -/
def explotacionSexual (agravada : Bool) : Rango :=
  if agravada then rangoAnios 16 19 else rangoAnios 13 16

/-- Art. 101: la prostitución forzada "será sancionada con pena privativa de libertad de trece a
dieciséis años, en alguna o más de las siguientes circunstancias". -/
def prostitucionForzada : Rango := rangoAnios 13 16

/-- Art. 102: el turismo sexual "será sancionada con pena privativa de libertad de siete a diez
años."

Art. 102: "Si las víctimas se encuentran en alguno de los siguientes casos, la pena privativa de
libertad será de diez a trece años". -/
def turismoSexual (agravado : Bool) : Rango :=
  if agravado then rangoAnios 10 13 else rangoAnios 7 10

/-- Art. 103: la pornografía con niñas, niños o adolescentes "será sancionada con pena privativa de
libertad de trece a dieciséis años."

Art. 103: "Si la víctima, además, sufre algún tipo de discapacidad o enfermedad grave o incurable,
se sancionará con pena privativa de libertad de dieciséis a diecinueve años."

Art. 103: cuando la persona infractora es pariente, tutor o quien abusó por su profesión, "será
sancionada con pena privativa de libertad de veintidós a veintiséis años." -/
def pornografiaInfantil (discapacidadOEnfermedad parienteOConfianza : Bool) : Rango :=
  if parienteOConfianza then rangoAnios 22 26
  else if discapacidadOEnfermedad then rangoAnios 16 19
  else rangoAnios 13 16

/-- Art. 104: la comercialización de pornografía infantil "será sancionada con pena privativa de
libertad de diez a trece años." -/
def comercializacionPornografiaInfantil : Rango := rangoAnios 10 13

/-- Art. 105: los trabajos forzados u otras formas de explotación laboral "será sancionada con pena
privativa de libertad de diez a trece años."

Art. 105, numeral 2: "Cuando en estos se utilice a niñas, niños o adolescentes menores a quince
años de edad."

Art. 105, numeral 3: "Cuando se utilice a adolescentes mayores a quince años de edad en trabajos
peligrosos, nocivos o riesgosos". Una persona menor de dieciocho años en trabajo peligroso, o
menor de quince en cualquier trabajo (la edad en años cumplidos, I-511). -/
def explotacionLaboralPorEdad (edad : Nat) (peligroso : Bool) : Bool :=
  decide (edad < 15) || (decide (edad < 18) && peligroso)

def trabajosForzados : Rango := rangoAnios 10 13

/-- A los catorce años todo trabajo cuenta; a los dieciséis, solo el peligroso. -/
example : explotacionLaboralPorEdad 14 false = true ∧ explotacionLaboralPorEdad 16 false = false ∧
    explotacionLaboralPorEdad 16 true = true := by decide

/-- Art. 106: la promesa de matrimonio o unión de hecho servil "será sancionada con pena privativa
de libertad de diez a trece años." -/
def matrimonioServil : Rango := rangoAnios 10 13

/-- Art. 107: la adopción ilegal "será sancionada con pena privativa de libertad de diez a trece
años." -/
def adopcionIlegal : Rango := rangoAnios 10 13

/-- Art. 108: quien someta a mendicidad a otra persona "será sancionada con pena privativa de
libertad de diez a trece años." -/
def mendicidad : Rango := rangoAnios 10 13

/-- Art. 109: la persona jurídica "será sancionada con la extinción y multa de diez a mil salarios
básicos unificados del trabajador en general." -/
def multaExplotacionPersonaJuridica : Rango := multaSBU 10 1000

/-- La multa de la persona jurídica por trata parte diez veces más alta que la de las otras formas
de explotación, con el mismo techo. -/
theorem multa_trata_y_explotacion :
    multaTrataPersonaJuridica.min = 10 * multaExplotacionPersonaJuridica.min ∧
    multaTrataPersonaJuridica.max = multaExplotacionPersonaJuridica.max := by decide

def explotacion : List Rango :=
  [trata false false false, trata true false false, trata false true false,
    ExtraccionOrganos.basica.pena, ExtraccionOrganos.grupoPrioritario.pena,
    ExtraccionOrganos.noVitales.pena, ExtraccionOrganos.muerte.pena,
    ExtraccionOrganos.cadaver.pena, traficoOrganos, publicidadTraficoOrganos,
    trasplanteSinAutorizacion false, trasplanteSinAutorizacion true, turismoOrganos,
    explotacionSexual false, explotacionSexual true, prostitucionForzada, turismoSexual false,
    turismoSexual true, pornografiaInfantil false false, pornografiaInfantil true false,
    pornografiaInfantil false true, comercializacionPornografiaInfantil, trabajosForzados,
    matrimonioServil, adopcionIlegal, mendicidad]

/-! ## Comprobaciones -/

/-- Todos los rangos de los Arts. 79 a 108 están bien formados y caben en el Art. 59. -/
theorem graves_violaciones_validas : rangosValidos
    (trata false false true :: gravesViolaciones ++ explotacion) = true := by
  decide

/-- Todos, salvo la trata con muerte, tienen numeral en la tabla del Art. 70: la multa queda
determinada. -/
theorem graves_violaciones_con_multa : rangosConMulta (gravesViolaciones ++ explotacion) = true := by
  decide

/-- El genocidio lleva la multa más alta de la tabla: de mil a mil quinientos salarios básicos. -/
theorem multa_del_genocidio : escalaDe genocidio = some .veintiseisATreintaAnios := by decide

/-- El genocidio con una agravante llega exactamente al techo de cuarenta años del Art. 59. -/
theorem genocidio_agravado_es_el_techo :
    (penaSegunCircunstancias genocidio 0 1).max = penaMaxima := by decide

end LeyesEcuador.COIP
