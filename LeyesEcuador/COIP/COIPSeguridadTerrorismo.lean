import LeyesEcuador.COIP.COIPFinancieroEstado

/-!
# Seguridad pública, armas, terrorismo y delincuencia organizada (COIP, Arts. 346 a 370)

Autor: Daniel Sánchez

Las penas del resto de los delitos contra la seguridad pública, los delitos militares de los
Arts. 353 a 358, las armas, el terrorismo y su financiación, la delincuencia organizada y la
asociación ilícita. Los Arts. 359 y 368 están derogados.
-/

namespace LeyesEcuador.COIP

/-- Art. 346: la paralización de un servicio público "será sancionada con pena privativa de libertad
de uno a tres años." -/
def paralizacionServicioPublico : Rango := rangoAnios 1 3

/-- Art. 347: la destrucción de registros "será sancionada con pena privativa de libertad de siete a
diez años." -/
def destruccionRegistros : Rango := rangoAnios 7 10

/-- Art. 348: la incitación a discordia "será sancionada con pena privativa de libertad de uno a tres
años." -/
def incitacionDiscordia : Rango := rangoAnios 1 3

/-- Art. 349: los grupos subversivos, "será sancionada con pena privativa de libertad de cinco a
siete años." -/
def gruposSubversivos : Rango := rangoAnios 5 7

/-- Art. 350: la instrucción militar ilegal "será sancionada con pena privativa de libertad de seis
meses a dos años." -/
def instruccionMilitarIlegal : Rango := ⟨meses 6, anios 2⟩

/-- Art. 351: la infiltración en zonas de seguridad "será sancionada con pena privativa de libertad
de seis meses a dos años." -/
def infiltracionZonasSeguridad : Rango := ⟨meses 6, anios 2⟩

/-- Art. 352: el ocultamiento de objetos para el socorro "será sancionada con pena privativa de
libertad de tres a cinco años." -/
def ocultamientoSocorro : Rango := rangoAnios 3 5

/-! ## Arts. 353 a 358: delitos militares -/

/-- Art. 353: "Será sancionada con pena privativa de libertad de siete a diez años, en tiempo de paz,
y con pena privativa de libertad de diez a trece años, en conflicto armado". -/
def traicionPatria (conflictoArmado : Bool) : Rango :=
  if conflictoArmado then rangoAnios 10 13 else rangoAnios 7 10

/-- Art. 354: el espionaje en tiempo de paz, "será sancionado con pena privativa de libertad de siete
a diez años".

Art. 354: "Si la o el servidor público realiza alguno o varios de estos actos en tiempo de conflicto
armado, será sancionado con pena privativa de libertad de diez a trece años." -/
def espionaje (conflictoArmado : Bool) : Rango :=
  if conflictoArmado then rangoAnios 10 13 else rangoAnios 7 10

/-- Traición y espionaje tienen la misma escala; el conflicto armado sube un escalón. -/
theorem traicion_igual_espionaje (c : Bool) : traicionPatria c = espionaje c := by
  cases c <;> rfl

/-- Art. 355: la omisión en el abastecimiento "será sancionado con pena privativa de libertad de
tres a cinco años." -/
def omisionAbastecimiento : Rango := rangoAnios 3 5

/-- Art. 356: el atentado contra la seguridad de las operaciones "será sancionado con pena privativa
de libertad de tres a cinco años cuando".

Art. 356: el reservista que no concurra "será sancionado con pena privativa de libertad de uno a tres
años."

Art. 356: "Si dichos actos se cometen en conflicto armado internacional, será sancionado con el
máximo de pena privativa de libertad prevista en este artículo." El máximo es el de la conducta de
cada uno (I-522). -/
def atentadoOperaciones (reservista : Bool) : Rango :=
  if reservista then rangoAnios 1 3 else rangoAnios 3 5

def atentadoOperacionesEnConflicto (reservista : Bool) : Nat := (atentadoOperaciones reservista).max

/-- Art. 357: la deserción "Será sancionado con pena privativa de libertad de tres meses a un año".

Art. 357: "A la o al desertor se le impondrá el máximo de la pena privativa de libertad si la
deserción se comete por complot o en territorio enemigo." -/
def desercion : Rango := ⟨meses 3, anios 1⟩

/-- Art. 358: la omisión de aviso de deserción "será sancionado con pena privativa de libertad de
tres meses a un año."

Art. 358: "Se impondrá el máximo de la pena privativa de libertad si la omisión del aviso de
deserción se comete por complot o en territorio enemigo." -/
def omisionAvisoDesercion : Rango := ⟨meses 3, anios 1⟩

/-- Pena de los Arts. 357 y 358: el máximo, un año, si hubo complot o territorio enemigo; si no,
el rango entero. -/
def penaDesercion (complotOTerritorioEnemigo : Bool) : Rango :=
  if complotOTerritorioEnemigo then ⟨desercion.max, desercion.max⟩ else desercion

/-- Quien calla la deserción arriesga lo mismo que el desertor. -/
theorem aviso_igual_desercion : omisionAvisoDesercion = desercion := rfl

/-! ## Arts. 360 a 362.2: armas y distintivos -/

/-- Art. 360: la tenencia sin autorización "será sancionada con pena privativa de libertad de seis
meses a un año."

Art. 360: "La persona que porte armas de fuego sin autorización será sancionada con pena privativa
de libertad de tres a cinco años." -/
def armaUsoCivil (porte : Bool) : Rango :=
  if porte then rangoAnios 3 5 else ⟨meses 6, anios 1⟩

/-- Art. 360: "No comete delito de tenencia o porte no autorizado de armas, la persona que demuestre
que ha presentado la solicitud de renovación del respectivo permiso al organismo de control
correspondiente y que este se encuentra en trámite."

Art. 360: "La aplicación de esta disposición requerirá que la solicitud de renovación haya sido
presentada con una anterioridad que no supere los noventa días." Los días se cuentan hasta el hecho
y el límite incluye el día noventa (I-523). -/
def renovacionExime (enTramite : Bool) (diasDesdeSolicitud : Nat) : Bool :=
  enTramite && decide (diasDesdeSolicitud ≤ 90)

example : renovacionExime true 90 = true ∧ renovacionExime true 91 = false ∧
    renovacionExime false 10 = false := by decide

/-- Art. 360.1: la tenencia de armas de uso privativo "será sancionada con pena privativa de libertad
de diez a trece años."

Art. 360.1: "La persona que porte las armas descritas en el presente inciso será sancionada con pena
privativa de libertad de diecinueve a veintidós años." -/
def armaUsoPrivativo (porte : Bool) : Rango :=
  if porte then rangoAnios 19 22 else rangoAnios 10 13

/-- El arma de uso privativo de la fuerza pública siempre pesa más que la de uso civil, en
tenencia y en porte. -/
theorem privativo_pesa_mas (porte : Bool) :
    (armaUsoCivil porte).max < (armaUsoPrivativo porte).min := by cases porte <;> decide

/-- Art. 361: las armas prohibidas o no autorizadas, "será sancionada con pena privativa de libertad
de cinco a siete años."

Art. 361: "La pena privativa de libertad será de siete a diez años cuando las armas, municiones o
explosivos tengan alteraciones o modificaciones respecto de su condición original que incrementen su
letalidad." -/
def armasNoAutorizadas (alteradas : Bool) : Rango :=
  if alteradas then rangoAnios 7 10 else rangoAnios 5 7

/-- Art. 362: el tráfico de armas "será sancionada con pena privativa de libertad de dieciséis a
diecinueve años."

Art. 362: quien patrocine, financie o dirija esas actividades "será sancionada con pena privativa de
libertad de diecinueve a veintidós años."

Art. 362: "En el caso de que estas sean químicas, biológicas, toxínicas, nucleares o contaminantes
para la vida, la salud o el ambiente, la pena privativa de libertad será de veintidós a veintiséis
años."

Art. 362: "Si las actividades descritas son destinadas o empleadas para conflicto bélico, se
sancionará con pena privativa de libertad de veintidós a veintiséis años." -/
def traficoArmas : Fin 3 → Rango
  | 0 => rangoAnios 16 19
  | 1 => rangoAnios 19 22
  | 2 => rangoAnios 22 26

/-- Art. 362.1: el uso fraudulento de uniformes o distintivos "será sancionada con la pena privativa
de libertad de uno a tres años."

Art. 362.1: si se usan los de las entidades de seguridad ciudadana para inducir a error, "Se
sancionará con pena privativa de libertad de tres a cinco años".

Art. 362.1: si son de la Policía Nacional o las Fuerzas Armadas, "la pena privativa de libertad será
de cinco a siete años." -/
def usoFraudulentoUniformes : Fin 3 → Rango
  | 0 => rangoAnios 1 3
  | 1 => rangoAnios 3 5
  | 2 => rangoAnios 5 7

/-- Art. 362.2: la fabricación o venta ilícita de uniformes o distintivos "será sancionada con pena
privativa de libertad de uno a tres años."

Art. 362.2: si son de la Policía Nacional o las Fuerzas Armadas, "la pena privativa de libertad será
de tres a cinco años."

Art. 362.2: si los comete el servidor de la institución o su custodio, "la pena privativa de libertad
será de cinco a siete años." -/
def comercioUniformes : Fin 3 → Rango
  | 0 => rangoAnios 1 3
  | 1 => rangoAnios 3 5
  | 2 => rangoAnios 5 7

/-- Los Arts. 362.1 y 362.2 tienen la misma escala de tres grados. -/
theorem uniformes_misma_escala (g : Fin 3) : usoFraudulentoUniformes g = comercioUniformes g := by
  match g with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- Art. 363: la instigación "será sancionada con pena privativa de libertad de seis meses a dos
años." -/
def instigacion : Rango := ⟨meses 6, anios 2⟩

/-- Art. 364: el incendio "será sancionada con pena privativa de libertad de diez a trece años". -/
def incendio : Rango := rangoAnios 10 13

/-- Art. 365: la apología "será sancionada con pena privativa de libertad de quince a treinta días."
-/
def apologia : Rango := ⟨15, 30⟩

/-! ## Arts. 366 a 370: terrorismo y delincuencia organizada -/

/-- Art. 366: el terrorismo "será sancionada con pena privativa de libertad de diecinueve a veintidós
años".

Art. 366: "La pena privativa de libertad será de veintidós a veintiséis años" en los nueve numerales.

Art. 366: "Cuando por el cometimiento de la infracción se produzca la muerte de una o más personas,
será sancionada con pena privativa de libertad de veintiséis a treinta años." -/
def terrorismo : Fin 3 → Rango
  | 0 => rangoAnios 19 22
  | 1 => rangoAnios 22 26
  | 2 => rangoAnios 26 30

/-- Art. 366: "Cuando se cometa desde o en centros de privación de libertad se aplicará la pena
máxima que corresponda añadida en un tercio." Es la misma cuenta que la reincidencia. -/
def terrorismoDesdeCarcel (grado : Fin 3) : Nat := penaReincidencia (terrorismo grado)

/-- Con muerte y desde la cárcel, el terrorismo llega exactamente al tope de cuarenta años del
Art. 59. -/
theorem terrorismo_carcel_tope : terrorismoDesdeCarcel 2 = penaMaxima := by decide

/-- Ningún grado pasa el tope. -/
theorem terrorismo_carcel_valido (g : Fin 3) : penaValida (terrorismoDesdeCarcel g) = true := by
  match g with
  | 0 => decide
  | 1 => decide
  | 2 => decide

/-- Art. 367: la financiación del terrorismo "será sancionada con pena privativa de libertad de
veintidós a veintiséis años."

Art. 367: los delitos de este artículo "serán también sancionados con multa equivalente al duplo del
monto de los fondos y activos proporcionados, ofrecidos o recolectados".

Art. 367: el servidor público queda inhabilitado "por un tiempo igual al doble de la condena." -/
def financiacionTerrorismo : Rango := rangoAnios 22 26

def multaFinanciacionTerrorismo (fondos : Nat) : Nat := 2 * fondos

def inhabilitacionFinanciacion (condena : Nat) : Nat := 2 * condena

/-- Financiar pesa lo mismo que los numerales agravados del terrorismo. -/
theorem financiar_como_terrorismo_agravado : financiacionTerrorismo = terrorismo 1 := rfl

/-- Art. 369: quien financie, dirija o planifique la organización delictiva "será sancionada con
pena privativa de libertad de veintidós a veintiséis años."

Art. 369: "Los demás colaboradores serán sancionados con pena privativa de libertad de diez a trece
años."

Art. 369: "La pena privativa de libertad será de veintiséis a treinta años" si el propósito es uno de
los delitos de la lista; "En este caso, los colaboradores serán sancionados con pena privativa de
libertad de diecinueve a veintidós años." -/
def delincuenciaOrganizada (colaborador delitoListado : Bool) : Rango :=
  match colaborador, delitoListado with
  | false, false => rangoAnios 22 26
  | true, false => rangoAnios 10 13
  | false, true => rangoAnios 26 30
  | true, true => rangoAnios 19 22

/-- El colaborador siempre arriesga menos que quien dirige o financia. -/
theorem colaborador_menos (l : Bool) :
    (delincuenciaOrganizada true l).max < (delincuenciaOrganizada false l).min := by
  cases l <;> decide

/-- Art. 369: la organización tiene el propósito de cometer "delitos sancionados con pena privativa
de libertad de más de cinco años". La pena del delito fin se mide por su máximo (I-524). -/
def finDelincuenciaOrganizada (r : Rango) : Bool := decide (anios 5 < r.max)

/-- Art. 370: "Cuando dos o más personas se asocien con el fin de cometer delitos, sancionados con
pena privativa de libertad de menos de cinco años, cada una de ellas será sancionada, por el solo
hecho de la asociación, con pena privativa de libertad de tres a cinco años." -/
def asociacionIlicita : Rango := rangoAnios 3 5

def finAsociacionIlicita (r : Rango) : Bool := decide (r.max < anios 5)

/-- Un delito de tres a cinco años no es fin de la delincuencia organizada ni de la asociación
ilícita: su máximo no es "más" ni "menos" de cinco años (I-524). -/
theorem hueco_cinco_anios :
    finDelincuenciaOrganizada (rangoAnios 3 5) = false ∧
      finAsociacionIlicita (rangoAnios 3 5) = false := by decide

/-- Art. 369.1: el reclutamiento de niñas, niños y adolescentes con fines delictivos "será
sancionada con pena privativa de libertad de veintidós a veintiséis años." -/
def reclutamientoFinesDelictivos : Rango := rangoAnios 22 26

/-- Reclutar niñas, niños y adolescentes para delinquir pesa lo mismo que el reclutamiento del
Art. 127. -/
theorem reclutamiento_igual_conflicto : reclutamientoFinesDelictivos = reclutamientoMenores := rfl

def seguridadTerrorismo : List Rango :=
  [paralizacionServicioPublico, destruccionRegistros, incitacionDiscordia, gruposSubversivos,
    instruccionMilitarIlegal, infiltracionZonasSeguridad, ocultamientoSocorro, traicionPatria false,
    traicionPatria true, omisionAbastecimiento, atentadoOperaciones false,
    atentadoOperaciones true, armaUsoCivil true, armaUsoPrivativo false, armaUsoPrivativo true,
    armasNoAutorizadas false, armasNoAutorizadas true, traficoArmas 0, traficoArmas 1, traficoArmas 2,
    usoFraudulentoUniformes 0, usoFraudulentoUniformes 1, usoFraudulentoUniformes 2,
    instigacion, incendio, terrorismo 0, terrorismo 1, terrorismo 2, financiacionTerrorismo,
    delincuenciaOrganizada false false, delincuenciaOrganizada true false,
    delincuenciaOrganizada false true, delincuenciaOrganizada true true, reclutamientoFinesDelictivos,
    asociacionIlicita]

/-- Todos los rangos de los Arts. 346 a 370 están bien formados y caben en el Art. 59. -/
theorem seguridad_terrorismo_validos :
    rangosValidos (desercion :: armaUsoCivil false :: apologia :: penaDesercion true ::
      seguridadTerrorismo) = true := by decide

/-- Los de la lista tienen numeral en el Art. 70. Tres meses a un año (Arts. 357 y 358) no lo
tiene (I-506). -/
theorem seguridad_terrorismo_con_multa : rangosConMulta seguridadTerrorismo = true := by decide

end LeyesEcuador.COIP
