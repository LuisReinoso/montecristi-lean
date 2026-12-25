import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.Territorio
import LeyesEcuador.COOTAD.ContribucionMejoras

/-!
# Consejo Nacional de Competencias y finanzas de los GAD (COOTAD, Arts. 118 a 186)

Autor: Daniel Sánchez

Cómo se integra y decide el Consejo Nacional de Competencias, en qué plazo se
entregan los recursos de una competencia transferida, en qué casos se
interviene una competencia, y varias reglas de las finanzas de los GAD: la
sanción por no remitir la información presupuestaria, la compensación de los
beneficios tributarios, el plazo de las garantías del gobierno central, el
recargo provincial a la alcabala, la contribución de mejoras provincial y el
fondo de las parroquias rurales.
-/

namespace LeyesEcuador.COOTAD

open Constitucion

/-! ## Arts. 118 y 121: Consejo Nacional de Competencias -/

/-- Art. 118: integran el Consejo "a) Un delegado o delegada permanente del
Presidente de la República, quien lo presidirá, con voto dirimente" y un
representante de los gobiernos regionales y metropolitanos, uno de los
provinciales, uno de los municipales y uno de los parroquiales rurales. -/
def miembrosDelConsejoDeCompetencias : Nat := 5

/-- Art. 118: "El quórum de las sesiones del Consejo Nacional de Competencias
se conformará con la mayoría absoluta de sus miembros." -/
def hayQuorumEnElConsejo (presentes : Nat) : Bool :=
  mayoriaAbsoluta presentes miembrosDelConsejoDeCompetencias

example : hayQuorumEnElConsejo 3 = true := by decide
example : hayQuorumEnElConsejo 2 = false := by decide

/-- Art. 121: "Las resoluciones del Consejo Nacional de Competencias serán
debidamente motivadas y adoptadas por la mayoría absoluta de sus miembros."
"En caso de empate, el presidente tendrá voto dirimente." El empate lo decide
el lado del presidente, como en el Art. 253 de la Constitución, aunque ese lado
no llegue a tres votos (I-734). -/
def resolucionDelConsejoAprobada (aFavor enContra : Nat) (presidenteAFavor : Bool) : Bool :=
  if aFavor = enContra then presidenteAFavor
  else mayoriaAbsoluta aFavor miembrosDelConsejoDeCompetencias

/-- En un empate la resolución es la del Art. 253 de la Constitución. -/
theorem empate_del_consejo_es_el_constitucional (v : Nat) (p : Bool) :
    resolucionDelConsejoAprobada v v p = resuelveConDirimente v v p := by
  simp [resolucionDelConsejoAprobada, resuelveConDirimente]

example : resolucionDelConsejoAprobada 3 2 false = true := by decide
example : resolucionDelConsejoAprobada 2 1 true = false := by decide
example : resolucionDelConsejoAprobada 2 2 true = true := by decide

/-! ## Art. 123: comisiones de costeo -/

/-- Art. 123: la comisión de costeo está "integrada en partes iguales, por
representantes técnicos del gobierno central y de los gobiernos autónomos
descentralizados". Por el gobierno central van tres representantes (literal
a) y por los GAD, "tres representantes con capacidad de decisión institucional"
(literal b). -/
def comisionDeCosteoParitaria (delGobiernoCentral deLosGAD : Nat) : Bool :=
  delGobiernoCentral = 3 && deLosGAD = 3

example : comisionDeCosteoParitaria 3 3 = true := by decide
example : comisionDeCosteoParitaria 3 2 = false := by decide

/-! ## Art. 139: catastros -/

/-- Art. 139: "Es obligación de dichos gobiernos actualizar cada dos años los
catastros y la valoración de la propiedad urbana y rural." Si la actualización
está al día, con los años desde la última. Un año empezado cuenta como año entero:
dos años y once meses son tres. -/
def catastroAlDia (aniosDesdeLaUltimaActualizacion : Nat) : Bool :=
  aniosDesdeLaUltimaActualizacion ≤ 2

/-! ## Art. 154: entrega de los recursos de una competencia -/

/-- Art. 154, literal e): "En el plazo máximo de tres meses contados desde la
publicación en el Registro Oficial de la resolución, los ministerios
correspondientes de la Función Ejecutiva realizarán la entrega efectiva de los
recursos materiales y tecnológicos". Un mes empezado cuenta como mes entero: tres
meses y veinte días son cuatro. -/
def entregaDeRecursosATiempo (mesesDesdeLaPublicacion : Nat) : Bool :=
  mesesDesdeLaPublicacion ≤ 3

/-! ## Art. 157: intervención de competencias -/

/-- Art. 157: causales de intervención, "exclusivamente en los siguientes
casos: a) Por omisión del ejercicio de una o más competencias o la prestación
de uno o más servicios del titular; b) Por ineficacia en el ejercicio de la
competencia o la prestación del servicio, debidamente comprobada por el Consejo
Nacional de Competencias; y, c) Por solicitud, expresa y voluntaria, del propio
gobierno autónomo descentralizado." Además: "El Consejo Nacional de Competencias
adicionalmente, podrá también autorizar intervenciones parciales para la adecuada
prestación y complementación de los servicios públicos." -/
inductive CausaDeIntervencion where
  | omision
  | ineficaciaComprobada
  | solicitudDelGAD
  | emergenciaDeclarada
  | parcialParaComplementarServicios
  | otra
  deriving Repr, DecidableEq

/-- Art. 157: "en casos de emergencia declarada, un nivel de gobierno podrá
asumir subsidiariamente las competencias de otro sin necesidad de
autorización previa del Consejo Nacional de Competencias". Si una causa
permite intervenir y si hace falta autorización previa del Consejo. -/
def intervencionPosible : CausaDeIntervencion → Bool
  | .otra => false
  | _ => true

def requiereAutorizacionPrevia : CausaDeIntervencion → Bool
  | .emergenciaDeclarada => false
  | _ => true

/-! ## Art. 168: información presupuestaria -/

/-- Art. 168: "Los ejecutivos de los gobiernos autónomos descentralizados
remitirán trimestralmente, la información financiera y presupuestaria". "En el
caso de incumplimiento deliberado de esta obligación será sancionado con el
veinticinco por ciento (25%) de la remuneración básica unificada de la máxima
autoridad." -/
def remisionesPresupuestariasAlAnio : Nat := 4

def sancionPorNoRemitir (remuneracionDeLaMaximaAutoridad : Centavos) : Centavos :=
  porcentaje 25 remuneracionDeLaMaximaAutoridad

/-- Una máxima autoridad que gana US$ 5.000 paga US$ 1.250. -/
example : sancionPorNoRemitir (usd 5000) = usd 1250 := by decide

/-! ## Art. 169: beneficios tributarios -/

/-- Art. 169: "La previsión del impacto presupuestario y financiero de las
medidas de compensación no será menor a la respectiva disminución del ingreso
en los ejercicios financieros para los cuales se establecerán metas fiscales."
Si un beneficio tributario está compensado, con la disminución y la
compensación de cada ejercicio. -/
def beneficioCompensado (ejercicios : List (Centavos × Centavos)) : Bool :=
  ejercicios.all (fun e => e.1 ≤ e.2)

example : beneficioCompensado [(usd 1000, usd 1000), (usd 800, usd 900)] = true := by decide
example : beneficioCompensado [(usd 1000, usd 999)] = false := by decide

/-! ## Art. 176: garantías del gobierno central -/

/-- Art. 176: "El gobierno central tendrá noventa días de plazo para otorgar
las garantías para la obtención de créditos contraídos por los gobiernos
autónomos descentralizados, siempre y cuando cuenten con la capacidad de pago
respectiva de acuerdo a la ley." -/
def garantiaATiempo (dias : Nat) : Bool := dias ≤ 90

/-! ## Arts. 180 y 182: ingresos provinciales -/

/-- Art. 180: los GAD provinciales "serán beneficiarios de una milésima por
ciento (0,001%) adicional al impuesto de Alcabalas." Se calcula sobre la base
imponible de la alcabala, redondeado hacia abajo al centavo (I-733). -/
def adicionalProvincialAlcabala (baseImponible : Centavos) : Centavos :=
  baseImponible / 100000

/-- En una venta de US$ 100 000 el adicional es un dólar. -/
example : adicionalProvincialAlcabala (usd 100000) = usd 1 := by decide

/-- Art. 182: "El propietario no responderá por concepto de contribución
especial de mejoras, sino hasta el valor de su propiedad, establecido antes de
iniciarse la obra." -/
def contribucionProvincialExigible (contribucion valorAntesDeLaObra : Nat) : Nat :=
  min contribucion valorAntesDeLaObra

/-- El tope provincial es el mismo del Art. 576 para las municipalidades. -/
theorem tope_provincial_es_el_municipal (c v : Nat) :
    contribucionProvincialExigible c v = contribucionExigibleAlPropietario c v := rfl

/-- Art. 182: las contribuciones "serán recaudadas por el gobierno autónomo
descentralizado provincial hasta en diez anualidades contadas desde la
terminación de la respectiva obra". -/
def anualidadesValidas (anualidades : Nat) : Bool := 1 ≤ anualidades && anualidades ≤ 10

/-! ## Art. 186: fondo de las parroquias rurales -/

/-- Art. 186: el fondo de los tributos generados en las parroquias rurales es
uno "cuyo cincuenta por ciento (50%) se reinvertirá equitativamente entre todas
las parroquias rurales de la respectiva circunscripción territorial y el
cincuenta por ciento (50%) restante se invertirá bajo criterios de población y
necesidades básicas insatisfechas." Parte igual de cada parroquia y reparto
del resto con un peso por parroquia que el modelo recibe como dato. -/
def parteIgualDelFondo (fondo parroquias : Nat) : Centavos := porcentaje 50 fondo / parroquias

def repartoPorCriterios (fondo : Nat) (pesos : List Nat) : List Centavos :=
  repartir (fondo - porcentaje 50 fondo) pesos

/-- Las partes iguales no pasan de la mitad del fondo. -/
theorem partes_iguales_del_fondo (f p : Nat) :
    p * parteIgualDelFondo f p ≤ porcentaje 50 f := Nat.mul_div_le _ _

example : parteIgualDelFondo (usd 100000) 4 = usd 12500 := by decide

end LeyesEcuador.COOTAD
