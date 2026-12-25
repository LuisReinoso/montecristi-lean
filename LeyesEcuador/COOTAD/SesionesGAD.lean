import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.Territorio

/-!
# Sesiones, quórum, mayorías y remoción en los GAD (COOTAD, Arts. 318 a 325, 332, 334, 336 y 358)

Autor: Daniel Sánchez

Cada cuánto sesionan los consejos, concejos y juntas, con qué anticipación se
convocan, cuál es el quórum, con qué mayoría se aprueban ordenanzas, acuerdos y
resoluciones, cómo se remueve a una autoridad y cuánto pueden ganar los
miembros de los órganos legislativos.

El quórum del Art. 320 es la `mayoriaAbsoluta` de
`Asamblea.lean`, y el voto dirimente del Art. 321 es el de los Arts. 252 y 253
de la Constitución (`resuelveConDirimente` en `Territorio.lean`): aquí se
prueban las dos igualdades. Los Arts. 316 y 317 (publicidad de las sesiones y
sesión inaugural), que reformó la ley del 9-XII-2026, están en
`CootadReformaAutoridades.lean`.
-/

namespace LeyesEcuador.COOTAD

open Constitucion

/-! ## Art. 318: sesiones ordinarias y convocatoria -/

/-- Órganos legislativos de los GAD según su frecuencia de sesiones. -/
inductive OrganoLegislativo where
  /-- Consejo regional, concejo metropolitano o concejo municipal. -/
  | consejoRegionalOConcejo
  /-- Consejo provincial o Consejo de Gobierno de Galápagos. -/
  | consejoProvincial
  | juntaParroquialRural
  deriving Repr, DecidableEq

open OrganoLegislativo

/-- Art. 318: "Los consejos regionales y los concejos metropolitanos y
municipales sesionarán ordinariamente cada ocho días. Los consejos provinciales
y el Consejo de Gobierno de la provincia de Galápagos lo harán al menos una vez
al mes. Las juntas parroquiales rurales se reunirán dos veces al mes como
mínimo." Si las sesiones ordinarias de un mes cumplen la frecuencia, dados los
días del mes en que se hicieron (en orden) y los días que tiene el mes. "Cada
ocho días" se lee como no más de ocho días entre una sesión y la siguiente, ni
antes de la primera ni después de la última (I-714). -/
def frecuenciaCumplida (o : OrganoLegislativo) (dias : List Nat) (diasDelMesActual : Nat) : Bool :=
  match o with
  | consejoRegionalOConcejo =>
      let bordes := (0 :: dias) ++ [diasDelMesActual + 1]
      (bordes.zip bordes.tail).all (fun p => p.2 - p.1 ≤ 8)
  | consejoProvincial => 1 ≤ dias.length
  | juntaParroquialRural => 2 ≤ dias.length

example : frecuenciaCumplida .consejoRegionalOConcejo [7, 14, 21, 28] 30 = true := by decide
example : frecuenciaCumplida .consejoRegionalOConcejo [7, 14, 28] 30 = false := by decide
example : frecuenciaCumplida .juntaParroquialRural [10] 30 = false := by decide

/-- Art. 318: "la convocatoria del ejecutivo del respectivo gobierno autónomo
descentralizado se realizará con al menos setenta y dos horas de anticipación a
la fecha prevista". Art. 319: "La sesión extraordinaria será convocada con al
menos veinte y cuatro horas de anticipación". -/
def convocatoriaATiempo (extraordinaria : Bool) (horasDeAnticipacion : Nat) : Bool :=
  if extraordinaria then 24 ≤ horasDeAnticipacion else 72 ≤ horasDeAnticipacion

example : convocatoriaATiempo false 71 = false := by decide
example : convocatoriaATiempo true 24 = true := by decide

/-- Art. 318: el orden del día puede modificarse "por uno de los miembros con
voto conforme de la mayoría absoluta de los integrantes". -/
def ordenDelDiaModificable (votos integrantes : Nat) (requiereInforme : Bool) : Bool :=
  mayoriaAbsoluta votos integrantes && !requiereInforme

/-! ## Arts. 319 y 320: sesión extraordinaria y quórum -/

/-- Art. 319: se pueden reunir de manera extraordinaria "por convocatoria del
ejecutivo del respectivo gobierno autónomo descentralizado o a petición de al
menos una tercera parte de sus miembros." -/
def puedeConvocarseExtraordinaria (convocaElEjecutivo : Bool) (peticionarios miembros : Nat) :
    Bool :=
  convocaElEjecutivo || alMenos 1 3 peticionarios miembros

example : puedeConvocarseExtraordinaria false 3 9 = true := by decide
example : puedeConvocarseExtraordinaria false 3 10 = false := by decide

/-- Art. 320: pueden "adoptar decisiones válidamente en cualquier clase de
sesión, con la presencia de la mayoría absoluta, conformada por la mitad más
uno de les miembros del órgano legislativo". La mitad se redondea hacia abajo
antes de sumar uno. -/
def hayQuorum (presentes miembros : Nat) : Bool := miembros / 2 + 1 ≤ presentes

/-- La "mitad más uno" del Art. 320 es la mayoría absoluta de `Asamblea.lean`. -/
theorem quorum_es_mayoria_absoluta (p m : Nat) : hayQuorum p m = mayoriaAbsoluta p m := by
  simp only [hayQuorum, mayoriaAbsoluta]
  apply decide_eq_decide.mpr
  omega

/-- Un concejo de nueve miembros necesita cinco; uno de diez, seis. -/
example : hayQuorum 5 9 = true := by decide
example : hayQuorum 5 10 = false := by decide

/-! ## Art. 321: votaciones -/

/-- Art. 321: "Todo voto en blanco se acumulará a la mayoría." "Los ejecutivos de
los gobiernos autónomos descentralizados tendrán voto en las decisiones de los
respectivos órganos legislativos; en caso de empate su voto será dirimente."
Resultado de una votación (`true`, aprobada) con los votos a favor y en contra
y el voto del ejecutivo, que ya está contado en uno de los dos. Los votos en
blanco van al lado que gana y no cambian el resultado (I-715). -/
def votacionAprobada (aFavor enContra _enBlanco : Nat) (votoDelEjecutivo : Bool) : Bool :=
  resuelveConDirimente aFavor enContra votoDelEjecutivo

/-- Votos que suma el lado ganador, con los votos en blanco. -/
def votosDelGanador (aFavor enContra enBlanco : Nat) (votoDelEjecutivo : Bool) : Nat :=
  (if votacionAprobada aFavor enContra enBlanco votoDelEjecutivo then aFavor else enContra)
    + enBlanco

/-- El voto dirimente del Art. 321 es el de los Arts. 252 y 253 de la
Constitución. -/
theorem dirimente_321_es_el_constitucional (s n b : Nat) (v : Bool) :
    votacionAprobada s n b v = resuelveConDirimente s n v := rfl

/-- Los votos en blanco nunca cambian el resultado. -/
theorem blancos_no_deciden (s n b b' : Nat) (v : Bool) :
    votacionAprobada s n b v = votacionAprobada s n b' v := rfl

example : votacionAprobada 4 4 1 true = true := by decide
example : votosDelGanador 5 3 1 false = 6 := by decide

/-! ## Arts. 322 y 323: ordenanzas, acuerdos y resoluciones -/

/-- Art. 322: los órganos legislativos "aprobarán ordenanzas regionales,
provinciales, metropolitanas y municipales, respectivamente, con el voto
conforme de la mayoría de sus miembros." "El proyecto de ordenanza será sometido
a dos debates para su aprobación, realizados en días distintos." La mayoría de
los miembros es la mayoría absoluta (I-716). -/
def ordenanzaAprobada (votos miembros : Nat) (diaPrimerDebate diaSegundoDebate : Nat) : Bool :=
  mayoriaAbsoluta votos miembros && decide (diaPrimerDebate < diaSegundoDebate)

example : ordenanzaAprobada 5 9 3 10 = true := by decide
example : ordenanzaAprobada 5 9 3 3 = false := by decide

/-- Art. 322: el ejecutivo tiene "el plazo de ocho días" para sancionar u
observar; "En el caso de insistencia, se requerirá el voto favorable de las dos
terceras partes de sus integrantes para su aprobación. Si dentro del plazo de
ocho días no se observa o se manda a ejecutar la ordenanza, se considerará
sancionada por el ministerio de la ley." -/
inductive RespuestaDelEjecutivo where
  | sanciona
  /-- Observa la ordenanza el día dado, contado desde que la recibe. -/
  | observa (dia : Nat)
  | silencio
  deriving Repr, DecidableEq

/-- Si la ordenanza queda en vigor tal como la aprobó el legislativo. Ante una
observación a tiempo, el legislativo se allana (queda el texto observado) o
insiste con dos tercios de sus integrantes. -/
def rigeElTextoAprobado (r : RespuestaDelEjecutivo) (votosDeInsistencia integrantes : Nat) : Bool :=
  match r with
  | .sanciona => true
  | .silencio => true
  | .observa dia => decide (8 < dia) || alMenos 2 3 votosDeInsistencia integrantes

/-- El silencio del ejecutivo sanciona la ordenanza. -/
theorem silencio_sanciona (v i : Nat) : rigeElTextoAprobado .silencio v i = true := rfl

/-- Una observación tardía no impide que rija el texto aprobado. -/
theorem observacion_tardia (d v i : Nat) (h : 8 < d) :
    rigeElTextoAprobado (.observa d) v i = true := by
  simp [rigeElTextoAprobado, h]

/-- En un concejo de once integrantes la insistencia necesita ocho votos. -/
example : rigeElTextoAprobado (.observa 5) 8 11 = true := by decide
example : rigeElTextoAprobado (.observa 5) 7 11 = false := by decide

/-- Art. 323: los acuerdos y resoluciones "serán aprobados por el órgano
legislativo del gobierno autónomo, por simple mayoría, en un solo debate". "En
las juntas parroquiales rurales se requerirá de dos sesiones en días distintos"
para el plan de desarrollo, el plan operativo anual con su presupuesto y la
participación en mancomunidades o consorcios. La simple mayoría es tener más
votos a favor que en contra (I-716). -/
def acuerdoAprobado (aFavor enContra sesionesEnDiasDistintos : Nat)
    (juntaParroquialEnCasoEspecial : Bool) : Bool :=
  decide (enContra < aFavor)
    && decide ((if juntaParroquialEnCasoEspecial then 2 else 1) ≤ sesionesEnDiasDistintos)

example : acuerdoAprobado 3 2 1 false = true := by decide
example : acuerdoAprobado 3 2 1 true = false := by decide

/-- Art. 325: en la consulta prelegislativa, cada organización inscrita designa
"sus representantes que no serán más de dos, por cada organización inscrita".
-/
def representantesValidos (representantes : Nat) : Bool := representantes ≤ 2

/-- Art. 324: "La información será remitida dentro de los noventa días
posteriores a su expedición." -/
def remisionATiempo (diasDesdeLaExpedicion : Nat) : Bool := diasDesdeLaExpedicion ≤ 90

/-! ## Arts. 332, 334 y 336: remoción -/

/-- Art. 334: causal de remoción "Por inasistencia injustificada a tres sesiones
consecutivas, válidamente convocadas." -/
def causalPorInasistencia (inasistenciasInjustificadasSeguidas : Nat) : Bool :=
  3 ≤ inasistenciasInjustificadasSeguidas

/-- Art. 332: los dignatarios, "en una sesión y con el voto conforme de las dos
terceras partes de los integrantes del órgano legislativo, podrán ser removidos
de sus cargos". Art. 336: "La remoción se resolverá con el voto conforme de las dos terceras
partes de sus integrantes, para el cálculo, de manera obligatoria se considerará
como parte integrante a los ejecutivos de cada Gobierno Autónomo Descentralizado
de conformidad con la ley, salvo el caso de que el ejecutivo sea el
denunciado." Integrantes que cuentan para los dos tercios: los miembros del
órgano legislativo, más el ejecutivo si no es el denunciado. El legislador
denunciado "no podrá votar", pero sigue contando como integrante (I-717). -/
def integrantesParaRemocion (legisladores : Nat) (ejecutivoDenunciado : Bool) : Nat :=
  if ejecutivoDenunciado then legisladores else legisladores + 1

def remocionAprobada (legisladores : Nat) (ejecutivoDenunciado : Bool) (votosAFavor : Nat) : Bool :=
  alMenos 2 3 votosAFavor (integrantesParaRemocion legisladores ejecutivoDenunciado)

/-- Un alcalde con diez concejales se remueve con siete votos; un concejal del
mismo concejo necesita ocho, porque el alcalde cuenta. -/
example : remocionAprobada 10 true 7 = true := by decide
example : remocionAprobada 10 false 7 = false := by decide
example : remocionAprobada 10 false 8 = true := by decide

/-- Art. 336: términos del trámite, en días hábiles: "dentro del término de dos
días" para remitir la denuncia, "la calificará en el término de cinco días",
"un término de prueba de diez días", "dentro del término de cinco días" para el
informe y la convocatoria a sesión "en el término de dos días". -/
def terminosDeRemocion : List Nat := [2, 5, 10, 5, 2]

/-- De la denuncia a la sesión pasan a lo más 24 días hábiles, sin contar la
citación, para la que la ley no da término. -/
theorem remocion_en_24_dias_habiles : terminosDeRemocion.sum = 24 := rfl

/-- Art. 336: la autoridad removida, "en el término de tres días de haber sido
notificada con la resolución de remoción, podrá solicitar" la consulta al
Tribunal Contencioso Electoral, "que emitirá su pronunciamiento, en mérito de
los autos en el término de diez días." -/
def consultaAlTCEATiempo (diasHabilesDesdeLaNotificacion : Nat) : Bool :=
  diasHabilesDesdeLaNotificacion ≤ 3

def plazoDelTCE : Nat := 10

/-- Art. 336: con falta definitiva del prefecto y del viceprefecto, "de concurrir
que falte más de un año para la terminación del período", el Consejo Nacional
Electoral convoca "dentro del plazo máximo de treinta días" a elecciones; si
falta un año o menos, el consejo provincial designa a los reemplazos entre sus
miembros. Meses que faltan, contados en meses calendario; un mes empezado
cuenta como mes entero: doce meses y medio son trece (I-717). -/
def hayNuevaEleccion (mesesQueFaltanDelPeriodo : Nat) : Bool := 12 < mesesQueFaltanDelPeriodo

example : hayNuevaEleccion 13 = true := by decide
example : hayNuevaEleccion 12 = false := by decide

/-! ## Art. 358: remuneraciones y dietas -/

/-- Art. 358: "En ningún caso la remuneración mensual será superior al cincuenta
por ciento (50%) de la remuneración del ejecutivo del respectivo nivel de
gobierno". "En el caso de los vocales de los gobiernos parroquiales rurales este
porcentaje no podrá ser superior al cuarenta por ciento (40%)." Tope de la
remuneración mensual de un legislador, redondeado hacia abajo (I-01). -/
def topeRemuneracionLegislador (remuneracionDelEjecutivo : Nat) (vocalParroquial : Bool) : Nat :=
  porcentaje (if vocalParroquial then 40 else 50) remuneracionDelEjecutivo

/-- Ningún legislador local puede ganar más de la mitad que su ejecutivo. -/
theorem legislador_gana_a_lo_mas_la_mitad (r : Nat) (v : Bool) :
    topeRemuneracionLegislador r v ≤ r / 2 := by
  simp only [topeRemuneracionLegislador, porcentaje]
  cases v <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Art. 358: las dietas por integrar otros cuerpos colegiados: "en ningún caso,
la suma total mensual de estas dietas podrá exceder del cincuenta por ciento de
su remuneración mensual." -/
def dietasDentroDelTope (dietasDelMes remuneracionMensual : Nat) : Bool :=
  dietasDelMes * 100 ≤ remuneracionMensual * 50

/-- Art. 358: "Los y las viceprefectas no percibirán dietas, sino una remuneración
equivalente al ochenta por ciento (80%) de la fijada para el prefecto o la
prefecta según la ley, siempre que ésta no sea inferior a la de los
funcionarios de libre nombramiento o remoción o de servidores de carrera de más
alta remuneración de la corporación provincial." Si el ochenta por ciento queda
por debajo de esa remuneración, el modelo paga esta última (I-718). -/
def remuneracionViceprefecto (remuneracionDelPrefecto mayorRemuneracionDeServidores : Nat) : Nat :=
  max (porcentaje 80 remuneracionDelPrefecto) mayorRemuneracionDeServidores

theorem viceprefecto_al_menos_80 (p s : Nat) :
    porcentaje 80 p ≤ remuneracionViceprefecto p s := Nat.le_max_left _ _

example : remuneracionViceprefecto (usd 5000) (usd 3000) = usd 4000 := by decide

/-- Art. 358: "El monto total de las dietas percibidas durante un mes, no excederá
del diez por ciento de la remuneración del prefecto o prefecta provincial." Para
los presidentes de juntas parroquiales que integran el consejo provincial. -/
def dietasDePresidenteParroquialDentroDelTope (dietasDelMes remuneracionDelPrefecto : Nat) : Bool :=
  dietasDelMes * 100 ≤ remuneracionDelPrefecto * 10

example : dietasDePresidenteParroquialDentroDelTope (usd 500) (usd 5000) = true := by decide
example : dietasDePresidenteParroquialDentroDelTope (usd 501) (usd 5000) = false := by decide

end LeyesEcuador.COOTAD
