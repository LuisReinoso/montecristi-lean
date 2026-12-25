import LeyesEcuador.COOTAD.TransferenciasGAD
import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.LOSEP.Nepotismo

/-!
# Gasto, contratación, trámites, bienes y tributos locales según la reforma de 2026 (COOTAD, Arts. 198.2, 219, 278.1, 278.2, 363, 363.1, 445, 498, 569 y 592.1)

Autor: Daniel Sánchez

Qué gasto cuenta para la regla del 70 %, cuánta contratación debe ser local,
cuándo se puede pagar una consultoría, qué servicios electrónicos son
obligatorios, el silencio positivo para antenas, la venta directa de terrenos
municipales, los estímulos tributarios y el plazo de las contribuciones de
mejoras. Son artículos que cambió la Ley Orgánica Reformatoria al COOTAD
(R.O.-3S. 425, 9-XII-2026). Las citas de lo reformado se comparan con la
transcripción de esa edición (`data/reformas/cootad.txt`); las demás, con el
consolidado de Lexis.
-/

namespace LeyesEcuador.COOTAD

/-! ## Arts. 198.2 y 219: gasto que cuenta como inversión -/

/-- Un egreso con su ítem del Clasificador Presupuestario: 73.02.05 es grupo 73,
subgrupo 2, ítem 5. `asociadoAActivos` dice si está directa y materialmente
asociado a ejecutar, mantener o reponer activos públicos. -/
structure Egreso where
  grupo : Nat
  subgrupo : Nat
  item : Nat
  monto : Nat
  asociadoAActivos : Bool
  deriving DecidableEq, Repr

/-- Art. 198.2: "se computará únicamente el gasto registrado en los siguientes
grupos, subgrupos e ítems del Clasificador Presupuestario". Del 73, doce
subgrupos, "exclusivamente en los siguientes grupos y subgrupos, cuando se
encuentren directa y materialmente asociados a la ejecución, mantenimiento o
reposición de activos públicos"; de ellos, "73.02 - Servicios Generales, a
excepción de los ítems 73.02.05, 73.02.21, 73.02.48, 73.02.49". Completos, los
grupos 75, 77, 84 y 88. -/
def esComputable (e : Egreso) : Bool :=
  if e.grupo = 73 then
    e.asociadoAActivos && decide (e.subgrupo ∈ [1, 2, 3, 4, 5, 6, 8, 10, 11, 14, 15, 16])
      && !(decide (e.subgrupo = 2) && decide (e.item ∈ [5, 21, 48, 49]))
  else decide (e.grupo ∈ [75, 77, 84, 88])

/-- Condiciones para que un programa de seguridad cuente (Art. 198.2). -/
structure ProgramaDeSeguridad where
  monto : Nat
  enSusCompetencias : Bool
  enPlanificacionYPresupuesto : Bool
  indicadoresVerificables : Bool
  /-- Parte de `monto` que va a funcionamiento administrativo ordinario,
  remuneraciones del personal permanente o transferencias para gasto corriente de
  otras instituciones. -/
  gastoCorriente : Nat
  deriving DecidableEq, Repr

/-- Art. 198.2: los GAD provinciales y municipales también pueden computar los
programas de prevención de la violencia y seguridad ciudadana, "siempre que dichos
programas y proyectos se enmarquen en sus competencias constitucionales y legales,
estén contemplados en sus instrumentos de planificación y presupuestos
institucionales, y cuenten con objetivos, productos e indicadores de cumplimiento
verificables." "no podrán computar los gastos ordinarios de funcionamiento
administrativo, las remuneraciones del personal permanente ni las transferencias
destinadas al financiamiento de gastos corrientes de otras instituciones
públicas." Se descuentan esos gastos, no el programa que los contiene. -/
def ProgramaDeSeguridad.montoComputable (p : ProgramaDeSeguridad) : Nat :=
  if p.enSusCompetencias && p.enPlanificacionYPresupuesto && p.indicadoresVerificables then
    p.monto - p.gastoCorriente
  else 0

/-- De un programa de 100 con 20 en sueldos permanentes cuentan 80. -/
example : ProgramaDeSeguridad.montoComputable ⟨100, true, true, true, 20⟩ = 80 := by decide

/-- Gasto que cuenta para la regla del 70 %. Los programas de seguridad van aparte
y no se repiten en la lista de egresos. -/
def gastoComputable (egresos : List Egreso) (seguridad : List ProgramaDeSeguridad) : Nat :=
  ((egresos.filter esComputable).map (·.monto)).sum
    + (seguridad.map (·.montoComputable)).sum

/-- Todo lo que el Art. 198.2 deja contar es egreso no financiero del Art. 198.1:
los dos artículos no se contradicen. -/
theorem computable_no_esta_excluido (e : Egreso) (h : esComputable e = true) :
    grupoExcluido e.grupo = false := by
  unfold esComputable at h
  split at h
  · rename_i hg
    rw [hg]; decide
  · simp only [decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> rw [h] <;> decide

/-- La reforma nunca empeora la situación de un GAD: con programas de seguridad, el
gasto computable solo puede subir. -/
theorem seguridad_solo_suma (es : List Egreso) (ps : List ProgramaDeSeguridad) :
    gastoComputable es [] ≤ gastoComputable es ps := by
  simp [gastoComputable]

/-- Un municipio con 45 en personal, 65 en obra pública y 0 en seguridad no llega
al 70 % que rige desde 2028; si además gasta 40 en un programa de seguridad que cumple las
condiciones, sí. El programa entra como egreso del grupo 73. -/
example :
    let obra : Egreso := ⟨75, 1, 1, 65, true⟩
    let programa : ProgramaDeSeguridad := ⟨40, true, true, true, 0⟩
    cumpleReglaAsignacionMinima 2028 [(51, 45), (75, 65)] (gastoComputable [obra] []) = false ∧
      cumpleReglaAsignacionMinima 2028 [(51, 45), (75, 65), (73, 40)]
        (gastoComputable [obra] [programa]) = true := by decide

/-- Destino de un recurso (Art. 219). -/
inductive DestinoDelRecurso where
  | educacion
  | salud
  | seguridad
  | proteccionAmbiental
  | otroSocial
  | noSocial
  deriving DecidableEq, Repr

/-- Art. 219: "Los recursos destinados a educación, salud, seguridad, protección
ambiental y otros de carácter social serán considerados como gastos de inversión."
-/
def esInversionSocial : DestinoDelRecurso → Bool
  | .noSocial => false
  | _ => true

/-- "Gasto de inversión" no significa lo mismo en los dos artículos: el sueldo de
un guardia es inversión social (Art. 219) y no cuenta para el 70 % (Art. 198.2). -/
example : esInversionSocial .seguridad = true ∧
    ProgramaDeSeguridad.montoComputable ⟨100, true, true, true, 100⟩ = 0 := by decide

/-! ## Arts. 278.1 y 278.2: contratación -/

/-- Art. 278.1: los GAD garantizarán "que al menos el ochenta por ciento (80 %) de
los servicios contratados y de la mano de obra empleada provenga de la respectiva
circunscripción territorial, salvo que exista una justificación técnica motivada".
El porcentaje se mide por separado en los servicios y en la mano de obra (I-739).
-/
def cumpleContratacionLocal (serviciosLocales servicios trabajadoresLocales trabajadores : Nat)
    (justificacionTecnica : Bool) : Bool :=
  justificacionTecnica || (decide (80 * servicios ≤ 100 * serviciosLocales)
    && decide (80 * trabajadores ≤ 100 * trabajadoresLocales))

/-- Con cuatro trabajadores o menos, el 80 % exige que todos sean locales. -/
theorem cuadrilla_pequena_toda_local (locales total : Nat) (hle : locales ≤ total)
    (ht : total ≤ 4) (h : cumpleContratacionLocal 0 0 locales total false = true) :
    locales = total := by
  simp only [cumpleContratacionLocal, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

example : cumpleContratacionLocal 8 10 4 5 false = true := by decide
example : cumpleContratacionLocal 10 10 3 4 false = false := by decide

/-- Pedido de una consultoría (Art. 278.2). -/
structure PedidoDeConsultoria where
  necesidadEspecializada : Bool
  /-- El personal, los conocimientos o los equipos propios alcanzan. -/
  capacidadPropia : Bool
  /-- Certificación de talento humano de que no hay personal permanente. -/
  certificaTalentoHumano : Bool
  requiereEquipos : Bool
  /-- Certificación de las unidades técnicas sobre los equipos. -/
  certificanUnidadesTecnicas : Bool
  /-- Actividad administrativa ordinaria, informe recurrente o función permanente. -/
  actividadOrdinaria : Bool
  /-- El informe de necesidad justifica técnicamente por qué no bastan las
  capacidades propias. -/
  informeJustificado : Bool
  deriving DecidableEq, Repr

/-- Art. 278.2: se contratan consultorías "únicamente cuando estos respondan a
necesidades técnicas, científicas, tecnológicas o profesionales especializadas que
no puedan ser atendidas adecuadamente con el talento humano, los conocimientos, los
equipos o los recursos tecnológicos disponibles en la institución." "No podrán
contratarse consultorías para la ejecución de actividades administrativas
ordinarias, elaboración de informes recurrentes, cumplimiento de funciones
permanentes de las dependencias institucionales". La certificación de las unidades
técnicas se pide "cuando se trate de equipos o recursos tecnológicos." En el informe
de necesidad, la entidad "deberá justificar técnicamente las razones por las cuales no
es posible satisfacer la contratación mediante las capacidades institucionales
existentes." -/
def consultoriaPermitida (p : PedidoDeConsultoria) : Bool :=
  p.necesidadEspecializada && !p.capacidadPropia && p.certificaTalentoHumano
    && (!p.requiereEquipos || p.certificanUnidadesTecnicas) && !p.actividadOrdinaria
    && p.informeJustificado

/-- Un informe recurrente no se terceriza aunque falte personal. -/
theorem lo_ordinario_no_se_contrata (p : PedidoDeConsultoria) (h : p.actividadOrdinaria = true) :
    consultoriaPermitida p = false := by
  simp [consultoriaPermitida, h]

/-! ## Arts. 363 y 363.1: servicios electrónicos y permisos -/

/-- Servicios electrónicos que el Art. 363 exige como mínimo, letras a) a e). -/
inductive ServicioElectronico where
  | peticiones
  | tramites
  | denuncias
  | pagos
  | informacion
  deriving DecidableEq, Repr

/-- Art. 363: "deberán implementar y mantener operativos, directamente o mediante
plataformas tecnológicas compartidas o consorciadas, al menos los siguientes
servicios", y todo "sin perjuicio de mantener activos los canales de atención
presencial". -/
def cumpleServiciosElectronicos (operativos : List ServicioElectronico)
    (atencionPresencial : Bool) : Bool :=
  atencionPresencial &&
    [.peticiones, .tramites, .denuncias, .pagos, .informacion].all (operativos.contains ·)

/-- Art. 363: "Ninguna entidad podrá exigir la presentación física de documentos o
requisitos que hayan sido recibidos válidamente por medios electrónicos, salvo
disposición legal expresa." -/
def puedeExigirElPapel (recibidoEnElectronico leyLoExige : Bool) : Bool :=
  !recibidoEnElectronico || leyLoExige

/-- Cerrar las ventanillas físicas incumple, aunque el portal esté completo. -/
example : cumpleServiciosElectronicos [.peticiones, .tramites, .denuncias, .pagos, .informacion]
    false = false := by decide
example : cumpleServiciosElectronicos [.pagos, .informacion] true = false := by decide

/-- Art. 363.1: "Las solicitudes deberán resolverse y notificarse dentro del
término máximo de treinta (30) días, contado a partir de la fecha de recepción de
la solicitud por la unidad administrativa competente". -/
def terminoParaResolverPermiso : Nat := 30

/-- Art. 363.1: "El incumplimiento de este término producirá los efectos jurídicos
del silencio administrativo positivo establecidos en el Código Orgánico
Administrativo". Pero "En ningún caso la aplicación del silencio administrativo
positivo permitirá la ubicación de infraestructura en zonas declaradas de riesgo no
mitigable, áreas protegidas, bienes pertenecientes al patrimonio cultural o áreas
en las que se contravenga la normativa ambiental nacional o los planes de uso y
gestión del suelo (PUGS)."

`recepcion` y `hoy` son días numerados; `notificada`, el de la notificación, si la
hubo; notificar el mismo día de la recepción es responder a tiempo. El día de hoy ya
no está dentro del término. -/
def permisoPorSilencio (cal : COGEP.Calendario) (recepcion hoy : Nat) (notificada : Option Nat)
    (zonaProhibida : Bool) : Bool :=
  !zonaProhibida && decide (recepcion < hoy)
    && !COGEP.enTermino cal terminoParaResolverPermiso recepcion hoy
    && match notificada with
       | none => true
       | some n => decide (recepcion < n)
           && !COGEP.enTermino cal terminoParaResolverPermiso recepcion n

/-- Responder el mismo día impide el silencio. -/
example : permisoPorSilencio (COGEP.semanaHabil []) 0 60 (some 0) false = false := by decide

/-- En una zona prohibida el silencio no autoriza nada, por más que pase el tiempo.
-/
theorem silencio_no_vale_en_zona_prohibida (cal : COGEP.Calendario) (r h : Nat)
    (n : Option Nat) : permisoPorSilencio cal r h n true = false := by
  simp [permisoPorSilencio]

/-- Una respuesta notificada en el término, aunque sea negativa, impide el silencio.
-/
theorem responder_a_tiempo_impide_el_silencio (cal : COGEP.Calendario) (r h n : Nat)
    (z : Bool) (ht : COGEP.enTermino cal terminoParaResolverPermiso r n = true) :
    permisoPorSilencio cal r h (some n) z = false := by
  simp [permisoPorSilencio, ht]

/-! ## Art. 445: venta directa -/

/-- Quién pide comprar sin subasta (Art. 445). -/
inductive Comprador where
  /-- Arrendatario; dice si cumplió estrictamente el contrato. -/
  | arrendatario (cumplioElContrato : Bool)
  /-- Posesionario de buena fe de un asentamiento de hecho y consolidado de interés
  social, con sus años de ocupación. -/
  | posesionario (buenaFeEnAsentamientoConsolidado ocupacionPacificaYPublica : Bool)
      (aniosDeOcupacion : Nat)
  | otro
  deriving DecidableEq, Repr

/-- Art. 445: se vende sin subasta a "las personas arrendatarias que hayan cumplido
estrictamente con las cláusulas de los respectivos contratos" y a quienes
"acrediten una ocupación pacífica, pública e ininterrumpida por un plazo mínimo de
cinco (5) años previos a la solicitud". -/
def beneficiarioDeVentaDirecta : Comprador → Bool
  | .arrendatario cumplio => cumplio
  | .posesionario buenaFe pacifica anios => buenaFe && pacifica && decide (5 ≤ anios)
  | .otro => false

/-- Vínculo del comprador con una autoridad o servidor del mismo GAD. `none` si no
hay ninguno; `some none` si el comprador es la autoridad o el servidor. -/
abbrev VinculoConElGAD := Option (Option LOSEP.Vinculo)

/-- Art. 445: "Tampoco podrán beneficiarse de la venta directa las autoridades,
concejalas, concejales o servidores públicos del respectivo gobierno autónomo
descentralizado, ni sus cónyuges, convivientes en unión de hecho o parientes dentro
del cuarto grado de consanguinidad o segundo de afinidad, bajo sanción de nulidad
absoluta". Son los vínculos del nepotismo en la LOSEP (Art. 6). -/
def compradorInhabil : VinculoConElGAD → Bool
  | none => false
  | some none => true
  | some (some v) => LOSEP.vinculoDeNepotismo v

/-- Art. 445: "Se prohíbe de forma expresa la venta directa o adjudicación de
inmuebles ubicados en zonas de riesgo no mitigable, áreas protegidas, reservas
naturales, zonas de recarga hídrica, franjas de protección de ríos y quebradas, o
predios destinados según los instrumentos de planificación a equipamiento
comunitario, servicios públicos, áreas verdes y bienes del patrimonio cultural." -/
def ventaDirectaValida (c : Comprador) (vinculo : VinculoConElGAD)
    (predioProhibido informesPrevios : Bool) : Bool :=
  beneficiarioDeVentaDirecta c && !compradorInhabil vinculo && !predioProhibido
    && informesPrevios

/-- Un primo hermano de un concejal no puede comprar aunque lleve veinte años en el
terreno; el hijo de ese primo, sí. -/
example : ventaDirectaValida (.posesionario true true 20) (some (some (.consanguinidad 4)))
      false true = false ∧
    ventaDirectaValida (.posesionario true true 20) (some (some (.consanguinidad 5)))
      false true = true := by decide
example : ventaDirectaValida (.posesionario true true 4) none false true = false := by decide

/-! ## Art. 498: estímulos tributarios -/

/-- Art. 498: "podrán establecer estímulos tributarios de hasta el cincuenta por
ciento (50%) del valor de los tributos de los que sean sujetos pasivos,
establecidos en este Código." Con "una evaluación previa de costo-beneficio y de
impacto fiscal favorable", "por un plazo máximo de hasta diez (10) años
improrrogables." -/
def estimuloValido (tributo estimulo anios : Nat) (evaluacionFavorable : Bool) : Bool :=
  decide (100 * estimulo ≤ 50 * tributo) && decide (anios ≤ 10) && evaluacionFavorable

/-- Art. 498: si el beneficiario incumple "total o parcialmente las metas de
inversión, plazos o condiciones de cobertura", la administración "exigirá la
restitución inmediata del cien por ciento (100%) de los valores exonerados o
deducidos, con los respectivos intereses de mora y recargos legalmente aplicables."
-/
def restitucion (exonerado interesesYRecargos : Nat) (incumplio : Bool) : Nat :=
  if incumplio then exonerado + interesesYRecargos else 0

/-- Art. 498: en la Amazonía y en la frontera los estímulos llegan también a quienes
"mantengan las actividades señaladas o realicen incrementos de capital superiores al
treinta por ciento (30%) sobre el mismo." -/
def beneficiarioEnAmazoniaOFrontera (mantieneLaActividad : Bool)
    (capital incremento : Nat) : Bool :=
  mantieneLaActividad || decide (30 * capital < 100 * incremento)

/-- Con un estímulo válido el contribuyente paga siempre al menos la mitad. -/
theorem se_paga_al_menos_la_mitad (t e a : Nat) (f : Bool) (h : estimuloValido t e a f = true) :
    t ≤ 2 * (t - e) := by
  simp only [estimuloValido, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Incumplir una sola meta al final cuesta todo lo exonerado: no se descuenta lo
que sí se cumplió. -/
theorem incumplir_devuelve_todo (e i : Nat) : e ≤ restitucion e i true := by
  simp [restitucion]

example : estimuloValido (usd 1000) (usd 500) 10 true = true := by decide
example : estimuloValido (usd 1000) (usd 500) 11 true = false := by decide
example : beneficiarioEnAmazoniaOFrontera false 100000 30000 = false := by decide

/-! ## Arts. 569 y 592.1: contribución especial de mejoras -/

/-- Art. 569: "La determinación, liquidación, emisión y notificación de los títulos
de crédito por concepto de contribución especial de mejoras se efectuarán de forma
obligatoria dentro del plazo máximo de doce (12) meses contados a partir de la fecha
de suscripción del acta de recepción definitiva de la obra pública". Art. 592.1:
"dentro del plazo máximo de doce (12) meses contados desde la recepción definitiva
de la obra, o desde la terminación de los tramos o partes susceptibles de cobro
independiente". Meses desde la recepción; el mes empezado cuenta como mes entero, así
que doce meses y un día son trece. -/
def determinacionDeMejorasATiempo (mesesDesdeLaRecepcion : Nat) : Bool :=
  decide (mesesDesdeLaRecepcion ≤ 12)

/-- Consecuencias de determinar la contribución en un mes dado. -/
structure EfectoDelRetraso where
  responsabilidadDelServidor : Bool
  contribucionExigible : Bool
  deriving DecidableEq, Repr

/-- Art. 592.1: el incumplimiento injustificado da lugar a responsabilidades de los
servidores, "sin que por sí solo produzca la caducidad de la facultad determinadora,
la cual se regirá por las disposiciones del Código Tributario." Art. 569: "La
facultad determinadora de la administración tributaria municipal se regirá por los
plazos de caducidad previstos en el Código Tributario." `caducada` es esa caducidad,
que decide el Art. 94 del Código Tributario. `meses` cuenta el mes empezado como mes
entero. -/
def efectoDelRetraso (meses : Nat) (justificado caducada : Bool) : EfectoDelRetraso where
  responsabilidadDelServidor := !determinacionDeMejorasATiempo meses && !justificado
  contribucionExigible := !caducada

/-- El retraso lo paga el funcionario, no el fisco: el vecino debe la contribución
aunque se la notifiquen después de los doce meses. -/
theorem el_vecino_sigue_debiendo (meses : Nat) (j : Bool) :
    (efectoDelRetraso meses j false).contribucionExigible = true := rfl

example : efectoDelRetraso 13 false false = ⟨true, true⟩ := by decide
example : efectoDelRetraso 12 false false = ⟨false, true⟩ := by decide

end LeyesEcuador.COOTAD
