import LeyesEcuador.COGEP.Recursos
import LeyesEcuador.CodigoCivil.Personas

/-!
# Competencia, citación, homologación, prueba, contencioso y ejecución (COGEP, Arts. 14, 55, 55.1, 56, 59, 68.1, 96, 105, 117, 175, 191, 196, 204, 225, 273, 283, 306, 317, 324, 332, 343, 344, 371, 380, 383, 385, 386, 392, 406 y 434)

Autor: Daniel Sánchez

Términos, conteos y porcentajes sueltos del Código: el conflicto de competencia, las boletas y
publicaciones de la citación, la homologación de sentencias extranjeras, la prueba testimonial,
documental y pericial, la casación, el recurso de hecho, el tiempo para demandar en lo contencioso
tributario y administrativo, la consignación y la caución que suspenden la ejecución, la pensión
provisional en el divorcio y la ejecución de sentencias.

Todos los términos corren en días hábiles (Art. 73) y se cuentan con `enTermino` de
`Terminos.lean`. Los plazos de años del Art. 306 corren en el calendario (I-604).
-/

namespace LeyesEcuador.COGEP

/-! ## Art. 14: conflicto de competencia -/

/-- Art. 14: "La o el juzgador requerido contestará cediendo o contradiciendo en forma motivada en
el término de tres días, contados desde que recibió el oficio." -/
def terminoParaContestarLaInhibicion : Nat := 3

/-- Art. 14: "La resolución del conflicto de competencia, en ningún caso deberá superar el término
de diez días." -/
def terminoMaximoParaResolverElConflicto : Nat := 10

/-- Art. 14A, entre órganos administrativos: "para que en el término de hasta tres días la entidad
notificada presente sus argumentos" y el tribunal "resolverá en mérito de los autos en hasta diez
días de recibidos los argumentos de la entidad notificada." Días hábiles, como máximo, desde la
remisión hasta la resolución. -/
def maximoConflictoAdministrativo : Nat := 3 + 10

/-- El conflicto entre juzgadores se contesta y se resuelve en el mismo número de días hábiles que
el conflicto entre órganos administrativos. -/
theorem conflictos_igual_de_largos :
    terminoParaContestarLaInhibicion + terminoMaximoParaResolverElConflicto =
      maximoConflictoAdministrativo := rfl

/-! ## Arts. 55, 56 y 59: citación -/

/-- `dias` son días distintos y seguidos del calendario: cada uno es el siguiente del anterior
(I-619). -/
def diasSeguidos : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: r => decide (b = a + 1) && diasSeguidos (b :: r)

/-- Art. 55: "se le citará por medio de tres boletas que se entregarán en días distintos y
seguidos". Y para la citación por boletas electrónicas: "La citación telemática se realizará con
el envío de tres boletas de citación al demandado, en tres días distintos y seguidos". -/
def citacionPorBoletasValida (dias : List Nat) : Bool :=
  decide (dias.length = 3) && diasSeguidos dias

example : citacionPorBoletasValida [10, 11, 12] = true ∧
    citacionPorBoletasValida [10, 12, 13] = false ∧ citacionPorBoletasValida [10, 11] = false := by
  decide

/-- Un mensaje radial: día y hora de la transmisión. -/
structure MensajeRadial where
  dia : Nat
  hora : Nat
  deriving Repr, DecidableEq

/-- Art. 56, numeral 2: "Mensajes que se transmitirán en tres fechas distintas, por lo menos tres
veces al día, en una radiodifusora de la localidad, en un horario de seis a veintidós horas". Los
mensajes fuera del horario no cuentan. -/
def mensajesRadialesValidos (fechas : List Nat) (mensajes : List MensajeRadial) : Bool :=
  decide (fechas.eraseDups.length = 3) && decide (fechas.length = 3) &&
    fechas.all fun d =>
      decide (3 ≤ (mensajes.filter fun m => m.dia == d && 6 ≤ m.hora && m.hora ≤ 22).length)

example : mensajesRadialesValidos [1, 3, 5]
    ([1, 3, 5].flatMap fun d => [⟨d, 7⟩, ⟨d, 12⟩, ⟨d, 20⟩]) = true ∧
    mensajesRadialesValidos [1, 3, 5]
      ([1, 3, 5].flatMap fun d => [⟨d, 7⟩, ⟨d, 12⟩, ⟨d, 23⟩]) = false := by decide

/-- Art. 56, numeral 1: "Publicaciones que se realizarán en tres fechas distintas". -/
def publicacionesValidas (fechas : List Nat) : Bool :=
  decide (fechas.length = 3) && decide (fechas.eraseDups.length = 3)

/-- Art. 56: "Transcurridos veinte días desde la última publicación o transmisión del mensaje radial
comenzará el término para contestar la demanda." Los veinte días son hábiles (I-620). La
contestación del día `acto` está dentro del término de `diasParaContestar` días, que empieza
cuando se cumplen esos veinte días. -/
def contestacionTrasCitacionPorPrensa (cal : Calendario) (diasParaContestar ultima acto : Nat) :
    Bool :=
  enTermino cal (20 + diasParaContestar) ultima acto

/-- Un término más largo cubre al de veinte días de espera: nada contestado dentro de los veinte
días queda fuera de tiempo. -/
theorem espera_dentro_del_termino (cal : Calendario) {d u a : Nat}
    (h : enTermino cal 20 u a = true) : contestacionTrasCitacionPorPrensa cal d u a = true :=
  enTermino_mono_dias cal (by omega) h

/-- Art. 59: la citación a una comunidad no organizada como persona jurídica se hace "a tres
miembros de la comunidad que sean reconocidos como sus dirigentes y por carteles que se fijarán en los
lugares más frecuentados". Además, "se entregará copias en
el idioma de la comunidad". -/
def citacionAComunidadValida (dirigentesCitados : Nat) (cartelesFijados copiasEnSuIdioma : Bool) :
    Bool :=
  decide (3 ≤ dirigentesCitados) && cartelesFijados && copiasEnSuIdioma

example : citacionAComunidadValida 3 true true = true ∧
    citacionAComunidadValida 2 true true = false ∧ citacionAComunidadValida 3 false true = false ∧
    citacionAComunidadValida 3 true false = false := by decide

/-! ## Art. 96: sentencia de expropiación -/

/-- Art. 96, numeral 5: "La orden de expropiación total, en el caso de que quede para el dueño una
parte inferior al 15% de la propiedad, por extensión o precio." Basta que el resto quede por debajo
del 15 % en una de las dos medidas; se compara sin redondear (I-622). -/
def expropiacionTotal (extensionTotal extensionRestante precioTotal precioRestante : Nat) : Bool :=
  decide (extensionRestante * 100 < 15 * extensionTotal) ||
    decide (precioRestante * 100 < 15 * precioTotal)

example : expropiacionTotal 1000 140 50000 20000 = true ∧
    expropiacionTotal 1000 150 50000 7500 = false := by decide

/-- Art. 96, numeral 2: "Si se trata de la expropiación total del predio y el precio es inferior al
monto de lo adeudado, se ordenará pagar todo el precio al acreedor, dejando a salvo su derecho para
el cobro del saldo pendiente." Parte del precio que va al acreedor y saldo que puede cobrar
después, en la expropiación total. -/
def pagoAlAcreedorEnExpropiacionTotal (precio deuda : Nat) : Nat × Nat :=
  (min precio deuda, deuda - precio)

/-- Lo que recibe el acreedor más su saldo pendiente es su crédito. -/
theorem acreedor_conserva_su_credito (p d : Nat) :
    (pagoAlAcreedorEnExpropiacionTotal p d).1 + (pagoAlAcreedorEnExpropiacionTotal p d).2 = d := by
  simp only [pagoAlAcreedorEnExpropiacionTotal, Nat.min_def]
  split <;> omega

/-! ## Art. 105: homologación -/

/-- Art. 105: la persona citada "tendrá el término de cinco días para presentar y probar su
oposición a la homologación." -/
def terminoOposicionHomologacion : Nat := 5

/-- Art. 105: "La o el juzgador resolverá en el término de treinta días contados desde la fecha en
que se citó." -/
def terminoResolverHomologacion : Nat := 30

/-- Art. 105: "La audiencia deberá ser convocada dentro del término máximo de veinte días contados
desde que se presentó la oposición." -/
def terminoConvocarAudienciaHomologacion : Nat := 20

/-- La oposición presentada el último día deja tiempo para convocar la audiencia antes de que
venzan los treinta días para resolver. -/
theorem oposicion_cabe_en_el_termino :
    terminoOposicionHomologacion + terminoConvocarAudienciaHomologacion <
      terminoResolverHomologacion := by decide

/-! ## Arts. 191, 196, 204 y 225: prueba -/

/-- Art. 191: "La o el testigo será notificado, mediante boleta, con tres días de anticipación a la
diligencia." `notificacion` y `diligencia` son días; la notificación vale si entre ellas hay al
menos tres días hábiles antes de la diligencia. -/
def testigoNotificadoATiempo (cal : Calendario) (notificacion diligencia : Nat) : Bool :=
  decide (3 ≤ habilesTranscurridos cal notificacion (diligencia - 1 - notificacion)) &&
    decide (notificacion < diligencia)

/-- Notificado un lunes (día 0), el testigo puede declarar el viernes (día 4): martes, miércoles y
jueves son los tres días de anticipación. El jueves (día 3) es muy pronto. -/
example : testigoNotificadoATiempo (semanaHabil []) 0 4 = true ∧
    testigoNotificadoATiempo (semanaHabil []) 0 3 = false := by decide

/-- Art. 196, numeral 4: ejecutada la sentencia, a las partes se les comunica que deben retirar los
documentos, "advirtiendo que en caso de no hacerlo en el término de treinta días, estos serán
destruidos." -/
def terminoParaRetirarDocumentos : Nat := 30

/-- Art. 204: la prueba documental de gran volumen debe ponerse a disposición de la otra parte
"quince días antes de la audiencia de juicio en los procedimientos ordinarios y diez días antes de
la audiencia única en los demás procedimientos. En materia de niñez y adolescencia el término será
de cinco días." -/
def anticipacionPruebaDeGranVolumen (ordinario : Bool) : Materia → Nat
  | .ninez => 5
  | .general => if ordinario then 15 else 10

example : anticipacionPruebaDeGranVolumen true .general = 15 ∧
    anticipacionPruebaDeGranVolumen false .general = 10 ∧
    anticipacionPruebaDeGranVolumen true .ninez = 5 := by decide

/-- Art. 225: "El informe pericial será notificado a las partes con el término de por lo menos diez
días antes de la audiencia, término que podrá ser ampliado a criterio de la o del juzgador". -/
def anticipacionMinimaInformePericial : Nat := 10

/-- La anticipación que fija el juzgador vale si no baja de diez días. -/
def anticipacionPericialValida (dias : Nat) : Bool := decide (anticipacionMinimaInformePericial ≤ dias)

example : anticipacionPericialValida 10 = true ∧ anticipacionPericialValida 9 = false := by decide

/-! ## Arts. 273 y 283: casación y recurso de hecho -/

/-- Art. 273, numeral 1: casada la sentencia por una norma procesal, la Corte Nacional "dispondrá
remitir el proceso, dentro del término máximo de treinta días" al órgano que debe conocerlo. -/
def terminoParaRemitirTrasCasacion : Nat := 30

/-- Art. 283: "Si se admite el recurso de hecho, deberá tramitarse la apelación y se dará traslado
a la otra parte en el término previsto en el artículo 258." -/
def terminoTrasladoRecursoDeHecho : Materia → Nat := terminoParaContestarLaApelacion

example : terminoTrasladoRecursoDeHecho .general = 10 ∧ terminoTrasladoRecursoDeHecho .ninez = 5 := by
  decide

/-! ## Art. 306: oportunidad para demandar en lo contencioso -/

/-- Acciones del Art. 306. -/
inductive AccionContenciosa where
  /-- Numeral 1: acción subjetiva o de plena jurisdicción. -/
  | subjetiva
  /-- Numeral 2: acción objetiva o de anulación por exceso de poder. -/
  | objetiva
  /-- Numeral 3: materia contractual y otras de los tribunales contencioso administrativos. -/
  | contractual
  /-- Numeral 4: acción de lesividad. -/
  | lesividad
  /-- Numeral 5: acciones contencioso tributarias de impugnación u otras. -/
  | tributaria
  /-- Numeral 5, inciso agregado en 2026: la acción del Art. 320, numeral 2. -/
  | tributariaContraActoGeneral
  /-- Numeral 6: pago indebido, pago en exceso o devolución de lo debidamente pagado. -/
  | pagoIndebido
  deriving Repr, DecidableEq

/-- Tiempo para demandar: término en días hábiles o plazo en años de calendario. -/
inductive TiempoParaDemandar where
  | termino (dias : Nat)
  | plazo (anios : Nat)
  deriving Repr, DecidableEq

/-- Art. 306, numeral 1: "el término para proponer la demanda será de noventa días, contados a
partir del día siguiente a la fecha en que se notificó el acto impugnado." Numeral 2: "el plazo
para proponer la demanda será de tres años, a partir del día siguiente a la fecha de expedición del
acto impugnado." Numeral 3: "se podrá proponer la demanda dentro del plazo de cinco años." Numeral
4: "La acción de lesividad podrá interponerse en el término de noventa días". Numeral 5: "el
término para demandar será de sesenta días a partir del día siguiente al que se notificó con el
acto administrativo tributario". Numeral 6: "se propondrán en el plazo de tres años desde que se
produjo el pago o desde la determinación".

Inciso agregado al numeral 5 por el R.O.-9S. 392 (19-X-2026): "En el caso de la acción prevista en
el artículo 320 numeral 2 del Código Orgánico General de Procesos, el tiempo para presentar la
demanda es de tres (3) años contados desde su expedición o publicación, según corresponda." -/
def tiempoParaDemandar : AccionContenciosa → TiempoParaDemandar
  | .subjetiva => .termino 90
  | .objetiva => .plazo 3
  | .contractual => .plazo 5
  | .lesividad => .termino 90
  | .tributaria => .termino 60
  | .tributariaContraActoGeneral => .plazo 3
  | .pagoIndebido => .plazo 3

/-- La demanda contra un acto tributario tiene un término más corto que la acción subjetiva
contencioso administrativa. -/
theorem tributaria_mas_corta :
    tiempoParaDemandar .tributaria = .termino 60 ∧ tiempoParaDemandar .subjetiva = .termino 90 ∧
      60 < 90 := by decide

/-- Demanda subjetiva propuesta el día `acto` contra un acto notificado el día `notificacion`. -/
def demandaSubjetivaOportuna (cal : Calendario) (notificacion acto : Nat) : Bool :=
  enTermino cal 90 notificacion acto

/-! ## Arts. 317 y 324: consignación y caución -/

/-- Diez por ciento de un monto, redondeado hacia arriba al centavo: es un mínimo (I-621). -/
def diezPorCientoMinimo (monto : Centavos) : Centavos := (monto * 10 + 99) / 100

/-- Nunca queda por debajo del diez por ciento exacto. -/
theorem diez_por_ciento_no_baja (m : Nat) : m * 10 ≤ diezPorCientoMinimo m * 100 := by
  simp only [diezPorCientoMinimo]
  omega

/-- Art. 317: "Para que el trámite de las excepciones suspenda la ejecución coactiva, será necesaria
la consignación del diez por ciento de la cantidad a la que asciende la deuda, sus intereses y
costas". -/
def excepcionesSuspendenLaCoactiva (deuda intereses costas consignado : Centavos) : Bool :=
  decide (diezPorCientoMinimo (deuda + intereses + costas) ≤ consignado)

example : excepcionesSuspendenLaCoactiva (usd 10000) (usd 800) (usd 200) (usd 1100) = true ∧
    excepcionesSuspendenLaCoactiva (usd 10000) (usd 800) (usd 200) (usd 1000) = false := by decide

/-- Art. 317: si el procedimiento de excepciones "se suspendieren por treinta días o el actor no
presenta ningún escrito o petición durante ese término, antes de la sentencia", termina "a favor de
la institución acreedora". -/
def excepcionesTerminanPorInactividad (diasSinActuar : Nat) : Bool := decide (30 ≤ diasSinActuar)

/-- Art. 324: "Para que se haga efectiva la suspensión, el tribunal ordenará al actor rendir caución
del 10% de la obligación". -/
def caucionSuficiente (obligacion caucion : Centavos) : Bool :=
  decide (diezPorCientoMinimo obligacion ≤ caucion)

/-- Art. 324: el juzgador "dispondrá que se rinda la caución en el término de veinticinco días";
si no se rinde, el acto impugnado sigue produciendo efectos. -/
def terminoParaRendirCaucion : Nat := 25

/-- El acto impugnado se suspende si la caución suficiente se rinde dentro del término. -/
def actoImpugnadoSuspendido (cal : Calendario) (obligacion caucion : Centavos)
    (calificacion rendicion : Nat) : Bool :=
  caucionSuficiente obligacion caucion && enTermino cal terminoParaRendirCaucion calificacion rendicion

/-- La consignación del Art. 317 y la caución del Art. 324 piden el mismo porcentaje. -/
theorem consignacion_y_caucion_iguales (m c : Nat) :
    excepcionesSuspendenLaCoactiva m 0 0 c = caucionSuficiente m c := by
  simp [excepcionesSuspendenLaCoactiva, caucionSuficiente]

/-! ## Art. 332: pensión provisional en el divorcio -/

/-- Art. 332, numeral 4: en el divorcio, "La o el juzgador, en todos los casos, deberá señalar la
pensión provisional de alimentos a favor de las hijas e hijos menores de veintiún años o con
discapacidad conforme con la ley." Edad en años cumplidos. -/
def pensionProvisionalObligatoria (edad : Nat) (conDiscapacidad : Bool) : Bool :=
  decide (edad < 21) || conDiscapacidad

example : pensionProvisionalObligatoria 20 false = true ∧
    pensionProvisionalObligatoria 21 false = false ∧ pensionProvisionalObligatoria 30 true = true := by
  decide

/-! ## Arts. 371 y 383: ejecución -/

/-- Art. 371: "Previamente la o el actor tendrá el término de cinco días para presentar los
comprobantes de respaldo de gastos conforme con las normas de costas previstas en este Código." -/
def terminoComprobantesDeGastos : Nat := 5

/-- Art. 383: "Las cuentas podrán ser impugnadas por las o los interesados dentro del término de
diez días desde la fecha en que hayan sido notificadas a las partes." -/
def terminoImpugnarCuentasDelDepositario : Nat := 10

/-- Impugnación de las cuentas notificadas el día `notificacion`. -/
def impugnacionDeCuentasOportuna (cal : Calendario) (notificacion acto : Nat) : Bool :=
  enTermino cal terminoImpugnarCuentasDelDepositario notificacion acto

/-! ## Arts. 55.1, 68.1 y 117: domicilio electrónico, herederos y documentos físicos -/

/-- Art. 55.1: a quien pactó un domicilio electrónico se lo cita por correo, y "La citación se
realizará conforme las reglas de la citación telemática previstas a continuación del numeral 3 del
tercer párrafo del artículo 55." -/
def citacionEnDomicilioElectronicoValida (dias : List Nat) : Bool := citacionPorBoletasValida dias

/-- Art. 68.1: "A los herederos conocidos se les notificará en persona o por una sola boleta. A los
herederos desconocidos o de quienes no se puede determinar su residencia, mediante una sola
publicación en la forma y con los efectos señalados en el artículo 56 de este Código." Boletas o
publicaciones que hacen falta, sean los herederos conocidos o no. -/
def avisosAHerederos : Nat := 1

/-- Para los herederos basta una publicación; para citar a un demandado desconocido hacen falta
tres (Art. 56). -/
theorem herederos_una_publicacion :
    publicacionesValidas (List.replicate avisosAHerederos 0) = false := by decide

/-- Art. 117: los documentos que no se pueden digitalizar "deberán ser presentados físicamente en
la unidad judicial a más tardar el día siguiente del envío de la petición electrónica." El día
siguiente es el siguiente día hábil (I-623); vale también entregarlos el mismo día. -/
def documentosFisicosATiempo (cal : Calendario) (envio entrega : Nat) : Bool :=
  decide (entrega = envio) || enTermino cal 1 envio entrega

/-- Petición enviada un viernes (día 4): los documentos pueden llegar el lunes (día 7), pero no el
martes (día 8). -/
example : documentosFisicosATiempo (semanaHabil []) 4 7 = true ∧
    documentosFisicosATiempo (semanaHabil []) 4 8 = false := by decide

/-! ## Art. 175: negativa a declarar -/

/-- Parentesco con el declarante: grado de consanguinidad o de afinidad. -/
inductive Parentesco where
  | consanguinidad (grado : Nat)
  | afinidad (grado : Nat)
  | conyugeOConviviente
  deriving Repr, DecidableEq

/-- Art. 175, numeral 1: el declarante puede negarse a responder la pregunta que "Pueda acarrearle
responsabilidad penal personal, a su cónyuge o conviviente en unión de hecho o a sus familiares
comprendidos" "dentro del cuarto grado de consanguinidad o segundo de afinidad". `none` es la
responsabilidad propia. La regla no vale para todas las preguntas: "excepto las que se refieran a
cuestiones de estado civil o de familia". -/
def puedeNegarseAResponder (sobreEstadoCivilOFamilia : Bool) (p : Option Parentesco) : Bool :=
  !sobreEstadoCivilOFamilia && match p with
    | none => true
    | some .conyugeOConviviente => true
    | some (.consanguinidad g) => decide (1 ≤ g) && decide (g ≤ 4)
    | some (.afinidad g) => decide (1 ≤ g) && decide (g ≤ 2)

example : puedeNegarseAResponder true none = false := by decide

/-- Un primo hermano (cuarto grado de consanguinidad) está protegido; un cuñado (segundo de
afinidad) también; el concuñado o el hijo de un primo, no. -/
example : puedeNegarseAResponder false (some (.consanguinidad 4)) = true ∧
    puedeNegarseAResponder false (some (.afinidad 2)) = true ∧
    puedeNegarseAResponder false (some (.afinidad 3)) = false ∧
    puedeNegarseAResponder false (some (.consanguinidad 5)) = false := by decide

/-! ## Arts. 343 y 344: inventario solemne -/

/-- Art. 343: si un heredero está bajo tutela o curaduría, el inventario se forma "con asistencia
de las personas que los representen, de la o del secretario del juzgado, de dos testigos y del
perito." -/
def testigosDelInventarioSolemne : Nat := 2

/-- Art. 344: para eximir del inventario solemne los bienes exiguos de un menor, el juzgador
"exigirá un apunte privado con las firmas del representante legal y de tres de los parientes más
cercanos que sean mayores de edad." Edades de los parientes que firman. -/
def apunteExoneraInventario (firmaElRepresentante : Bool) (edadesDeLosParientes : List Nat) : Bool :=
  firmaElRepresentante &&
    decide (3 ≤ (edadesDeLosParientes.filter CodigoCivil.esMayorDeEdad).length)

example : apunteExoneraInventario true [40, 35, 18] = true ∧
    apunteExoneraInventario true [40, 35, 17] = false := by decide

/-! ## Arts. 380, 385 y 386: embargo -/

/-- Art. 380: "Si el copartícipe rehusa del depósito dentro del tercer día de notificado, se
notificará a otro de los copartícipes." Días hábiles (I-623). -/
def terminoParaRehusarElDeposito : Nat := 3

/-- Art. 380: en la cuota de un cónyuge en la sociedad conyugal, "el otro cónyuge, si es mayor de
edad, se considerará depositario de dicha cuota y tendrá su administración." Si rehúsa o es menor,
se hace cargo el depositario judicial. `true` si el cónyuge queda como depositario. -/
def conyugeEsDepositario (edadDelConyuge : Nat) (rehusa : Bool) : Bool :=
  CodigoCivil.esMayorDeEdad edadDelConyuge && !rehusa

example : conyugeEsDepositario 30 false = true ∧ conyugeEsDepositario 17 false = false ∧
    conyugeEsDepositario 30 true = false := by decide

/-- Un embargo sobre un inmueble: si el acreedor es hipotecario y, si lo es, la fecha de
inscripción de su hipoteca. -/
structure EmbargoInmueble where
  hipoteca : Option Nat
  deriving Repr, DecidableEq

/-- Art. 385: "si un bien raíz es embargado por una o un acreedor no hipotecario, y luego ocurre que
una o un acreedor hipotecario obtiene, en otro proceso, la orden de embargo de tal inmueble, se
cancelará el primer embargo y se efectuará el segundo." Y: "Lo mismo ocurrirá si el primer embargo
se ha obtenido por una o un acreedor hipotecario y el segundo se pide por otro con hipoteca
anterior." `true` si el segundo embargo desplaza al primero. -/
def segundoEmbargoDesplaza (primero segundo : EmbargoInmueble) : Bool :=
  match primero.hipoteca, segundo.hipoteca with
  | none, some _ => true
  | some h₁, some h₂ => decide (h₂ < h₁)
  | _, none => false

/-- Un acreedor sin hipoteca nunca desplaza un embargo anterior. -/
theorem sin_hipoteca_no_desplaza (p : EmbargoInmueble) :
    segundoEmbargoDesplaza p ⟨none⟩ = false := by
  cases h : p.hipoteca <;> simp [segundoEmbargoDesplaza, h]

example : segundoEmbargoDesplaza ⟨none⟩ ⟨some 2010⟩ = true ∧
    segundoEmbargoDesplaza ⟨some 2015⟩ ⟨some 2010⟩ = true ∧
    segundoEmbargoDesplaza ⟨some 2010⟩ ⟨some 2015⟩ = false := by decide

/-- Origen de un embargo anterior sobre los mismos bienes. -/
inductive EmbargoAnterior where
  | alimentos
  | otroNoLaboral
  deriving Repr, DecidableEq

/-- Art. 386: para ejecutar el acta o el fallo de un conflicto colectivo, si los bienes ya están
embargados en un proceso no laboral, "excepto el de alimentos legales, se cancelará el embargo
anterior y se efectuará el ordenado en el acta o en el fallo laboral". -/
def embargoLaboralDesplaza : EmbargoAnterior → Bool
  | .alimentos => false
  | .otroNoLaboral => true

/-! ## Arts. 392, 406 y 434: audiencia de ejecución, remate y síndico -/

/-- Art. 392: frente a un tercero que ofrece comprar los bienes, "En todo caso la o el acreedor que
ha vencido no podrá oponerse si el precio ofrecido es mayor al monto de la obligación." -/
def acreedorPuedeOponerseALaVenta (precioOfrecido obligacion : Nat) : Bool :=
  decide (precioOfrecido ≤ obligacion)

example : acreedorPuedeOponerseALaVenta 10001 10000 = false ∧
    acreedorPuedeOponerseALaVenta 10000 10000 = true := by decide

/-- Art. 406: el remate es nulo "Si se verifica en día distinto del que sea señalado por la o el
juzgador." o "Si no se ha publicitado el remate en la forma ordenada por la o el juzgador." -/
def remateNulo (diaSenalado diaDelRemate : Nat) (publicitadoComoSeOrdeno : Bool) : Bool :=
  decide (diaDelRemate ≠ diaSenalado) || !publicitadoComoSeOrdeno

example : remateNulo 10 10 true = false ∧ remateNulo 10 11 true = true ∧
    remateNulo 10 10 false = true := by decide

/-- Art. 434: "Una vez notificado su nombramiento tendrá veinticuatro horas para aceptarlo o
excusarse." -/
def horasParaAceptarLaSindicatura : Nat := 24

end LeyesEcuador.COGEP
