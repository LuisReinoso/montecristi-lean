import LeyesEcuador.COIP.COIPCompetenciaDenuncia
import LeyesEcuador.COIP.COIPEvidenciasCooperacion
import LeyesEcuador.Constitucion.AdultosMayores

/-!
# Grabaciones, datos, allanamiento, agentes y testimonio (COIP, Arts. 462 a 513)

Autor: Daniel Sánchez

Qué actuaciones necesitan orden judicial y con qué condiciones valen: la exhumación (Art. 462), las
grabaciones y la correspondencia (Arts. 470 a 477), los datos digitales y la cooperación con
autoridades extranjeras (Arts. 477.2 a 477.10), el allanamiento (Arts. 480 y 482), el agente encubierto
y el cooperador (Arts. 483, 492 y 495), el testimonio (Arts. 504, 507 y 509) y la responsabilidad de
quien dirige un medio de comunicación (Art. 513).
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 462 a 477: exhumación, grabaciones y correspondencia -/

/-- Quién pide la exhumación. -/
inductive PideExhumacion where
  | fiscal
  | defensa
  | victima
  | otraPersona
  deriving Repr, DecidableEq

/-- Art. 462, numeral 1: "La o el fiscal, la o el defensor público o privado o la víctima podrán solicitar
la realización de una exhumación".

Art. 462, numeral 2: "La autorización judicial procederá solamente si por la naturaleza y circunstancias
de la infracción, la exhumación es indispensable para la investigación de una presunta infracción penal." -/
def exhumacionProcede (q : PideExhumacion) (indispensable : Bool) : Bool :=
  q != .otraPersona && indispensable

/-- De dónde sale una grabación. -/
inductive OrigenDeGrabacion where
  /-- Comunicación personal de terceros. -/
  | comunicacionDeTerceros (autorizada : Bool)
  /-- Registro espontáneo del hecho: cámaras de vigilancia, dispositivos de servidores de seguridad,
  particulares en lugares públicos, medios de comunicación. -/
  | registroEspontaneoDelHecho
  | divulgadaPorUnInterviniente
  deriving Repr, DecidableEq

/-- Art. 470: no se pueden grabar "las comunicaciones personales de terceros sin que ellos hayan conocido y
autorizado dicha grabación o registro, salvo los casos expresamente señalados en la ley."

Art. 471: "No requieren autorización judicial las grabaciones de audio, imágenes de video o fotografía
relacionadas a un hecho constitutivo de infracción, registradas de modo espontáneo al momento mismo de su
ejecución". -/
def grabacionLicita (o : OrigenDeGrabacion) (ordenJudicial : Bool) : Bool :=
  match o with
  | .comunicacionDeTerceros a => a || ordenJudicial
  | .registroEspontaneoDelHecho | .divulgadaPorUnInterviniente => true

/-- Art. 470: "La información obtenida ilegalmente carece de todo valor jurídico."

Art. 471: cuando la grabación la divulga uno de los intervinientes "se requerirá la preservación de la
integralidad del registro de datos para que la grabación tenga valor probatorio."

La integridad se pide a todas las grabaciones del Art. 471 (I-538). -/
def grabacionConValor (o : OrigenDeGrabacion) (ordenJudicial integra : Bool) : Bool :=
  grabacionLicita o ordenJudicial &&
    match o with
    | .comunicacionDeTerceros _ => true
    | _ => integra

/-- Una llamada ajena grabada sin permiso ni orden no vale; el video de una cámara de la calle vale sin
orden, si está completo. -/
example : grabacionConValor (.comunicacionDeTerceros false) false true = false ∧
    grabacionConValor .registroEspontaneoDelHecho false true = true ∧
    grabacionConValor .registroEspontaneoDelHecho false false = false := by decide

/-- La información del Art. 472. -/
inductive ClaseDeInformacion where
  /-- Art. 472, numeral 1: "Aquella que esté protegida expresamente con una cláusula de reserva
  previamente establecida en la ley." -/
  | conReservaLegal
  /-- Art. 472, numeral 2: los datos personales y las comunicaciones "cuya difusión no haya sido autorizada
  expresamente por su titular, por la ley o por la o el juzgador." -/
  | personal (difusionAutorizada : Bool)
  /-- Art. 472, numeral 3: "La información producida por la o el fiscal en el marco de una investigación
  previa". -/
  | investigacionPrevia
  /-- Art. 472, numeral 4: "La información acerca de niñas, niños y adolescentes que viole sus
  derechos". -/
  | deMenores (violaSusDerechos : Bool)
  /-- Art. 472, numeral 5: "La información calificada por los organismos que conforman el Sistema nacional
  de inteligencia." -/
  | deInteligencia
  | otra
  deriving Repr, DecidableEq

/-- Art. 472: "No podrá circular libremente la siguiente información". Lo que no está en los cinco
numerales no queda restringido por este artículo. -/
def circulaLibremente : ClaseDeInformacion → Bool
  | .personal a => a
  | .deMenores v => !v
  | .otra => true
  | _ => false

/-- Los requisitos para abrir la correspondencia. -/
structure AperturaCorrespondencia where
  ordenJudicial : Bool
  interesadoNotificado : Bool
  /-- Si asiste algún sujeto procesal. -/
  asistenSujetosProcesales : Bool
  testigos : Nat
  juramentoDeReserva : Bool
  deriving Repr, DecidableEq

/-- Art. 475, numeral 2: el juez "podrá autorizar a la o al fiscal, previa solicitud motivada, el retener,
abrir y examinar la correspondencia".

Art. 475, numeral 3: "se notificará previamente al interesado y con su concurrencia o no, se leerá la
correspondencia o el documento en forma reservada".

Art. 475, numeral 3: "A falta de los sujetos procesales la diligencia se hará ante dos testigos. Todos los
intervinientes jurarán guardar reserva." -/
def aperturaValida (a : AperturaCorrespondencia) : Bool :=
  a.ordenJudicial && a.interesadoNotificado && a.juramentoDeReserva &&
    (a.asistenSujetosProcesales || decide (2 ≤ a.testigos))

/-- Sin sujetos procesales, un solo testigo no alcanza. -/
example : aperturaValida ⟨true, true, false, 1, true⟩ = false ∧
    aperturaValida ⟨true, true, false, 2, true⟩ = true ∧
    aperturaValida ⟨true, true, true, 0, true⟩ = true := by decide

/-- Art. 477: el reconocimiento de grabaciones, videos y datos lo autoriza el juez y se hace "con la
intervención de dos peritos que juren guardar reserva", en audiencia privada. -/
def reconocimientoDeGrabacionValido (autorizado : Bool) (peritosJuramentados : Nat)
    (audienciaPrivada : Bool) : Bool :=
  autorizado && decide (2 ≤ peritosJuramentados) && audienciaPrivada

/-! ## Arts. 477.2 a 477.10: contenido digital -/

inductive DatoDigital where
  | contenido
  | abonado
  | trafico
  deriving Repr, DecidableEq

/-- Art. 477.2: el juez, a pedido del fiscal, puede ordenar que se entreguen "datos de contenido alojados en
un sistema informático".

Art. 477.2: "El fiscal, sin autorización del juez, podrá ordenar" que se entreguen "datos de abonado y de
tráfico".

Dice si la orden de presentación es válida según quién la dio. -/
def ordenDePresentacionValida (d : DatoDigital) (ordenaElJuez : Bool) : Bool :=
  ordenaElJuez || d != .contenido

/-- Saber quién es el titular de una línea no pide juez; leer sus mensajes, sí. -/
example : ordenDePresentacionValida .abonado false = true ∧
    ordenDePresentacionValida .contenido false = false := by decide

inductive RespuestaASolicitud where
  | seDeniega
  | puedeDenegarse
  | seTramita
  deriving Repr, DecidableEq

/-- Art. 477.6: la solicitud extranjera "será denegada cuando", numeral 1: "El contenido digital se refiera a
un delito político o delito conexo", y numeral 2: "Atente contra la soberanía, seguridad, orden público u
otros intereses del Ecuador."

Art. 477.6: "podrá ser denegada si existieren motivos razonables para creer que la ejecución de la solicitud
será rechazada por falta de comprobación del principio non bis in idem." -/
def respuestaASolicitudExtranjera (delitoPolitico contraInteresesDelEcuador dudaNonBisInIdem : Bool) :
    RespuestaASolicitud :=
  if delitoPolitico || contraInteresesDelEcuador then .seDeniega
  else if dudaNonBisInIdem then .puedeDenegarse
  else .seTramita

/-- Lo que hace o pide una autoridad extranjera sobre datos que están en el Ecuador. -/
inductive ActuacionDigitalExtranjera where
  | accesoAContenidoPublico
  | accesoConConsentimiento (voluntario autorizadoARevelar : Bool)
  | registroOSecuestro
  | interceptacion (previstaEnTratado : Bool)
  deriving Repr, DecidableEq

/-- Art. 477.8: "Las autoridades extranjeras competentes, sin previa petición a las autoridades del
Ecuador, podrán" acceder al contenido público y al que se revela "con el consentimiento legal y voluntario
de la persona legalmente autorizada a revelarlos."

Art. 477.7: el registro o secuestro cabe "cuando se trate de una situación en que el registro y/o secuestro
son admisibles en un caso nacional de características similares."

Art. 477.10: la interceptación cabe "sí así se prevé en acuerdo, tratado o convenio internacional" y si está
permitida "en un caso nacional de características similares, respetándose el procedimiento y observándose
los límites y garantías del artículo 476".

`admisibleEnCasoNacional` dice si la misma medida cabría en una causa del Ecuador; `ordenNacional`, si la
dispuso la autoridad judicial de aquí. -/
def actuacionExtranjeraPermitida (admisibleEnCasoNacional ordenNacional : Bool) :
    ActuacionDigitalExtranjera → Bool
  | .accesoAContenidoPublico => true
  | .accesoConConsentimiento v a => v && a
  | .registroOSecuestro => admisibleEnCasoNacional && ordenNacional
  | .interceptacion t => t && admisibleEnCasoNacional && ordenNacional

/-- Para interceptar se pide todo lo del registro y además un tratado. -/
theorem interceptar_pide_mas_que_registrar (n o t : Bool)
    (h : actuacionExtranjeraPermitida n o (.interceptacion t) = true) :
    actuacionExtranjeraPermitida n o .registroOSecuestro = true := by
  revert h; cases n <;> cases o <;> cases t <;> decide

/-! ## Arts. 480 y 482: allanamiento -/

/-- Los casos en que cabe el allanamiento, en el orden del Art. 480. -/
inductive MotivoDeAllanamiento where
  | detenerConOrden
  | persecucionEnFlagrancia
  | impedirLaConsumacion
  | socorrerPorAccidente
  | recaudarCosas
  | violenciaIntrafamiliar
  | emergencia
  deriving Repr, DecidableEq

/-- Art. 480, numeral 8: "En los casos de los numerales 1 y 5 se requerirá orden motivada de la o el juzgador
y en los demás casos no requerirá formalidad alguna." -/
def MotivoDeAllanamiento.pideOrden : MotivoDeAllanamiento → Bool
  | .detenerConOrden | .recaudarCosas => true
  | _ => false

inductive LugarAllanado where
  | domicilioOLocal
  | misionDiplomatica (consienteElAgente : Bool)
  deriving Repr, DecidableEq

/-- Si se puede entrar por un motivo del Art. 480.

Art. 482, numeral 4: para una misión diplomática se acude a la entidad de relaciones exteriores y "En caso de
negativa del agente diplomático o consular, el allanamiento no podrá realizarse." La regla especial del
numeral 4 vale para todo motivo. -/
def allanamientoPermitido (m : MotivoDeAllanamiento) (ordenMotivada : Bool) (l : LugarAllanado) : Bool :=
  (!m.pideOrden || ordenMotivada) &&
    match l with
    | .domicilioOLocal => true
    | .misionDiplomatica c => c

/-- La policía puede entrar sin orden tras quien huye en flagrancia, pero no para buscar lo robado; y a una
embajada no entra sin el consentimiento del agente. -/
example : allanamientoPermitido .persecucionEnFlagrancia false .domicilioOLocal = true ∧
    allanamientoPermitido .recaudarCosas false .domicilioOLocal = false ∧
    allanamientoPermitido .detenerConOrden true (.misionDiplomatica false) = false := by decide

/-! ## Arts. 483, 492 y 495: agente encubierto, cooperador e informante -/

/-- Art. 483: "El agente encubierto estará exento de responsabilidad penal o civil por aquellos delitos en
que deba incurrir o que no haya podido impedir, siempre que sean consecuencia necesaria del desarrollo de la
investigación y guarden la debida proporcionalidad con la finalidad de la misma, caso contrario será
sancionado". -/
def agenteEncubiertoExento (consecuenciaNecesaria proporcional : Bool) : Bool :=
  consecuenciaNecesaria && proporcional

/-- El acuerdo de cooperación respeta el piso que el Art. 493 pone a la pena que propone el fiscal. -/
def acuerdoDeCooperacionValido (r : Rango) (altaRelevancia : Bool) (acordada : Nat) : Bool :=
  decide (pisoCooperacionEficaz r altaRelevancia ≤ acordada)

/-- Art. 492: el fiscal expresa si la cooperación fue eficaz, el juzgador la comprueba y "La pena no podrá
exceder los términos del acuerdo."

Art. 492: "La reducción de la pena se determinará con posterioridad a la individualización de la sanción
penal según las circunstancias atenuantes o agravantes generales que concurran de acuerdo con las reglas
generales."

`individualizada` es la pena ya fijada con el Art. 44; `acordada`, el tope del acuerdo. -/
def penaDelCooperador (comprobada : Bool) (individualizada acordada : Nat) : Nat :=
  if comprobada then min individualizada acordada else individualizada

/-- El cooperador nunca queda peor que sin el acuerdo. -/
theorem cooperar_no_empeora (c : Bool) (i p : Nat) : penaDelCooperador c i p ≤ i := by
  cases c <;> simp only [penaDelCooperador, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- En un delito de diez a trece años el acuerdo no puede bajar de 730 días. Con uno de 730, la pena de diez
años queda en dos; sin comprobar la cooperación, siguen los diez. -/
example : acuerdoDeCooperacionValido (rangoAnios 10 13) false (anios 1) = false ∧
    acuerdoDeCooperacionValido (rangoAnios 10 13) false 730 = true ∧
    penaDelCooperador true (anios 10) 730 = anios 2 ∧
    penaDelCooperador false (anios 10) 730 = anios 10 := by decide

/-- Art. 495: los datos del informante "no tendrán valor probatorio alguno, ni podrán ser consideradas por sí
misma fundamento suficiente para la detención de personas."

La detención se apoya en los demás elementos; el informe solo sirve para buscarlos. -/
def detencionFundada (_informante : Bool) (otrosElementos : Nat) : Bool := decide (1 ≤ otrosElementos)

theorem informante_solo_no_funda : detencionFundada true 0 = false := rfl

/-! ## Arts. 504, 507 y 509: testimonio -/

/-- Art. 504: "Las niñas, niños o adolescentes, personas con discapacidad y adultos mayores, tendrán derecho a
que su comparecencia ante la o el juzgador o fiscal, sea de forma adecuada a su situación y desarrollo
evolutivo." -/
def comparecenciaAdecuada (edad : Nat) (discapacidad : Bool) : Bool :=
  decide (edad < 18) || discapacidad || Constitucion.esAdultoMayor edad

/-- Art. 504: la declaración se toma con circuito cerrado, videoconferencia o similares, "por una sola vez. Se
incorporará como prueba la grabación de la declaración en la audiencia de juicio."

Dice si se les puede volver a llamar cuando ya hay `declaraciones` grabadas. -/
def puedeSerCitadaDeNuevo (edad : Nat) (discapacidad : Bool) (declaraciones : Nat) : Bool :=
  !comparecenciaAdecuada edad discapacidad || decide (declaraciones = 0)

example : puedeSerCitadaDeNuevo 10 false 1 = false ∧ puedeSerCitadaDeNuevo 65 false 1 = false ∧
    puedeSerCitadaDeNuevo 40 false 1 = true := by decide

/-- Art. 507, numeral 2: "La persona procesada no podrá ser obligada a rendir testimonio".

Art. 507, numeral 3: "en ningún caso se le requerirá juramento o promesa de decir la verdad".

Art. 507, numeral 6: "La inobservancia de las reglas establecidas en los numerales 2 y 3 hará nulo el
acto". -/
def testimonioDelProcesadoValido (obligado conJuramento : Bool) : Bool := !obligado && !conJuramento

/-- Art. 509: si la persona se declara autora, "la o el fiscal no quedará liberado de practicar los actos
procesales de prueba tendientes a demostrar la existencia del delito y la responsabilidad del procesado."

Por eso la confesión no se usa: se condena con lo que el fiscal pruebe. -/
def pruebaSuficienteParaCondenar (_confiesa existenciaProbada responsabilidadProbada : Bool) : Bool :=
  existenciaProbada && responsabilidadProbada

theorem confesion_sola_no_basta (r : Bool) : pruebaSuficienteParaCondenar true false r = false := rfl

/-! ## Art. 513: medios de comunicación -/

/-- Art. 513: los directores, editores, propietarios o responsables de un medio responden "si a pedido de la o
el fiscal no manifiesta el nombre de la o el autor, reproductor o responsable de la publicación."

Art. 513: "Igualmente serán responsables cuando la o el autor de la publicación resulte o sea persona supuesta
o desconocida." -/
def respondeElMedio (nombraAlAutor autorSupuestoODesconocido : Bool) : Bool :=
  !nombraAlAutor || autorSupuestoODesconocido

/-- Solo nombrar a un autor real libra al director. -/
theorem medio_no_responde_iff (n s : Bool) : respondeElMedio n s = false ↔ n = true ∧ s = false := by
  cases n <;> cases s <;> decide

end LeyesEcuador.COIP
