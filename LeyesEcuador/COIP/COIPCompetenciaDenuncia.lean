import LeyesEcuador.COIP.COIPPenasMedidas
import LeyesEcuador.COIP.COIPCaucionProteccion

/-!
# Jurisdicción, competencia, denuncia, víctima y prueba (COIP, Arts. 400 a 459)

Autor: Daniel Sánchez

Quién queda sujeto a la jurisdicción penal (Arts. 400 y 401), qué juez conoce la causa (Arts. 404 y
406), cuándo se puede ejercer la acción y cuándo se extingue (Arts. 410, 411, 414, 416 y 420), quién
debe denunciar y quién está exonerado (Arts. 422 a 430.1), quién acusa y quién es víctima (Arts. 432 y
441), y qué vale como prueba (Arts. 452 a 459).
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 400 y 401: sujetos a la jurisdicción -/

/-- Quién y dónde cometió la infracción, según el Art. 400. -/
inductive SujetoAJurisdiccion where
  | enElTerritorio
  /-- Art. 400, numeral 2: el Jefe de Estado y los diplomáticos del Ecuador responden aquí por lo que
  hacen fuera; los cónsules, cuando "lo hacen en el ejercicio de sus funciones consulares." -/
  | jefeODiplomaticoEcuatoriano
  | consulEcuatoriano (enFunciones : Bool)
  | naveEcuatoriana
  /-- Art. 400, numeral 4: en las infracciones contra el derecho internacional, "siempre que no hayan
  sido juzgados en otro Estado." -/
  | contraElDerechoInternacional (juzgadoEnOtroEstado : Bool)
  | otroEnElExtranjero
  deriving Repr, DecidableEq

/-- La inmunidad del último inciso del Art. 400. -/
inductive Inmunidad where
  | ninguna
  | jefeODiplomaticoExtranjero
  | comitiva (nominaComunicada : Bool)
  deriving Repr, DecidableEq

/-- Art. 400: la excepción de los diplomáticos se extiende a su familia y comitiva "siempre que
oficialmente pongan en conocimiento del Ministerio encargado de las relaciones exteriores, la nómina de
tal comitiva o del personal de la misión." -/
def Inmunidad.exceptua : Inmunidad → Bool
  | .ninguna => false
  | .jefeODiplomaticoExtranjero => true
  | .comitiva n => n

/-- Art. 400: "Están sujetos a la jurisdicción penal del Ecuador" las personas de sus cuatro numerales,
salvo las inmunes. -/
def sujetoALaJurisdiccion (s : SujetoAJurisdiccion) (i : Inmunidad) : Bool :=
  !i.exceptua &&
    match s with
    | .enElTerritorio | .jefeODiplomaticoEcuatoriano | .naveEcuatoriana => true
    | .consulEcuatoriano f => f
    | .contraElDerechoInternacional j => !j
    | .otroEnElExtranjero => false

/-- El chofer extranjero de una embajada es inmune solo si la misión comunicó su nombre. -/
example : sujetoALaJurisdiccion .enElTerritorio (.comitiva true) = false ∧
    sujetoALaJurisdiccion .enElTerritorio (.comitiva false) = true := by decide

/-- Art. 401: los delitos contra la humanidad se pueden juzgar en el Ecuador "siempre que no hayan sido
juzgados en otro Estado o por cortes penales internacionales". -/
def jurisdiccionUniversal (juzgadoEnOtroEstado juzgadoPorCorteInternacional : Bool) : Bool :=
  !juzgadoEnOtroEstado && !juzgadoPorCorteInternacional

/-! ## Arts. 404 y 406: competencia y conexidad -/

/-- El lugar cuyo juez conoce la causa. -/
inductive JuezCompetente where
  | delLugarDeComision
  | delLugarDeConsumacion
  | delLugarDeDetencion
  | delDomicilioDelProcesado
  | deLaCapital
  deriving Repr, DecidableEq

/-- Lo que se sabe del lugar de la infracción, y el caso aparte de las contravenciones de tránsito. -/
inductive LugarConocido where
  | uno
  | iniciadaEnUnoConsumadaEnOtro
  | desconocidoOIncierto
  | enElExtranjero
  | contravencionDeTransitoSinPrision
  deriving Repr, DecidableEq

/-- Art. 404, numeral 2: "Cuando la infracción se ha preparado e iniciado en un lugar y consumado en
otro, el conocimiento de la causa corresponde a la o al juzgador de este último."

Art. 404, numeral 3: si no se puede determinar el lugar, es competente el juez, literal a: "Del lugar en
que la persona es aprehendida o detenida."

Art. 404, numeral 3, literal b: "Del lugar del domicilio de la persona procesada, aunque se encuentre
prófuga."

Art. 404, numeral 3, literal c: "De la capital de la República, si no es posible determinar domicilio."

Art. 404, numeral 6: si se comete en el extranjero, juzga el juez "de la circunscripción territorial en
la que es aprehendida o detenida o por la o el juzgador de la capital de la República del Ecuador."

Art. 404: en las "contravenciones de tránsito que no impliquen pena privativa de libertad, será competente
la o el juzgador del domicilio del presunto infractor."

Los literales del numeral 3 se aplican en su orden (I-536). -/
def juezCompetente (l : LugarConocido) (detenida domicilioConocido : Bool) : JuezCompetente :=
  match l with
  | .uno => .delLugarDeComision
  | .iniciadaEnUnoConsumadaEnOtro => .delLugarDeConsumacion
  | .desconocidoOIncierto =>
    if detenida then .delLugarDeDetencion
    else if domicilioConocido then .delDomicilioDelProcesado
    else .deLaCapital
  | .enElExtranjero => if detenida then .delLugarDeDetencion else .deLaCapital
  | .contravencionDeTransitoSinPrision => .delDomicilioDelProcesado

/-- Siempre hay un juez: sin lugar, sin detención y sin domicilio conoce el de la capital. -/
example : juezCompetente .desconocidoOIncierto false false = .deLaCapital ∧
    juezCompetente .desconocidoOIncierto false true = .delDomicilioDelProcesado ∧
    juezCompetente .enElExtranjero false true = .deLaCapital := by decide

/-- El fuero de una persona procesada, de menor a mayor. -/
inductive Fuero where
  | ninguno
  | corteProvincial
  | corteNacional
  deriving Repr, DecidableEq

/-- Dos fueros en la misma causa: rige el de la corte más alta. -/
def Fuero.mayor : Fuero → Fuero → Fuero
  | .corteNacional, _ | _, .corteNacional => .corteNacional
  | .corteProvincial, _ | _, .corteProvincial => .corteProvincial
  | .ninguno, .ninguno => .ninguno

/-- Art. 404, numeral 7: si alguna persona procesada goza de fuero de Corte Provincial, "esta juzgará a
todas las personas procesadas."

Art. 404, numeral 9: si unas gozan de fuero de Corte Nacional y otras de Corte Provincial, "será
competente la Corte Nacional de Justicia."

Art. 404, numeral 11: "En los casos de violencia contra la mujer o miembros del núcleo familiar no se
reconocerá fuero." -/
def fueroDeLaCausa (violenciaIntrafamiliar : Bool) (procesados : List Fuero) : Fuero :=
  if violenciaIntrafamiliar then .ninguno else procesados.foldr Fuero.mayor .ninguno

/-- Basta una persona con fuero de Corte Nacional para que esa corte juzgue a todas. -/
theorem corte_nacional_atrae (l : List Fuero) (h : .corteNacional ∈ l) :
    fueroDeLaCausa false l = .corteNacional := by
  have : l.foldr Fuero.mayor .ninguno = .corteNacional := by
    induction l with
    | nil => cases h
    | cons a as ih =>
      simp only [List.foldr_cons]
      cases h with
      | head => rfl
      | tail _ h => rw [ih h]; cases a <;> rfl
  simpa [fueroDeLaCausa] using this

example : fueroDeLaCausa false [.ninguno, .corteProvincial] = .corteProvincial ∧
    fueroDeLaCausa true [.corteNacional, .ninguno] = .ninguno := by decide

/-- Art. 406, numeral 1: hay conexidad si a una persona se le imputa más de un hecho punible con acciones
u omisiones "realizadas con unidad de tiempo."

Art. 406, numeral 2: o varios hechos punibles "si se han cometido con el fin de consumar u ocultar
otros." -/
def hayConexidad (hechosPunibles : Nat) (unidadDeTiempo finDeConsumarUOcultar : Bool) : Bool :=
  decide (2 ≤ hechosPunibles) && (unidadDeTiempo || finDeConsumarUOcultar)

/-- Art. 406: "habrá un solo proceso penal ante la jurisdicción donde se consumó la infracción más grave."

Cada infracción conexa es un par: el lugar donde se consumó y su pena. Devuelve los lugares donde se
consumó una de las más graves; con penas distintas hay uno solo. -/
def sedeConexa (infracciones : List (Nat × Nat)) : List Nat :=
  (infracciones.filter (fun i => i.2 == masGrave (infracciones.map (·.2)))).map (·.1)

/-- Un robo en el lugar 1 y una muerte para ocultarlo en el lugar 2 se juzgan en el 2. -/
example : hayConexidad 2 false true = true ∧ sedeConexa [(1, anios 7), (2, asesinato.max)] = [2] := by
  decide

/-! ## Arts. 410 a 420: ejercicio y extinción de la acción -/

inductive QuienEjerce where
  | fiscaliaSinDenuncia
  | victimaPorQuerella
  deriving Repr, DecidableEq

/-- Art. 410: "El ejercicio público de la acción corresponde a la Fiscalía, sin necesidad de denuncia
previa."

Art. 410: "El ejercicio privado de la acción penal corresponde únicamente a la víctima, mediante
querella." -/
def quienEjerce : Accion → QuienEjerce
  | .publica => .fiscaliaSinDenuncia
  | .privada => .victimaPorQuerella

/-- Art. 411: la Fiscalía ejerce la acción pública "cuando tenga los elementos de convicción suficientes
sobre la existencia de la infracción y de la responsabilidad de la persona procesada."

Art. 411: puede abstenerse, numeral 1, si "Se pueda aplicar el principio de oportunidad", y numeral 2,
si "Se presente una causal de prejudicialidad, procedibilidad o cuestiones previas." -/
def fiscaliaPuedeAbstenerse (elementosSuficientes oportunidad cuestionPrevia : Bool) : Bool :=
  !elementosSuficientes || oportunidad || cuestionPrevia

/-- Con elementos suficientes y sin cuestión previa, la Fiscalía solo se abstiene donde cabe la
oportunidad: en un delito de siete a diez años, no. -/
example : fiscaliaPuedeAbstenerse true (oportunidadProcede (rangoAnios 7 10) false false false false) false =
      false ∧
    fiscaliaPuedeAbstenerse true (oportunidadProcede (rangoAnios 1 3) false false false false) false = true := by
  decide

/-- Art. 414: si la acción depende de una cuestión que decide solo el fuero civil, "no podrá iniciarse el
proceso penal antes de que exista auto o sentencia firme en la cuestión prejudicial." -/
def procesoPuedeIniciarse (dependeDeCuestionCivil sentenciaCivilFirme : Bool) : Bool :=
  !dependeDeCuestionCivil || sentenciaCivilFirme

/-- Las causas que extinguen la acción penal (Art. 416). -/
inductive CausaExtincionAccion where
  | amnistia
  | voluntadDeLaVictima
  | acuerdoCumplidoIntegramente
  | muerteDelProcesado
  | prescripcion
  deriving Repr, DecidableEq

/-- Art. 416, numeral 2: "Remisión o renuncia libre y voluntaria de la víctima, desistimiento o
transacción, en los delitos que procede el ejercicio privado de la acción."

Las otras cuatro causas valen para las dos clases de acción. -/
def extingueLaAccion (a : Accion) : CausaExtincionAccion → Bool
  | .voluntadDeLaVictima => a == .privada
  | _ => true

/-- En un delito de acción pública el perdón de la víctima no termina el proceso. -/
theorem perdon_no_extingue_accion_publica :
    extingueLaAccion .publica .voluntadDeLaVictima = false ∧
      extingueLaAccion .privada .voluntadDeLaVictima = true := by decide

/-- Art. 420: "La prescripción y su interrupción se aplicará separadamente para cada uno de los
partícipes de la infracción."

Cada partícipe tiene sus días contados desde su propio hecho de partida. -/
def prescripcionPorParticipe (c : Categoria) (plazo : Nat) (dias : List Nat) : List Bool :=
  dias.map (accionPrescrita c plazo)

/-- La acción puede estar prescrita para uno y viva para otro. -/
example : prescripcionPorParticipe .otra (anios 5) [anios 6, anios 4] = [true, false] := by decide

/-! ## Arts. 422 a 430.1: denuncia -/

/-- Por qué alguien conoció el delito. -/
inductive CalidadDelDenunciante where
  | servidorPublico
  | profesionalDeLaSalud
  | responsableDeInstitucionEducativa
  | ciudadanoEnSuActividad
  deriving Repr, DecidableEq

/-- Qué delito conoció. -/
inductive DelitoConocido where
  | contraLaAdministracionPublica (listado : Option DelitoDeCorrupcion)
  | corrupcion (d : DelitoDeCorrupcion)
  | sexual
  | enElCentroEducativo
  | otro
  deriving Repr, DecidableEq

/-- Art. 422, numeral 1: debe denunciar el servidor público que "conozca de la comisión de un presunto
delito contra la eficiencia de la administración pública."

Art. 422, numeral 2: los profesionales de la salud "que conozcan de la comisión de un presunto delito."

Art. 422, numeral 3: los responsables de instituciones educativas, "por presuntos delitos cometidos en
dichos centros."

Art. 422.1: "Todo ciudadano que en el desempeño de su actividad, conociere de la comisión de un presunto
delito" de la lista (los de corrupción y los sexuales) "denunciará dichos actos de manera inmediata a las
autoridades competentes." Este deber alcanza también a las otras tres calidades. -/
def debeDenunciar (q : CalidadDelDenunciante) (d : DelitoConocido) : Bool :=
  (match d with
    | .corrupcion _ | .sexual => true
    | .contraLaAdministracionPublica l => l.isSome
    | _ => false) ||
  match q, d with
  | .servidorPublico, .contraLaAdministracionPublica _ => true
  | .profesionalDeLaSalud, _ => true
  | .responsableDeInstitucionEducativa, .enElCentroEducativo => true
  | _, _ => false

/-- Art. 424: "Nadie podrá ser obligado a denunciar a su cónyuge, pareja en unión estable o parientes
hasta el cuarto grado de consanguinidad o segundo de afinidad."

Art. 424: "Tampoco existirá esta obligación cuando el conocimiento de los hechos esté amparado por el
secreto profesional." -/
def exoneradoDeDenunciar (conyugeOPareja : Bool) (consanguinidad afinidad : Option Nat)
    (secretoProfesional : Bool) : Bool :=
  conyugeOPareja || COGEP.parienteImpedido consanguinidad afinidad || secretoProfesional

/-- El deber de denunciar, ya con la exoneración del Art. 424. -/
def obligadoADenunciar (q : CalidadDelDenunciante) (d : DelitoConocido) (conyugeOPareja : Bool)
    (consanguinidad afinidad : Option Nat) (secretoProfesional : Bool) : Bool :=
  debeDenunciar q d &&
    !exoneradoDeDenunciar conyugeOPareja consanguinidad afinidad secretoProfesional

/-- Los parientes a los que no hay que denunciar (Art. 424) son los mismos contra los que nadie puede ser
llamado a declarar (Art. 502, numeral 4), fuera de la violencia intrafamiliar. -/
theorem exonerado_como_testigo (cp : Bool) (c a : Option Nat) :
    exoneradoDeDenunciar cp c a false = !puedeSerLlamadoADeclarar cp c a false := by
  simp [exoneradoDeDenunciar, puedeSerLlamadoADeclarar]

/-- Un ciudadano debe denunciar un cohecho, pero no un robo; y no está obligado si lo cometió su primo
hermano. -/
example : obligadoADenunciar .ciudadanoEnSuActividad (.corrupcion .cohecho) false none none false =
      true ∧
    obligadoADenunciar .ciudadanoEnSuActividad .otro false none none false = false ∧
    obligadoADenunciar .ciudadanoEnSuActividad (.corrupcion .cohecho) false (some 4) none false =
      false := by decide

/-- Art. 428: "La denuncia escrita será firmada por la o el denunciante. Si este último no sabe o no
puede firmar, debe estampar su huella digital y una o un testigo firmará por ella o él."

Art. 426: el acta de reconocimiento sigue la misma regla: "deberá estampar su huella digital y una o un
testigo firmará por ella o él."

Art. 429: en la denuncia verbal, quien no puede firmar "se sujetará a lo dispuesto en el artículo
anterior." -/
def denunciaSuscrita (puedeFirmar firma huella firmaDelTestigo : Bool) : Bool :=
  if puedeFirmar then firma else huella && firmaDelTestigo

/-- La huella sin la firma del testigo no basta. -/
example : denunciaSuscrita false false true false = false ∧ denunciaSuscrita false false true true = true :=
  by decide

/-- Art. 427: "Los escritos anónimos que no suministren evidencias o datos concretos que orienten la
investigación se archivarán por la o el fiscal correspondiente." -/
def denunciaSeArchiva (anonima datosConcretos : Bool) : Bool := anonima && !datosConcretos

/-- Los demás delitos, fuera de los de corrupción, de los Arts. 427 y 430.1. `fueraDeLaLista` es el
que no está en ninguno de los dos. -/
inductive OtroDelitoConReserva where
  | drogas
  | enriquecimientoPrivado
  | trataDePersonas
  | traficoDeMigrantes
  | sicariato
  | reclutamientoDeMenores
  | extorsion
  | sexual
  /-- Contra la administración pública, sin estar en la lista del Art. 430.1: la reserva procede
  por el Art. 427 cuando se solicita. -/
  | otroContraLaAdministracionPublica
  | fueraDeLaLista
  deriving Repr, DecidableEq

/-- Art. 430.1: la denuncia por los delitos de la lista, "por razones de seguridad, podrá presentarse con
reserva de la identidad de la o el denunciante."

Art. 427: "Las denuncias por delitos contra la administración pública o delincuencia organizada tendrán
reserva de identidad del o la denunciante cuando lo solicite."

`.inl` es un delito de corrupción (los trece están en la lista) y `.inr`, cualquier otro. -/
def admiteReservaDeIdentidad : DelitoDeCorrupcion ⊕ OtroDelitoConReserva → Bool
  | .inl _ => true
  | .inr .fueraDeLaLista => false
  | .inr _ => true

/-- Todo delito de corrupción que obliga a denunciar (Art. 422.1) admite que la denuncia se haga con
reserva de identidad (Art. 430.1). -/
theorem denuncia_obligada_con_reserva (q : CalidadDelDenunciante) (d : DelitoDeCorrupcion) :
    debeDenunciar q (.corrupcion d) = true ∧ admiteReservaDeIdentidad (.inl d) = true := ⟨rfl, rfl⟩

/-! ## Arts. 432 y 441: acusación particular y víctima -/

inductive ClaseDeVictima where
  | personaNatural
  | personaJuridica
  | entidadPublica (conPersoneria : Bool)
  deriving Repr, DecidableEq

inductive QuienAcusa where
  | laPropiaVictima
  | representanteLegal
  | delegadoEspecial (delegacionCompleta : Bool)
  | procuradorGeneral
  deriving Repr, DecidableEq

/-- Art. 432, numeral 1: "La víctima, por sí misma o a través de su representante legal".

Art. 432, numeral 2: la persona jurídica "podrá acusar por medio de su representante legal".

Art. 432, numeral 3: la entidad pública acusa por sus representantes o delegados especiales, y "la o el
Procurador General del Estado, para las instituciones que carezcan de personería jurídica".

Art. 432: en la delegación especial constará "el nombre y apellido de la persona procesada y acusada y la
relación completa de la infracción con la que se le quiere acusar." -/
def puedeAcusar : ClaseDeVictima → QuienAcusa → Bool
  | .personaNatural, .laPropiaVictima => true
  | .personaNatural, .representanteLegal => true
  | .personaJuridica, .representanteLegal => true
  | .entidadPublica true, .representanteLegal => true
  | .entidadPublica true, .delegadoEspecial completa => completa
  | .entidadPublica false, .procuradorGeneral => true
  | _, _ => false

/-- El parentesco en línea recta o el vínculo con la persona agredida. -/
inductive VinculoConVictima where
  | conyugeOPareja
  | lineaRectaConsanguinidad (grado : Nat)
  | lineaRectaAfinidad (grado : Nat)
  | otroPariente
  deriving Repr, DecidableEq

/-- Art. 441, numeral 3: son víctimas también "La o el cónyuge o pareja en unión libre, incluso en
parejas del mismo sexo; ascendientes o descendientes dentro del segundo grado de consanguinidad o primero
de afinidad de las personas señaladas en el numeral anterior."

Art. 441, numeral 4: "Quienes compartan el hogar de la persona agresora o agredida", en los delitos contra
la vida, la integridad o de violencia intrafamiliar. -/
def esVictimaIndirecta (v : VinculoConVictima) (comparteHogar delitoDelNumeral4 : Bool) : Bool :=
  (comparteHogar && delitoDelNumeral4) ||
    match v with
    | .conyugeOPareja => true
    | .lineaRectaConsanguinidad g => decide (g ≤ 2)
    | .lineaRectaAfinidad g => decide (g ≤ 1)
    | .otroPariente => false

/-- El nieto es víctima; el hermano lo es solo si comparte el hogar y el delito es de los del
numeral 4. -/
example : esVictimaIndirecta (.lineaRectaConsanguinidad 2) false false = true ∧
    esVictimaIndirecta .otroPariente false true = false ∧
    esVictimaIndirecta .otroPariente true true = true := by decide

/-! ## Arts. 452 a 459: defensa y prueba -/

/-- Quién defiende en la audiencia y si hay que fijar otra. -/
inductive DefensaEnAudiencia where
  | defensorDeConfianza
  | defensorPublicoEnNuevaAudiencia
  deriving Repr, DecidableEq

/-- Art. 452: "En los casos de ausencia de la o el defensor particular de confianza, se contará con una o
un defensor público".

Art. 452: para que haya tiempo de preparar la defensa, "se fijará una nueva audiencia, previa
notificación a la Defensoría Pública." -/
def defensaEnAudiencia (asisteElDeConfianza : Bool) : DefensaEnAudiencia :=
  if asisteElDeConfianza then .defensorDeConfianza else .defensorPublicoEnNuevaAudiencia

/-- Lo que se quiere usar como prueba en el juicio. -/
structure ElementoDePrueba where
  anunciadaEnPreparatoria : Bool
  practicadaEnJuicio : Bool
  testimonioAnticipado : Bool
  /-- Art. 454, numeral 6: "Toda prueba o elemento de convicción obtenidos con violación a los derechos
  establecidos en la Constitución, en los instrumentos internacionales de derechos humanos o en la Ley,
  carecerán de eficacia probatoria". -/
  obtenidaConViolacion : Bool
  /-- Art. 454, numeral 6: los partes informativos, versiones y otras declaraciones previas solo sirven
  para recordar y destacar contradicciones: "En ningún caso serán admitidos como prueba." -/
  parteOVersionPrevia : Bool
  deriving Repr, DecidableEq

/-- Art. 454, numeral 1: la prueba "Es anunciada en la etapa de evaluación y preparatoria de juicio y se
practica únicamente en la audiencia de juicio."

Art. 454, numeral 1: "en los casos excepcionales previstos en este Código, podrá ser prueba el testimonio
producido de forma anticipada."

El Art. 617 permite la prueba que no se conocía; aquí va la regla general. -/
def valeComoPrueba (e : ElementoDePrueba) : Bool :=
  !e.obtenidaConViolacion && !e.parteOVersionPrevia && e.anunciadaEnPreparatoria &&
    (e.practicadaEnJuicio || e.testimonioAnticipado)

/-- La prueba obtenida con violación de derechos no vale aunque se anuncie y se practique en juicio. -/
theorem prueba_ilicita_excluida (e : ElementoDePrueba) (h : e.obtenidaConViolacion = true) :
    valeComoPrueba e = false := by simp [valeComoPrueba, h]

/-- Art. 457: "En el caso de delito de desaparición involuntaria, la acumulación de indicios servirá de
nexo causal vinculante siempre y cuando dichos indicios se relacionen con el hecho o circunstancia a
probar y sean inequívocos respecto del hecho o circunstancia controvertida."

Cada indicio es un par: si se relaciona con el hecho y si es inequívoco. "Acumulación" pide más de uno
(I-537). En los demás delitos el artículo no obliga al juez: valora la prueba con los criterios del
inciso primero. -/
def indiciosVinculan (desaparicionInvoluntaria : Bool) (indicios : List (Bool × Bool)) : Bool :=
  desaparicionInvoluntaria && decide (2 ≤ indicios.length) && indicios.all (fun i => i.1 && i.2)

/-- Un solo indicio equívoco entre varios quita el vínculo. -/
theorem indicio_equivoco_no_vincula (d r : Bool) (l : List (Bool × Bool)) :
    indiciosVinculan d ((r, false) :: l) = false := by
  simp [indiciosVinculan]

example : indiciosVinculan true [(true, true), (true, true)] = true ∧
    indiciosVinculan true [(true, true)] = false ∧
    indiciosVinculan false [(true, true), (true, true)] = false := by decide

/-- De dónde se toma la muestra: del cuerpo, de prendas u objetos, o de ninguna parte. -/
inductive FuenteDeLaMuestra where
  | directa
  | indirecta
  | ninguna
  deriving Repr, DecidableEq

/-- Art. 459, numeral 1: "se precisa el consentimiento expreso de la persona o la autorización de la o el
juzgador, sin que la persona pueda ser físicamente constreñida."

Art. 459, numeral 1: si la persona no puede consentir, "lo podrá otorgar un familiar hasta el segundo
grado de consanguinidad."

Art. 459, numeral 1: si la persona procesada se niega, el juez podrá autorizar "la toma indirecta de
muestras en prendas u otros objetos".

`consiente` es `none` si la persona no puede dar su consentimiento; `gradoDelFamiliar`, el del familiar
que lo dio. Como nadie puede ser constreñido, con negativa la orden judicial lleva a la toma
indirecta. -/
def tomaDeMuestra (consiente : Option Bool) (gradoDelFamiliar : Option Nat) (ordenJudicial : Bool) :
    FuenteDeLaMuestra :=
  match consiente with
  | some true => .directa
  | some false => if ordenJudicial then .indirecta else .ninguna
  | none =>
    if ordenJudicial || gradoDelFamiliar.elim false (fun g => decide (g ≤ 2)) then .directa else .ninguna

/-- Quien se niega nunca es sometido a la toma directa, haya o no orden judicial. -/
theorem negativa_sin_toma_directa (g : Option Nat) (o : Bool) :
    tomaDeMuestra (some false) g o ≠ .directa := by
  cases o <;> simp [tomaDeMuestra]

/-- El hermano (segundo grado) puede consentir por quien está inconsciente; el tío (tercero), no. -/
example : tomaDeMuestra none (some 2) false = .directa ∧ tomaDeMuestra none (some 3) false = .ninguna :=
  by decide

end LeyesEcuador.COIP
