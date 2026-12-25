import LeyesEcuador.Basico

/-!
# Derechos y garantías (Constitución, Arts. 18, 41, 42, 51, 66, 76, 79, 80, 84, 86 a 94, 99)

Autor: Daniel Sánchez

Los plazos del hábeas corpus, la presunción de ciertos los hechos que la entidad pública
no desvirtúa, y la destitución de servidores que incumplen una sentencia. También los
derechos de libertad con una condición que se puede comprobar (Art. 66), la extradición, los
delitos imprescriptibles, y cuándo proceden las acciones de protección, por incumplimiento y
extraordinaria de protección. En hábeas data se verifica solo la solicitud previa.

El Art. 79 vigente es el que aprobó el referéndum del 21 de abril de 2024 (texto en el Anexo 1
del Registro Oficial, Suplemento 508, 29 de febrero de 2024; resultado en el Suplemento 554,
9 de mayo de 2024). El texto de 2008 prohibía extraditar a ecuatorianos.
-/

namespace LeyesEcuador.Constitucion

/-- Art. 89: "Inmediatamente de interpuesta la acción, la jueza o juez convocará a una
audiencia que deberá realizarse en las veinticuatro horas siguientes". -/
def horasParaAudiencia : Nat := 24

/-- Art. 89: "La jueza o juez resolverá dentro de las veinticuatro horas siguientes a la
finalización de la audiencia". -/
def horasParaResolver : Nat := 24

/-- El hábeas corpus cumple los plazos si la audiencia llega dentro de 24 horas y la
resolución dentro de 24 horas más. -/
def habeasEnPlazo (horasHastaAudiencia horasHastaResolucion : Nat) : Bool :=
  decide (horasHastaAudiencia ≤ horasParaAudiencia)
    && decide (horasHastaResolucion ≤ horasParaResolver)

example : habeasEnPlazo 24 24 = true := by decide
example : habeasEnPlazo 25 0 = false := by decide

/-- Por qué está privada de la libertad la persona, cuando la privación es legal. -/
inductive TituloDePrivacion where
  /-- Prisión preventiva u otra medida cautelar. -/
  | medidaCautelar
  /-- Cumplimiento de una pena con sentencia ejecutoriada. -/
  | condena
  deriving Repr, DecidableEq

/-- Cuándo la tortura lleva a la libertad si la privación es legal, según la sentencia 365-18-JH/21
(I-269). Con una medida cautelar, el juez la ordena si es la medida adecuada para proteger la
integridad. Con una condena, dicta medidas de protección y solo en casos excepcionales cambia la pena
por una alternativa. Los dos juicios se reciben como datos. -/
def libertadPorTortura (t : TituloDePrivacion) (esLaMedidaAdecuada casoExcepcional : Bool) : Bool :=
  match t with
  | .medidaCautelar => esLaMedidaAdecuada
  | .condena => esLaMedidaAdecuada && casoExcepcional

/-- Art. 89: "En caso de privación ilegítima o arbitraria, se dispondrá la libertad". También:
"En caso de verificarse cualquier forma de tortura, trato inhumano, cruel o degradante se
dispondrá la libertad de la víctima". Si la privación es legal, la segunda regla se aplica con los
criterios de la Corte Constitucional (I-269). -/
def ordenaLibertad (ilegitimaOArbitraria torturaOTratoInhumano : Bool) (t : TituloDePrivacion)
    (esLaMedidaAdecuada casoExcepcional : Bool) : Bool :=
  ilegitimaOArbitraria ||
    (torturaOTratoInhumano && libertadPorTortura t esLaMedidaAdecuada casoExcepcional)

theorem privacion_legitima_sin_tortura_no_libera (t : TituloDePrivacion) (a e : Bool) :
    ordenaLibertad false false t a e = false := rfl

/-- La privación ilegítima libera siempre, haya o no tortura. -/
theorem privacion_ilegitima_libera (tortura : Bool) (t : TituloDePrivacion) (a e : Bool) :
    ordenaLibertad true tortura t a e = true := rfl

/-- La tortura por sí sola no obliga a liberar: falta el juicio sobre la medida adecuada. -/
theorem tortura_no_libera_por_si_sola (t : TituloDePrivacion) (e : Bool) :
    ordenaLibertad false true t false e = false := by
  cases t <;> rfl

/-- Lo que libera a una persona condenada también liberaría a una procesada. -/
theorem condena_es_mas_exigente (a e : Bool) (h : libertadPorTortura .condena a e = true) :
    libertadPorTortura .medidaCautelar a e = true := by
  cases a <;> simp_all [libertadPorTortura]

/-- Art. 86, numeral 3: "Se presumirán ciertos los fundamentos alegados por la persona
accionante cuando la entidad pública requerida no demuestre lo contrario o no suministre
información." -/
def sonCiertos (entidadDemuestraLoContrario entidadSuministraInformacion : Bool) : Bool :=
  !(entidadDemuestraLoContrario && entidadSuministraInformacion)

/-- No basta con demostrar lo contrario: si la entidad no suministra información, los
fundamentos se presumen ciertos. -/
theorem sin_informacion_presume_ciertos :
    sonCiertos true false = true := rfl

/-- Art. 86, numeral 4: si la sentencia no se cumple "por parte de servidoras o servidores
públicos, la jueza o juez ordenará su destitución del cargo o empleo". Un particular
responde "en la ley". -/
def debeDestituir (servidorPublico incumple : Bool) : Bool := servidorPublico && incumple

theorem particular_no_se_destituye (incumple : Bool) : debeDestituir false incumple = false := rfl

example : debeDestituir true true = true := by decide

/-! ## Art. 76: debido proceso -/

/-- Art. 76, numeral 2: "Se presumirá la inocencia de toda persona, y será tratada como tal,
mientras no se declare su responsabilidad mediante resolución firme o sentencia ejecutoriada". -/
def esResponsable (resolucionFirme : Bool) : Bool := resolucionFirme

theorem sin_firmeza_no_hay_responsabilidad : esResponsable false = false := rfl

/-- Art. 76, numeral 4: "Las pruebas obtenidas o actuadas con violación de la Constitución o la
ley no tendrán validez alguna y carecerán de eficacia probatoria." -/
def pruebaValida (violoConstitucionOLey : Bool) : Bool := !violoConstitucionOLey

theorem prueba_ilicita_no_vale : pruebaValida true = false := rfl

/-- Art. 76, numeral 5: "se aplicará la menos rigurosa, aún cuando su promulgación sea posterior
a la infracción". La sanción se mide en un número; la menos rigurosa es la menor. -/
def sancionAplicable (sancionA sancionB : Nat) : Nat := min sancionA sancionB

theorem menos_rigurosa (a b : Nat) : sancionAplicable a b ≤ a ∧ sancionAplicable a b ≤ b :=
  ⟨Nat.min_le_left a b, Nat.min_le_right a b⟩

/-- El orden de las dos leyes no cambia cuál se aplica. -/
theorem orden_irrelevante (a b : Nat) : sancionAplicable a b = sancionAplicable b a :=
  Nat.min_comm a b

example : sancionAplicable 3 5 = 3 := by decide

/-- Art. 76, numeral 7, letra i: "Nadie podrá ser juzgado más de una vez por la misma causa y
materia." -/
def puedeJuzgarseDeNuevo (yaJuzgadoPorLaMismaCausa : Bool) : Bool := !yaJuzgadoPorLaMismaCausa

theorem non_bis_in_idem : puedeJuzgarseDeNuevo true = false := rfl

/-- Art. 76, numeral 7, letra l: "Los actos administrativos, resoluciones o fallos que no se
encuentren debidamente motivados se considerarán nulos." -/
def esNulo (motivado : Bool) : Bool := !motivado

theorem sin_motivacion_es_nulo : esNulo false = true := rfl

/-! ## Arts. 42, 51 y 91: asistencia humanitaria, privados de libertad y acceso a la información -/

/-- Art. 42: "Las niñas, niños, adolescentes, mujeres embarazadas, madres con hijas o hijos
menores, personas adultas mayores y personas con discapacidad recibirán asistencia humanitaria
preferente y especializada". -/
inductive GrupoAsistencia where
  | ninezYAdolescencia
  | embarazada
  | madreConHijosMenores
  | adultoMayor
  | discapacidad
  | otro
  deriving Repr, DecidableEq

def asistenciaPreferente : GrupoAsistencia → Bool
  | .otro => false
  | _ => true

theorem otro_grupo_sin_preferencia : asistenciaPreferente .otro = false := rfl

/-- Art. 51, numeral 1: "No ser sometidas a aislamiento como sanción disciplinaria." -/
def aislamientoDisciplinarioPermitido (comoSancionDisciplinaria : Bool) : Bool :=
  !comoSancionDisciplinaria

theorem sin_aislamiento_disciplinario : aislamientoDisciplinarioPermitido true = false := rfl

/-- Art. 51, numeral 6: tratamiento preferente para mujeres embarazadas o en lactancia,
adolescentes, personas adultas mayores, enfermas o con discapacidad. -/
def tratamientoPreferenteEnCarcel (embarazadaOLactancia adolescente adultoMayorOEnfermaODiscapacidad : Bool) : Bool :=
  embarazadaOLactancia || adolescente || adultoMayorOEnfermaODiscapacidad

theorem sin_grupo_sin_preferencia : tratamientoPreferenteEnCarcel false false false = false := rfl

/-- Art. 91: "El carácter reservado de la información deberá ser declarado con anterioridad a la
petición, por autoridad competente y de acuerdo con la ley." -/
def reservaOponible (declaradaAntesDeLaPeticion porAutoridadCompetente deAcuerdoConLaLey : Bool) :
    Bool :=
  declaradaAntesDeLaPeticion && porAutoridadCompetente && deAcuerdoConLaLey

theorem reserva_no_declarada_no_es_oponible (c l : Bool) : reservaOponible false c l = false := rfl

example : reservaOponible true true true = true := by decide
example : reservaOponible true true false = false := by decide

/-! ## Art. 66: derechos de libertad -/

/-- Art. 66, numeral 1: "El derecho a la inviolabilidad de la vida. No habrá pena de muerte." -/
def penaDeMuerteAdmitida : Bool := false

/-- Las obligaciones por las que alguien podría ser privado de libertad. -/
inductive Obligacion where
  | deuda
  | costas
  | multa
  | tributo
  | pensionAlimenticia
  | otra
  deriving Repr, DecidableEq

/-- Art. 66, numeral 29, letra c: "Que ninguna persona pueda ser privada de su libertad por
deudas, costas, multas, tributos, ni otras obligaciones, excepto el caso de pensiones
alimenticias." -/
def prisionPorIncumplimiento : Obligacion → Bool
  | .pensionAlimenticia => true
  | _ => false

/-- Las pensiones alimenticias son la única excepción a la prohibición de prisión por deudas
(Art. 66, numeral 29, letra c). El Art. 328 también las exceptúa para embargar la remuneración; el
Art. 371 exceptúa además las obligaciones con la institución aseguradora. -/
theorem unica_excepcion_es_alimentos (o : Obligacion) :
    prisionPorIncumplimiento o = true ↔ o = .pensionAlimenticia := by
  cases o <;> simp [prisionPorIncumplimiento]

/-- Art. 66, numeral 14: "La prohibición de salir del país sólo podrá ser ordenada por juez
competente." -/
def prohibicionDeSalidaValida (ordenadaPorJuezCompetente : Bool) : Bool :=
  ordenadaPorJuezCompetente

theorem prohibicion_administrativa_invalida : prohibicionDeSalidaValida false = false := rfl

/-- Art. 66, numeral 14: "Las personas extranjeras no podrán ser devueltas o expulsadas a un
país donde su vida, libertad, seguridad o integridad o la de sus familiares peligren" por las
causas que enumera; y "Se prohíbe la expulsión de colectivos de extranjeros". -/
def expulsionPermitida (peligraEnElPaisDeDestino colectiva : Bool) : Bool :=
  !peligraEnElPaisDeDestino && !colectiva

theorem expulsion_colectiva_prohibida (p : Bool) : expulsionPermitida p true = false := by
  cases p <;> rfl

/-- Art. 66, numeral 19: la recolección o difusión de datos personales "requerirán la
autorización del titular o el mandato de la ley". -/
def tratamientoDeDatosPermitido (autorizacionDelTitular mandatoDeLaLey : Bool) : Bool :=
  autorizacionDelTitular || mandatoDeLaLey

theorem sin_autorizacion_ni_ley : tratamientoDeDatosPermitido false false = false := rfl

/-- Art. 66, numeral 21: la correspondencia "no podrá ser retenida, abierta ni examinada,
excepto en los casos previstos en la ley, previa intervención judicial". Hacen falta las dos
condiciones. -/
def examenDeCorrespondenciaPermitido (casoPrevistoEnLaLey intervencionJudicial : Bool) : Bool :=
  casoPrevistoEnLaLey && intervencionJudicial

theorem ley_sin_juez_no_basta : examenDeCorrespondenciaPermitido true false = false := rfl

/-- Art. 66, numeral 22: "No se podrá ingresar en el domicilio de una persona, ni realizar
inspecciones o registros sin su autorización o sin orden judicial, salvo delito flagrante". -/
def ingresoAlDomicilioPermitido (autorizacion ordenJudicial delitoFlagrante : Bool) : Bool :=
  autorizacion || ordenJudicial || delitoFlagrante

theorem sin_nada_no_se_ingresa : ingresoAlDomicilioPermitido false false false = false := rfl

/-- El domicilio admite tres vías; la correspondencia exige ley y juez a la vez. Una orden
judicial sola abre el domicilio pero no la correspondencia. -/
theorem domicilio_menos_estricto_que_correspondencia :
    ingresoAlDomicilioPermitido false true false = true
      ∧ examenDeCorrespondenciaPermitido false true = false := ⟨rfl, rfl⟩

/-- Art. 66, numeral 23: "No se podrá dirigir peticiones a nombre del pueblo." -/
def peticionAdmisible (aNombreDelPueblo : Bool) : Bool := !aNombreDelPueblo

theorem peticion_a_nombre_del_pueblo : peticionAdmisible true = false := rfl

/-! ## Art. 79: extradición (texto de 2024) -/

/-- La clase de delito por el que se pide la extradición. -/
inductive DelitoExtradicion where
  | comun
  | politicoOConexo
  | terrorismo
  | contraLaHumanidad
  /-- Delito que un convenio internacional excluye de la excepción política. -/
  | excluidoPorConvenio
  deriving Repr, DecidableEq

/-- Art. 79: "La extradición se concederá por los jueces establecidos en la Ley, a solicitud de
autoridad competente, por delitos tipificados como tales por la legislación ecuatoriana y con la
condición de no aplicarse la pena de muerte y otras inhumanas, crueles o degradantes. No se
concederá la extradición por delitos políticos y conexos, con la exclusión del terrorismo, los
delitos contra la humanidad y otros establecidos en los convenios internacionales."

La nacionalidad de la persona no es un parámetro: desde 2024 un ecuatoriano puede ser
extraditado. -/
def extradicionConcedible (d : DelitoExtradicion)
    (tipificadoEnEcuador sinPenaDeMuerteNiInhumana solicitudDeAutoridadCompetente : Bool) :
    Bool :=
  d != .politicoOConexo && tipificadoEnEcuador && sinPenaDeMuerteNiInhumana
    && solicitudDeAutoridadCompetente

/-- Un delito político o conexo que ningún convenio excluye no da lugar a extradición. -/
theorem politico_no_se_extradita (t p s : Bool) :
    extradicionConcedible .politicoOConexo t p s = false := by
  simp [extradicionConcedible]

/-- El terrorismo sí, aunque tenga motivación política. -/
theorem terrorismo_se_extradita : extradicionConcedible .terrorismo true true true = true := rfl

/-- Si el Estado requirente aplicaría la pena de muerte, no hay extradición: es la misma
garantía que el Art. 66, numeral 1, da dentro del país. -/
theorem sin_extradicion_hacia_pena_de_muerte (d : DelitoExtradicion) (t s : Bool) :
    extradicionConcedible d t false s = false := by
  simp [extradicionConcedible]

/-! ## Art. 80: delitos imprescriptibles -/

/-- Los delitos que enumera el Art. 80, y `otro` para los que no nombra. -/
inductive DelitoInternacional where
  | genocidio
  | lesaHumanidad
  | crimenDeGuerra
  | desaparicionForzada
  | agresion
  | otro
  deriving Repr, DecidableEq

/-- Art. 80: "Las acciones y penas por delitos de genocidio, lesa humanidad, crímenes de guerra,
desaparición forzada de personas o crímenes de agresión a un Estado serán imprescriptibles." `false` dice solo que el Art. 80 no
nombra el delito: los Arts. 46, numeral 4, y 233 declaran imprescriptibles otros. -/
def imprescriptible : DelitoInternacional → Bool
  | .otro => false
  | _ => true

/-- Art. 80: "Ninguno de estos casos será susceptible de amnistía." -/
def noAmnistiable (d : DelitoInternacional) : Bool := imprescriptible d

/-- Los cinco delitos del Art. 80 no admiten amnistía. El texto no dice nada sobre otros delitos,
así que el modelo no concluye que los demás sí la admitan. -/
theorem imprescriptible_sin_amnistia (d : DelitoInternacional) (h : d ≠ .otro) :
    imprescriptible d = true ∧ noAmnistiable d = true := by
  cases d <;> simp_all [imprescriptible, noAmnistiable]

/-- Art. 80: "El hecho de que una de estas infracciones haya sido cometida por un subordinado no
eximirá de responsabilidad penal al superior que la ordenó ni al subordinado que la ejecutó." -/
def respondePenalmente (ordenoElDelito ejecutoElDelito : Bool) : Bool :=
  ordenoElDelito || ejecutoElDelito

theorem obediencia_no_exime : respondePenalmente false true = true := rfl
theorem orden_no_exime : respondePenalmente true false = true := rfl

/-! ## Art. 84: garantía normativa -/

/-- Art. 84: "En ningún caso, la reforma de la Constitución, las leyes, otras normas jurídicas ni
los actos del poder público atentarán contra los derechos que reconoce la Constitución." -/
def normaAdmisible (atentaContraDerechos : Bool) : Bool := !atentaContraDerechos

theorem ni_la_reforma_constitucional_puede_atentar : normaAdmisible true = false := rfl

/-! ## Art. 88: acción de protección -/

/-- De dónde viene la vulneración. -/
inductive OrigenVulneracion where
  | autoridadPublicaNoJudicial
  | politicaPublica
  | particular
  | autoridadJudicial
  deriving Repr, DecidableEq

/-- Art. 88: la acción de protección procede contra "actos u omisiones de cualquier autoridad
pública no judicial; contra políticas públicas cuando supongan la privación del goce o
ejercicio de los derechos constitucionales; y cuando la violación proceda de una persona
particular, si la violación del derecho provoca daño grave, si presta servicios públicos
impropios, si actúa por delegación o concesión, o si la persona afectada se encuentra en estado
de subordinación, indefensión o discriminación".

`privaDelGoce` se usa solo para las políticas públicas; `condicionDelParticular` agrupa las
cuatro situaciones del particular. Contra una autoridad judicial la vía es la acción
extraordinaria de protección (Art. 94). -/
def procedeAccionDeProteccion (o : OrigenVulneracion) (privaDelGoce condicionDelParticular : Bool) :
    Bool :=
  match o with
  | .autoridadPublicaNoJudicial => true
  | .politicaPublica => privaDelGoce
  | .particular => condicionDelParticular
  | .autoridadJudicial => false

theorem no_procede_contra_jueces (p c : Bool) :
    procedeAccionDeProteccion .autoridadJudicial p c = false := rfl

theorem particular_sin_condicion (p : Bool) :
    procedeAccionDeProteccion .particular p false = false := rfl

/-! ## Art. 90: privación de libertad en lugar desconocido -/

/-- Art. 90: "Cuando se desconozca el lugar de la privación de libertad y existan indicios sobre
la intervención de algún funcionario público o cualquier otro agente del Estado, o de personas que
actúen con su autorización, apoyo o aquiescencia", el juez convocará "al máximo representante de la
Policía Nacional y al ministro competente". -/
def convocaAPoliciaYMinistro (lugarDesconocido indiciosDeAgenteEstatal indiciosDePersonasAutorizadas : Bool) : Bool :=
  lugarDesconocido && (indiciosDeAgenteEstatal || indiciosDePersonasAutorizadas)

theorem lugar_conocido_sin_convocatoria (i j : Bool) :
    convocaAPoliciaYMinistro false i j = false := by
  cases i <;> cases j <;> rfl

/-! ## Arts. 93 y 94: acciones ante la Corte Constitucional -/

/-- Art. 93: la acción por incumplimiento procede "cuando la norma o decisión cuyo cumplimiento
se persigue contenga una obligación de hacer o no hacer clara, expresa y exigible". -/
def procedeIncumplimiento (clara expresa exigible : Bool) : Bool := clara && expresa && exigible

theorem obligacion_no_exigible : procedeIncumplimiento true true false = false := rfl

/-- Art. 94: la acción extraordinaria de protección "procederá contra sentencias o autos
definitivos en los que se haya violado por acción u omisión derechos reconocidos en la
Constitución". Además: "El recurso procederá cuando se hayan agotado los recursos ordinarios y
extraordinarios dentro del término legal, a menos que la falta de interposición de estos
recursos no fuera atribuible a la negligencia de la persona titular del derecho constitucional
vulnerado." -/
def procedeExtraordinaria
    (sentenciaOAutoDefinitivo violoDerechos agotoLosRecursos faltaPorNegligenciaPropia : Bool) :
    Bool :=
  sentenciaOAutoDefinitivo && violoDerechos && (agotoLosRecursos || !faltaPorNegligenciaPropia)

/-- Quien no agotó los recursos por su propia negligencia no puede acudir a la Corte. -/
theorem negligencia_cierra_la_via : procedeExtraordinaria true true false true = false := rfl

/-- Si la falta de recursos no es culpa del titular, la vía sigue abierta. -/
theorem sin_negligencia_procede : procedeExtraordinaria true true false false = true := rfl

/-- Un auto que no es definitivo nunca abre la acción extraordinaria. -/
theorem auto_no_definitivo (v a n : Bool) : procedeExtraordinaria false v a n = false := rfl


/-! ## Art. 11: principios del ejercicio de los derechos -/

/-- Art. 11, numeral 3: "Para el ejercicio de los derechos y las garantías constitucionales no se
exigirán condiciones o requisitos que no estén establecidos en la Constitución o la ley." -/
def requisitoExigibleParaDerecho (loEstableceLaConstitucion loEstableceLaLey : Bool) : Bool :=
  loEstableceLaConstitucion || loEstableceLaLey

theorem requisito_de_la_autoridad_no_se_exige : requisitoExigibleParaDerecho false false = false := rfl

theorem requisito_legal_se_exige : requisitoExigibleParaDerecho false true = true := rfl

/-- Art. 11, numeral 8: "Será inconstitucional cualquier acción u omisión de carácter regresivo
que disminuya, menoscabe o anule injustificadamente el ejercicio de los derechos." -/
def regresividadInconstitucional (disminuyeElEjercicio estaJustificado : Bool) : Bool :=
  disminuyeElEjercicio && !estaJustificado

theorem regresion_justificada_no_es_inconstitucional :
    regresividadInconstitucional true true = false := rfl

theorem regresion_injustificada_es_inconstitucional :
    regresividadInconstitucional true false = true := rfl

/-! ## Art. 92. Solicitud previa en el hábeas data

Se evalúa cada pretensión por separado. El modelo recibe la calificación jurídica de la
pretensión y los hechos sobre la respuesta del custodio. No decide el fondo de la acción
ni fija un plazo para que el silencio constituya negativa tácita (I-257). -/

/-- Las tres vías del Art. 50 de la LOGJCC. La tercera supone que ya se ha establecido
el supuesto de su numeral 3, incluidas sus excepciones. -/
inductive PretensionDatos where
  | acceso
  | actualizacionRectificacionEliminacionOAnulacion
  | usoIndebidoArt50Num3
  deriving Repr, DecidableEq

/-- La negativa tácita requiere falta de respuesta oportuna ya determinada.
Una solicitud pendiente por sí sola no permite inferirla. -/
inductive TramiteDatos where
  | sinSolicitud
  | atendidaIntegramente
  | pendiente
  | negativaExpresa
  | negativaTacita
  deriving Repr, DecidableEq

inductive RequisitoPrevioDatos where
  | cumplido
  | noCumplido
  | indeterminado
  | noExigible
  deriving Repr, DecidableEq

/-- Art. 92. "Si no se atendiera su solicitud, ésta podrá acudir a la jueza o juez."
Se consideran las sentencias 55-14-JD/20 y 1226-20-EP/24, párrs. 16 a 18 (I-257). -/
def requisitoPrevioHabeasData (pretension : PretensionDatos) (tramite : TramiteDatos) :
    RequisitoPrevioDatos :=
  match pretension, tramite with
  | .usoIndebidoArt50Num3, _ => .noExigible
  | _, .negativaExpresa | _, .negativaTacita => .cumplido
  | _, .pendiente => .indeterminado
  | _, .sinSolicitud | _, .atendidaIntegramente => .noCumplido

theorem solo_uso_indebido_exime (p : PretensionDatos) (t : TramiteDatos) :
    requisitoPrevioHabeasData p t = .noExigible ↔ p = .usoIndebidoArt50Num3 := by
  cases p <;> cases t <;> simp [requisitoPrevioHabeasData]

theorem requisito_datos_cumplido_iff (p : PretensionDatos) (t : TramiteDatos) :
    requisitoPrevioHabeasData p t = .cumplido ↔
      p ≠ .usoIndebidoArt50Num3 ∧ (t = .negativaExpresa ∨ t = .negativaTacita) := by
  cases p <;> cases t <;> simp [requisitoPrevioHabeasData]

example : requisitoPrevioHabeasData .acceso .sinSolicitud = .noCumplido := by decide
example : requisitoPrevioHabeasData .acceso .negativaExpresa = .cumplido := by decide
example : requisitoPrevioHabeasData .actualizacionRectificacionEliminacionOAnulacion
    .negativaTacita = .cumplido := by decide
example : requisitoPrevioHabeasData .acceso .pendiente = .indeterminado := by decide
example : requisitoPrevioHabeasData .usoIndebidoArt50Num3 .sinSolicitud = .noExigible := by decide
example : requisitoPrevioHabeasData .acceso .atendidaIntegramente = .noCumplido := by decide

/-! ## Art. 18: acceso a la información pública -/

/-- Quién tiene la información que se pide. -/
inductive PoseedorDeInformacion where
  | entidadPublica
  /-- Entidad privada que maneja fondos del Estado o realiza funciones públicas. -/
  | privadaConFondosOFunciones
  | privadaSinVinculo
  deriving Repr, DecidableEq

/-- Art. 18, numeral 2: toda persona tiene derecho a "Acceder libremente a la información
generada en entidades públicas, o en las privadas que manejen fondos del Estado o realicen
funciones públicas." -/
def sujetaAlAcceso : PoseedorDeInformacion → Bool
  | .privadaSinVinculo => false
  | _ => true

/-- Art. 18, numeral 2: "No existirá reserva de información excepto en los casos expresamente
establecidos en la ley. En caso de violación a los derechos humanos, ninguna entidad pública
negará la información." La segunda oración nombra solo a la entidad pública (I-260). -/
def puedeNegarInformacion (p : PoseedorDeInformacion)
    (reservaExpresaEnLaLey violacionDeDerechosHumanos : Bool) : Bool :=
  match p with
  | .entidadPublica => reservaExpresaEnLaLey && !violacionDeDerechosHumanos
  | .privadaConFondosOFunciones => reservaExpresaEnLaLey
  | .privadaSinVinculo => true

/-- Sin una ley que la reserve, la información sujeta al acceso no se niega. -/
theorem sin_ley_no_hay_reserva (p : PoseedorDeInformacion) (v : Bool)
    (h : sujetaAlAcceso p = true) : puedeNegarInformacion p false v = false := by
  cases p <;> simp_all [sujetaAlAcceso, puedeNegarInformacion]

/-- Ante una violación de derechos humanos, ni la reserva legal permite a una entidad pública
negar la información. -/
theorem derechos_humanos_levantan_la_reserva (r : Bool) :
    puedeNegarInformacion .entidadPublica r true = false := by
  simp [puedeNegarInformacion]

/-- Una reserva que cumple el Art. 91 (declarada antes de la petición y por autoridad
competente) tampoco basta en ese caso: el Art. 18 no la exceptúa. -/
theorem reserva_oponible_cede_ante_derechos_humanos :
    reservaOponible true true true = true
      ∧ puedeNegarInformacion .entidadPublica (reservaOponible true true true) true = false := by
  decide

/-! ## Art. 41: asilo y refugio -/

/-- Art. 41: "No se aplicará a las personas solicitantes de asilo o refugio sanciones penales
por el hecho de su ingreso o de su permanencia en situación de irregularidad." La excepción
cubre solo ese hecho: otro delito se juzga como cualquiera. -/
def sancionPenalVedadaPorArt41 (solicitaAsiloORefugio porIngresoOPermanenciaIrregular : Bool) :
    Bool :=
  solicitaAsiloORefugio && porIngresoOPermanenciaIrregular

theorem otro_delito_no_queda_cubierto (s : Bool) :
    sancionPenalVedadaPorArt41 s false = false := by
  cases s <;> rfl

example : sancionPenalVedadaPorArt41 true true = true := by decide

/-! ## Art. 87: medidas cautelares -/

/-- Art. 87: "Se podrán ordenar medidas cautelares conjunta o independientemente de las acciones
constitucionales de protección de derechos, con el objeto de evitar o hacer cesar la violación o
amenaza de violación de un derecho." Que haya o no otra acción no cambia la respuesta. -/
def cautelarConstitucional (violacion amenaza _conOtraAccion : Bool) : Bool :=
  violacion || amenaza

theorem cautelar_no_depende_de_otra_accion (v a c c' : Bool) :
    cautelarConstitucional v a c = cautelarConstitucional v a c' := rfl

theorem sin_violacion_ni_amenaza_no_hay_cautelar (c : Bool) :
    cautelarConstitucional false false c = false := rfl

/-! ## Art. 99: acción ciudadana -/

/-- Cómo se presenta la acción ciudadana. -/
inductive FormaAccionCiudadana where
  | individual
  | enRepresentacionDeLaColectividad
  deriving Repr, DecidableEq

/-- Art. 99: "La acción ciudadana se ejercerá en forma individual o en representación de la
colectividad, cuando se produzca la violación de un derecho o la amenaza de su afectación". -/
def procedeAccionCiudadana (_forma : FormaAccionCiudadana) (violacion amenaza : Bool) : Bool :=
  violacion || amenaza

/-- La acción ciudadana y las medidas cautelares se abren con los mismos hechos: basta la
amenaza. -/
theorem accion_ciudadana_mismos_hechos_que_cautelar (f : FormaAccionCiudadana) (v a c : Bool) :
    procedeAccionCiudadana f v a = cautelarConstitucional v a c := rfl

end LeyesEcuador.Constitucion
