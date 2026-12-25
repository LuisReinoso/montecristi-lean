import LeyesEcuador.Constitucion.Garantias

/-!
# Normas comunes de las garantías jurisdiccionales (LOGJCC, Arts. 8, 10, 13 a 16, 18, 22, 24 y 25)

Autor: Daniel Sánchez

Los plazos del trámite de primera instancia (calificación, audiencia, sentencia), los tiempos
de intervención en la audiencia, la presunción de los hechos, la apelación y la selección de
sentencias por la Corte Constitucional. Valen para la acción de protección, el hábeas corpus,
el acceso a la información pública, el hábeas data, la acción por incumplimiento y la acción
extraordinaria de protección, salvo regla especial (Art. 6).

Los plazos se reciben ya contados en la unidad que fija cada artículo (horas, días, días
hábiles); el modelo no decide qué días son hábiles y el último día del plazo está dentro de él
(I-1101).

El referéndum del 21-IV-2024 (R.O.-S. 554, 9-V-2024) reformó el Art. 24 para que la apelación la
conozca la Sala Especializada de lo Constitucional de la Corte Provincial. Las frases citadas
aquí del Art. 24 (los tres días hábiles y los dos términos de ocho días) son iguales en el
texto anterior y en el reformado.
-/

namespace LeyesEcuador.LOGJCC

/-! ## Plazos -/

/-- Un acto está dentro de un plazo si se cumple a más tardar el último día (u hora) del plazo
(I-1101). -/
def dentroDe (limite transcurrido : Nat) : Bool := decide (transcurrido ≤ limite)

/-- Un plazo más largo admite todo lo que admite uno más corto. -/
theorem dentroDe_mono {a b t : Nat} (hab : a ≤ b) (h : dentroDe a t = true) :
    dentroDe b t = true := by
  simp only [dentroDe, decide_eq_true_eq] at *
  omega

/-- Lo que está dentro del plazo sigue dentro si se hizo antes. -/
theorem dentroDe_antes {l s t : Nat} (hst : s ≤ t) (h : dentroDe l t = true) :
    dentroDe l s = true := by
  simp only [dentroDe, decide_eq_true_eq] at *
  omega

/-! ## Art. 8: normas comunes a todo procedimiento -/

/-- Art. 8, numeral 6: "Un mismo afectado no podrá presentar más de una vez la demanda de
violación de derechos contra las mismas personas, por las mismas acciones u omisiones, y con la
misma pretensión." Una demanda repetida es la que coincide en las tres cosas. -/
def demandaRepetida (mismasPersonas mismasAccionesUOmisiones mismaPretension : Bool) : Bool :=
  mismasPersonas && mismasAccionesUOmisiones && mismaPretension

/-- Basta con que cambie la pretensión para que no sea la misma demanda. -/
theorem otra_pretension_no_repite (p a : Bool) : demandaRepetida p a false = false := by
  cases p <;> cases a <;> rfl

/-- Art. 8, numeral 7: "No se requerirá el patrocinio de una abogada o abogado para proponer la
acción ni para apelar." -/
def requierePatrocinio : Bool := false

/-- Art. 8, numeral 8: "Los autos de inadmisión y las sentencias son apelables ante la Corte
Provincial." -/
inductive DecisionPrimeraInstancia where
  | autoDeInadmision
  | sentencia
  /-- Art. 15: auto que aprueba el allanamiento y el acuerdo reparatorio. -/
  | autoQueApruebaAcuerdoReparatorio
  /-- Art. 33: resolución sobre medidas cautelares. -/
  | resolucionDeMedidasCautelares
  deriving Repr, DecidableEq

/-- Art. 15: "No se podrá apelar el auto definitivo que aprueba el allanamiento y acuerdo
reparatorio." Art. 33: sobre las medidas cautelares "no se podrá interponer recurso de
apelación". -/
def apelable : DecisionPrimeraInstancia → Bool
  | .autoDeInadmision => true
  | .sentencia => true
  | .autoQueApruebaAcuerdoReparatorio => false
  | .resolucionDeMedidasCautelares => false

/-! ## Arts. 10 y 13: demanda y calificación -/

/-- Art. 10: "Si la demanda no contiene los elementos anteriores, se dispondrá que se la
complete en el término de tres días." -/
def diasParaCompletarLaDemanda : Nat := 3

/-- Qué pasa con una demanda que no tenía los elementos del Art. 10. -/
inductive DestinoDemandaIncompleta where
  /-- Todavía está corriendo el término para completarla. -/
  | esperarCompletar
  | tramitar
  /-- El artículo no dice qué pasa con la demanda incompleta sin vulneración grave. -/
  | sinReglaExpresa
  deriving Repr, DecidableEq

/-- Art. 10: "Transcurrido este término, si la demanda está incompleta y del relato se
desprende que hay una vulneración de derechos grave, la jueza o juez deberá tramitarla y
subsanar la omisión de los requisitos que estén a su alcance". -/
def destinoDemandaIncompleta (diasDesdeLaOrden : Nat) (completada vulneracionGrave : Bool) :
    DestinoDemandaIncompleta :=
  if completada then .tramitar
  else if dentroDe diasParaCompletarLaDemanda diasDesdeLaOrden then .esperarCompletar
  else if vulneracionGrave then .tramitar
  else .sinReglaExpresa

/-- Con una vulneración grave, la demanda incompleta se tramita igual al vencer el término. -/
theorem grave_se_tramita (d : Nat) (h : 3 < d) :
    destinoDemandaIncompleta d false true = .tramitar := by
  simp only [destinoDemandaIncompleta, dentroDe, diasParaCompletarLaDemanda]
  have : ¬ d ≤ 3 := by omega
  simp [this]

/-- Art. 13: "La jueza o juez calificará la demanda dentro de las veinticuatro horas siguientes
a su presentación." -/
def horasParaCalificar : Nat := 24

/-- Art. 13, numeral 2: la audiencia "no podrá fijarse en un término mayor de tres días desde
la fecha en que se calificó la demanda." -/
def diasHastaLaAudiencia : Nat := 3

/-- Art. 15, numeral 3: el juez "dictará sentencia en la misma audiencia, y la notificará por
escrito dentro de las cuarenta y ocho horas siguientes." -/
def horasParaNotificarLaSentencia : Nat := 48

/-- Tiempos de un proceso de garantías en primera instancia. -/
structure TramitePrimeraInstancia where
  /-- Horas desde la presentación hasta la calificación. -/
  horasHastaCalificar : Nat
  /-- Días desde la calificación hasta la audiencia. -/
  diasHastaAudiencia : Nat
  /-- Horas desde el fin de la audiencia hasta la notificación escrita. -/
  horasHastaNotificar : Nat
  /-- La sentencia verbal se dictó en la misma audiencia. -/
  sentenciaEnAudiencia : Bool
  deriving Repr

/-- Arts. 13 y 15: el trámite cumple los tres plazos y la sentencia se dicta en la audiencia. -/
def tramiteEnPlazo (t : TramitePrimeraInstancia) : Bool :=
  dentroDe horasParaCalificar t.horasHastaCalificar
    && dentroDe diasHastaLaAudiencia t.diasHastaAudiencia
    && t.sentenciaEnAudiencia
    && dentroDe horasParaNotificarLaSentencia t.horasHastaNotificar

/-- Horas que pasan, a lo sumo, desde la presentación hasta la sentencia notificada por
escrito, sin suspender la audiencia para practicar pruebas. Como en estas acciones "Serán
hábiles todos los días y horas" (Art. 8, numeral 3), un día cuenta como 24 horas (I-1101). -/
def horasMaximasPrimeraInstancia : Nat :=
  horasParaCalificar + diasHastaLaAudiencia * 24 + horasParaNotificarLaSentencia

/-- Son seis días: uno para calificar, tres hasta la audiencia y dos para notificar. -/
theorem seis_dias_en_primera_instancia : horasMaximasPrimeraInstancia = 6 * 24 := rfl

/-- Un trámite en plazo no pasa de seis días entre la demanda y la sentencia escrita. -/
theorem tramite_en_plazo_acotado (t : TramitePrimeraInstancia) (h : tramiteEnPlazo t = true) :
    t.horasHastaCalificar + t.diasHastaAudiencia * 24 + t.horasHastaNotificar
      ≤ horasMaximasPrimeraInstancia := by
  simp only [tramiteEnPlazo, dentroDe, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [horasMaximasPrimeraInstancia, horasParaCalificar, diasHastaLaAudiencia,
    horasParaNotificarLaSentencia] at *
  omega

example : tramiteEnPlazo ⟨24, 3, 48, true⟩ = true := by decide
example : tramiteEnPlazo ⟨24, 4, 0, true⟩ = false := by decide
example : tramiteEnPlazo ⟨1, 1, 1, false⟩ = false := by decide

/-! ## Art. 14: tiempos de la audiencia -/

/-- Quién interviene en la audiencia. -/
inductive Interviniente where
  | accionanteOAfectado
  | accionado
  | terceroInteresado
  deriving Repr, DecidableEq

/-- Art. 14: "El accionante y la persona afectada tendrán hasta veinte minutos para intervenir
y diez minutos para replicar; de igual modo, las entidades o personas accionadas, tendrán
derecho al mismo tiempo." De los terceros: "Si son terceros interesados, y la jueza o el juez lo
autoriza, tendrán derecho a intervenir diez minutos." Minutos de intervención y de réplica; el
tercero no tiene réplica y sin autorización no interviene (I-1102). -/
def minutosDeIntervencion (i : Interviniente) (autorizado : Bool) : Nat × Nat :=
  match i with
  | .accionanteOAfectado => (20, 10)
  | .accionado => (20, 10)
  | .terceroInteresado => if autorizado then (10, 0) else (0, 0)

/-- Las partes tienen el mismo tiempo: igualdad de armas. -/
theorem partes_con_igual_tiempo (a b : Bool) :
    minutosDeIntervencion .accionanteOAfectado a = minutosDeIntervencion .accionado b := rfl

/-- Nadie habla más de treinta minutos en total. -/
theorem a_lo_sumo_media_hora (i : Interviniente) (a : Bool) :
    (minutosDeIntervencion i a).1 + (minutosDeIntervencion i a).2 ≤ 30 := by
  cases i <;> cases a <;> decide

/-! ## Art. 16: pruebas y presunción de los hechos -/

/-- Art. 16: el término para practicar pruebas "no será mayor de ocho días y por una sola
vez", salvo ampliación justificada por la complejidad de las pruebas. -/
def diasParaPracticarPruebas : Nat := 8

/-- Art. 16: "Se presumirán ciertos los hechos de la demanda cuando la entidad pública
accionada no demuestre lo contrario o no suministre la información solicitada, siempre que de
otros elementos de convicción no resulte una conclusión contraria." -/
def hechosPresumidosEntidadPublica
    (demuestraLoContrario suministraInformacion conclusionContraria : Bool) : Bool :=
  !(demuestraLoContrario && suministraInformacion) && !conclusionContraria

/-- Art. 16: "En los casos en que la persona accionada sea un particular, se presumirán ciertos
los hechos cuando se trate de discriminación o violaciones a los derechos del ambiente o de la
naturaleza." -/
def hechosPresumidosParticular (discriminacion ambienteONaturaleza : Bool) : Bool :=
  discriminacion || ambienteONaturaleza

/-- La ley no presume más que la Constitución: si la LOGJCC presume ciertos los hechos frente a
una entidad pública, también lo hace el Art. 86, numeral 3, de la Constitución. -/
theorem presuncion_dentro_de_la_constitucion (d s c : Bool)
    (h : hechosPresumidosEntidadPublica d s c = true) : Constitucion.sonCiertos d s = true := by
  cases d <;> cases s <;> cases c <;> simp_all [hechosPresumidosEntidadPublica,
    Constitucion.sonCiertos]

/-- Sin otros elementos que lleven a una conclusión contraria, la ley y la Constitución dicen
lo mismo. -/
theorem presuncion_igual_a_la_constitucion (d s : Bool) :
    hechosPresumidosEntidadPublica d s false = Constitucion.sonCiertos d s := by
  cases d <;> cases s <;> rfl

/-- La única diferencia: otros elementos de convicción pueden desvirtuar la presunción
constitucional. -/
example : hechosPresumidosEntidadPublica false false true = false
    ∧ Constitucion.sonCiertos false false = true := ⟨rfl, rfl⟩

/-! ## Art. 18: audiencia de reparación -/

/-- Art. 18: el juez "podrá convocar a nueva audiencia para tratar exclusivamente sobre la
reparación, que deberá realizarse dentro del término de ocho días." -/
def diasParaAudienciaDeReparacion : Nat := 8

/-- El término de la audiencia de reparación es igual al de las pruebas del Art. 16. -/
theorem reparacion_y_pruebas_ocho_dias :
    diasParaAudienciaDeReparacion = diasParaPracticarPruebas := rfl

/-! ## Art. 22: incumplimiento por servidores públicos -/

/-- Qué ordena el juez cuando un servidor público incumple una sentencia. -/
inductive OrdenPorIncumplimiento where
  | iniciarProcedimientoDeDestitucion
  | ninguna
  deriving Repr, DecidableEq

/-- Art. 22, numeral 4: "En caso de que servidoras o servidores públicos incumplieran una
sentencia o acuerdo reparatorio, la jueza o juez ordenará el inicio del procedimiento para su
eventual destitución." -/
def ordenPorIncumplimiento (servidorPublico incumple : Bool) : OrdenPorIncumplimiento :=
  if servidorPublico && incumple then .iniciarProcedimientoDeDestitucion else .ninguna

/-- La ley actúa en los mismos casos que el Art. 86, numeral 4, de la Constitución
(`debeDestituir`), pero ordena iniciar un procedimiento en lugar de destituir directamente
(I-1103). -/
theorem mismos_casos_que_la_constitucion (s i : Bool) :
    ordenPorIncumplimiento s i = .iniciarProcedimientoDeDestitucion
      ↔ Constitucion.debeDestituir s i = true := by
  cases s <;> cases i <;> simp [ordenPorIncumplimiento, Constitucion.debeDestituir]

/-! ## Art. 24: apelación -/

/-- Art. 24: "Las partes podrán apelar en la misma audiencia o hasta tres días hábiles después
de haber sido notificadas por escrito." -/
def diasHabilesParaApelar : Nat := 3

def apelacionATiempo (enLaAudiencia : Bool) (diasHabilesDesdeLaNotificacion : Nat) : Bool :=
  enLaAudiencia || dentroDe diasHabilesParaApelar diasHabilesDesdeLaNotificacion

example : apelacionATiempo false 3 = true := by decide
example : apelacionATiempo false 4 = false := by decide
example : apelacionATiempo true 30 = true := by decide

/-- Art. 24: "La interposición del recurso no suspende la ejecución de la sentencia, cuando el
apelante fuere la persona o entidad accionada." Si apela el accionante el artículo no dice
nada: el modelo responde `none`. -/
def apelacionSuspendeEjecucion (apelanteEsElAccionado : Bool) : Option Bool :=
  if apelanteEsElAccionado then some false else none

/-- Art. 24: la Corte Provincial "resolverá por el mérito del expediente en el término de ocho
días". Si ordena pruebas, la audiencia "deberá realizarse dentro de los siguientes ocho días
hábiles; en estos casos, el término se suspende y corre a partir de la audiencia." -/
def diasParaResolverLaApelacion : Nat := 8

def diasHabilesParaAudienciaEnApelacion : Nat := 8

/-- Días de término que lleva corridos la Corte Provincial. Con audiencia, solo cuentan los días
desde la audiencia. -/
def terminoCorridoEnApelacion (diasDesdeQueAvocaConocimiento : Nat)
    (diasDesdeLaAudiencia : Option Nat) : Nat :=
  match diasDesdeLaAudiencia with
  | none => diasDesdeQueAvocaConocimiento
  | some d => d

def apelacionResueltaATiempo (diasDesdeQueAvocaConocimiento : Nat)
    (diasDesdeLaAudiencia : Option Nat) : Bool :=
  dentroDe diasParaResolverLaApelacion
    (terminoCorridoEnApelacion diasDesdeQueAvocaConocimiento diasDesdeLaAudiencia)

/-- La audiencia reinicia el término: diez días después de avocar conocimiento todavía se está
a tiempo si la audiencia fue hace ocho. -/
example : apelacionResueltaATiempo 10 none = false := by decide
example : apelacionResueltaATiempo 10 (some 8) = true := by decide

/-! ## Art. 25: selección de sentencias por la Corte Constitucional -/

/-- Art. 25, numeral 1: las sentencias ejecutoriadas "serán remitidas en el término de tres
días contados a partir de su ejecutoría a la Corte Constitucional". -/
def diasParaRemitirALaCorte : Nat := 3

/-- Art. 25, numeral 6: "En caso de que la sentencia no haya sido seleccionada dentro del
término de veinte días desde su recepción en la Corte Constitucional, se entiende excluida de
la revisión." -/
def diasParaSeleccionar : Nat := 20

def excluidaDeRevision (seleccionada : Bool) (diasDesdeLaRecepcion : Nat) : Bool :=
  !seleccionada && !dentroDe diasParaSeleccionar diasDesdeLaRecepcion

/-- Art. 25, numeral 8: "La Corte dictará sentencia en los casos seleccionados dentro del
término de cuarenta días siguientes a su selección." -/
def diasParaSentenciaDeRevision : Nat := 40

/-- Una sentencia seleccionada nunca queda excluida. -/
theorem seleccionada_no_excluida (d : Nat) : excluidaDeRevision true d = false := rfl

/-- Mientras corre el término de veinte días, ninguna sentencia queda excluida. -/
theorem no_excluida_antes_de_veinte (s : Bool) {d : Nat} (h : d ≤ 20) :
    excluidaDeRevision s d = false := by
  simp [excluidaDeRevision, dentroDe, diasParaSeleccionar, h]

/-- Desde la ejecutoría, la sentencia más tardía en la revisión llega a los 63 días de
término: 3 para remitirla, 20 para seleccionarla y 40 para resolver. Es la suma de los términos,
no un máximo sin excepciones: la Corte los declara inaplicables en algunos casos, como cuando el
daño subsiste y no se ha reparado (I-1115). -/
theorem revision_a_lo_sumo :
    diasParaRemitirALaCorte + diasParaSeleccionar + diasParaSentenciaDeRevision = 63 := rfl

end LeyesEcuador.LOGJCC
