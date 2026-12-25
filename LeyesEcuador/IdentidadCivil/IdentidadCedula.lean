import LeyesEcuador.IdentidadCivil.IdentidadNombres
import LeyesEcuador.CodigoCivil.Plazos
import LeyesEcuador.Constitucion.DerechosPoliticos
import LeyesEcuador.COIP.COIPEvidenciasCooperacion

/-!
# La cédula de identidad (LOGIDC, Arts. 87, 88, 89, 90, 92, 93, 94, 95 y 97)

Autor: Daniel Sánchez

Cuánto dura la cédula, cuándo hay que renovarla o actualizarla, quién debe tenerla, cuándo
deja de valer y qué puede cambiar el titular en ella. Las multas están en
`IdentidadMultas.lean`.

La Ley Reformatoria (R.O.-S. 517, 13-III-2024) tiene una disposición general, la tercera, que
los consolidados no recogen: quien cambia sus nombres o apellidos debe actualizar la cédula en
30 días o pierde el cambio. El Art. 89 da un año para lo mismo. Se cita junto con el Art. 89.

Dos sentencias cambian el Art. 94. La 4-24-CN/26 (R.O. E.C. 183, 25-III-2026) permite a
adolescentes rectificar la mención de sexo o género con condiciones, con efecto en casos
análogos. La 4-23-IN/26 (R.O. E.C. 341, 23-XI-2026) permitirá ocultar la discapacidad, con
efecto diferido seis meses.

Por la emergencia del fenómeno de El Niño, el Registro Civil reconoce de manera temporal las
cédulas expiradas de las personas afectadas (Resoluciones 009 y 010-DIGERCIC-CGAJ-DPyN-2026,
R.O.-S. 434 y 436, 22 y 24-XII-2026). Es una medida administrativa y no está en el modelo.
-/

namespace LeyesEcuador.IdentidadCivil

open CodigoCivil

/-! ## Arts. 88 y 90: vigencia y renovación -/

/-- Art. 88: "La cédula de identidad tendrá el tiempo de vigencia de diez años contados a partir de su
expedición." Último día en que está vigente. -/
def ultimoDiaDeVigencia (expedicion : Fecha) : Fecha := finPlazoAnios expedicion 10

def cedulaVigente (expedicion hoy : Fecha) : Bool :=
  actoEnPlazo (ultimoDiaDeVigencia expedicion) hoy

/-- Una cédula del 25 de diciembre de 2016 sirve todavía el 25 de diciembre de 2026 y ya no el
26. -/
example : cedulaVigente ⟨2016, 12, 25⟩ ⟨2026, 12, 25⟩ = true ∧
    cedulaVigente ⟨2016, 12, 25⟩ ⟨2026, 12, 26⟩ = false := by decide

/-- Días que pasaron desde que venció la cédula; cero si sigue vigente. -/
def diasVencida (expedicion hoy : Fecha) : Nat := diasEntre (ultimoDiaDeVigencia expedicion) hoy

/-- La cédula está vigente si y solo si no tiene ni un día de vencida. -/
theorem vigente_iff_sin_dias (e h : Fecha) :
    cedulaVigente e h = true ↔ diasVencida e h = 0 := by
  simp only [cedulaVigente, actoEnPlazo, diasVencida, diasEntre, decide_eq_true_eq]
  omega

/-- Art. 90: vencida la cédula, "su titular, en el plazo de treinta días, deberá efectuar el proceso de
renovación." Días de retraso después de esos treinta. -/
def diasDeRetrasoEnRenovar (expedicion hoy : Fecha) : Nat := diasVencida expedicion hoy - 30

/-- Durante treinta días la cédula ya no vale y todavía no hay retraso: el plazo para renovar no
prolonga la vigencia. -/
theorem treinta_dias_sin_cedula_valida (e h : Fecha) (h1 : 1 ≤ diasVencida e h)
    (h2 : diasVencida e h ≤ 30) :
    cedulaVigente e h = false ∧ diasDeRetrasoEnRenovar e h = 0 := by
  constructor
  · cases hv : cedulaVigente e h
    · rfl
    · have := (vigente_iff_sin_dias e h).mp hv
      omega
  · simp only [diasDeRetrasoEnRenovar]
    omega

example : diasDeRetrasoEnRenovar ⟨2016, 11, 25⟩ ⟨2026, 12, 25⟩ = 0 ∧
    diasDeRetrasoEnRenovar ⟨2016, 11, 25⟩ ⟨2026, 12, 26⟩ = 1 := by decide

/-- Art. 90: "En el caso de pérdida o robo, se deberá presentar la denuncia respectiva interpuesta ante el
órgano competente." Para renovar por vencimiento no se pide. -/
def documentosParaRenovar (perdidaORobo denuncia : Bool) : Bool := !perdidaORobo || denuncia

example : documentosParaRenovar false false = true ∧ documentosParaRenovar true false = false := by
  decide

/-! ## Art. 89: actualización de datos -/

/-- Art. 89: el titular debe obtener un documento nuevo "en el lapso de un año calendario a partir del
último registro de actualización de información que sea visible en su cédula de identidad." El
lapso se cuenta de fecha a fecha, no hasta el 31 de diciembre (I-3216). -/
def actualizacionATiempo (ultimoCambio hoy : Fecha) : Bool :=
  actoEnPlazo (finPlazoAnios ultimoCambio 1) hoy

/-- Art. 89, con la disposición general tercera de la reforma de 2024: tras un cambio o rectificación de
nombres o apellidos hay que actualizar el documento "en un plazo de 30 días, so pena de que de oficio
la autoridad de identificación deje sin efecto el cambio o modificación, no pudiendo volver a
solicitarlo." -/
def arriesgaPerderElCambioDeNombre (cambio hoy : Fecha) : Bool := decide (30 < diasEntre cambio hoy)

/-- Los dos plazos chocan. Quien cambió su nombre el 1 de marzo de 2026 y no ha sacado la cédula el 1 de
abril está a tiempo según el Art. 89 y ya puede perder el cambio según la disposición general
tercera (I-3217). -/
theorem un_anio_o_treinta_dias :
    actualizacionATiempo ⟨2026, 3, 1⟩ ⟨2026, 4, 1⟩ = true ∧
      arriesgaPerderElCambioDeNombre ⟨2026, 3, 1⟩ ⟨2026, 4, 1⟩ = true ∧
      arriesgaPerderElCambioDeNombre ⟨2026, 3, 1⟩ ⟨2026, 3, 31⟩ = false := by decide

/-- Veces que cabe pedir un cambio de nombres después de haberlo perdido por no sacar la cédula: ninguna,
aunque el Art. 78 no ponga límite. -/
def cabeCambioDeNombresTras (vecesUsado : Nat) (perdioUnoDeOficio : Bool) : Bool :=
  !perdioUnoDeOficio && cabeOtraVez .cambioDeNombres vecesUsado

example : cabeCambioDeNombresTras 5 false = true ∧ cabeCambioDeNombresTras 1 true = false := by
  decide

/-- Art. 89, disposición general tercera: si no es posible sacar el documento, "será válido por un plazo
máximo de 60 días el certificado de identificación que el Registro Civil deberá elaborar para el
efecto." -/
def certificadoProvisionalVale (dias : Nat) : Bool := decide (dias ≤ 60)

/-! ## Arts. 87 y 92: invalidez -/

/-- Lo que puede dejar sin valor una cédula. -/
structure SituacionDeLaCedula where
  expedicion : Fecha
  muerteInscrita : Bool := false
  sentenciaEjecutoriada : Bool := false
  /-- Error material evidente, señalado por autoridad administrativa o judicial. -/
  errorMaterialDeclarado : Bool := false
  /-- Expedida contra la Constitución o la ley, señalado por autoridad administrativa o judicial. -/
  ilegalidadDeclarada : Bool := false
  visaCancelada : Bool := false
  deriving Repr

/-- Art. 92: la cédula es inválida "Por muerte de su titular debidamente inscrita", "Por expiración del
tiempo de vigencia del documento", por sentencia ejecutoriada, "Por error material evidente en su
expedición", "Por haber sido expedida en contra de la Constitución de la República o la ley" y "Por
orden de cancelación de visa." -/
def cedulaValida (s : SituacionDeLaCedula) (hoy : Fecha) : Bool :=
  cedulaVigente s.expedicion hoy && !s.muerteInscrita && !s.sentenciaEjecutoriada &&
    !s.errorMaterialDeclarado && !s.ilegalidadDeclarada && !s.visaCancelada

/-- Cambiar de nombre o de estado civil no está en la lista: la cédula desactualizada sigue siendo
válida, aunque su titular pague la multa del Art. 89. -/
theorem desactualizada_pero_valida :
    cedulaValida { expedicion := ⟨2020, 5, 4⟩ } ⟨2026, 12, 25⟩ = true ∧
      actualizacionATiempo ⟨2024, 6, 1⟩ ⟨2026, 12, 25⟩ = false := by decide

/-- Art. 87: el número de la inscripción de nacimiento "será el mismo número de la cédula de identidad."
Y: "El número de cédula es exclusivo y no podrá asignarse a otra persona." Art. 92: tampoco los
números "invalidados no podrán asignarse a otra persona." -/
def numeroDisponible (asignados : List Nat) (numero : Nat) : Bool := !asignados.contains numero

/-- Una vez asignado, el número no vuelve a estar disponible, se invalide o no la cédula. -/
theorem numero_asignado_no_vuelve (asignados : List Nat) (n : Nat) (otros : List Nat) :
    numeroDisponible (otros ++ n :: asignados) n = false := by
  simp [numeroDisponible]

/-! ## Art. 93: quién debe tener cédula -/

/-- Art. 93: "Es obligatorio obtener la cédula de identidad para los ecuatorianos a partir de los 18 años
de edad y para los ciudadanos extranjeros residentes en el Ecuador." El texto no pone edad a los
extranjeros residentes (I-3218). -/
def cedulaObligatoria (ecuatoriano : Bool) (edad : Nat) (extranjeroResidente : Bool) : Bool :=
  (ecuatoriano && esMayorDeEdad edad) || (!ecuatoriano && extranjeroResidente)

/-- Todo ecuatoriano que debe votar (Constitución, Art. 62) debe tener cédula. -/
theorem voto_obligatorio_con_cedula (el : Constitucion.Elector) (r : Bool)
    (h : Constitucion.voto el = .obligatorio) : cedulaObligatoria true el.edad r = true := by
  simp [cedulaObligatoria, voto_obligatorio_es_mayor el h]

/-- Al revés no: a los dieciséis años se puede votar y la cédula todavía no es obligatoria; a los setenta
la cédula es obligatoria y el voto no. -/
example : Constitucion.voto { edad := 16 } = .facultativo ∧ cedulaObligatoria true 16 false = false ∧
    Constitucion.voto { edad := 70 } = .facultativo ∧ cedulaObligatoria true 70 false = true := by
  decide

/-! ## Art. 94: rectificación de sexo o género y mención de la discapacidad -/

/-- Pedido de rectificar la mención de sexo o género en la cédula. -/
structure PedidoDeRectificacion where
  edad : Nat
  declaracionExpresa : Bool := true
  vecesUsado : Nat := 0
  acompananLosRepresentantes : Bool := false
  /-- Informes psicosociales que acreditan madurez suficiente. -/
  informesPsicosociales : Bool := false
  deriving Repr

/-- Art. 94: "Voluntariamente, al cumplir la mayoría de edad y por una sola vez, la persona por su libre
desarrollo de la personalidad e identidad podrá solicitar la rectificación de la mención de sexo o
género". No hacen falta "más requisitos que la declaración expresa de la persona interesada". Se
puede pedir en cualquier momento desde los dieciocho años (I-3219). -/
def rectificacionSegunElTexto (p : PedidoDeRectificacion) : Bool :=
  esMayorDeEdad p.edad && p.declaracionExpresa && decide (p.vecesUsado < 1)

/-- Art. 94 con la sentencia 4-24-CN/26: una persona adolescente también puede, si la acompañan sus
representantes legales y hay informes psicosociales de su madurez. Rige para casos análogos y se
pide ante el Registro Civil. -/
def rectificacionProcede (p : PedidoDeRectificacion) : Bool :=
  rectificacionSegunElTexto p ||
    (esAdolescente p.edad && p.declaracionExpresa && decide (p.vecesUsado < 1) &&
      p.acompananLosRepresentantes && p.informesPsicosociales)

/-- La sentencia agrega casos y no quita ninguno; los que agrega son solo de adolescentes. -/
theorem sentencia_solo_agrega_adolescentes (p : PedidoDeRectificacion) :
    (rectificacionSegunElTexto p = true → rectificacionProcede p = true) ∧
      (rectificacionProcede p = true → rectificacionSegunElTexto p = false →
        esAdolescente p.edad = true) := by
  constructor
  · intro h
    simp [rectificacionProcede, h]
  · intro h hn
    simp only [rectificacionProcede, hn, Bool.false_or, Bool.and_eq_true] at h
    exact h.1.1.1.1

/-- A una persona adulta no se le puede pedir informe alguno: con informes o sin ellos, el resultado es
el mismo. -/
theorem adulto_sin_informes (p : PedidoDeRectificacion) (b c : Bool)
    (h : esMayorDeEdad p.edad = true) :
    rectificacionProcede { p with acompananLosRepresentantes := b, informesPsicosociales := c } =
      rectificacionSegunElTexto p := by
  have : esAdolescente p.edad = false := by
    simp only [esMayorDeEdad, decide_eq_true_eq] at h
    have hn : ¬ esAdolescente p.edad = true := by
      rw [adolescente_iff]
      omega
    simpa using hn
  simp [rectificacionProcede, rectificacionSegunElTexto, this]

example : rectificacionProcede { edad := 17 } = false ∧
    rectificacionProcede
      { edad := 17, acompananLosRepresentantes := true, informesPsicosociales := true } = true ∧
    rectificacionProcede
      { edad := 11, acompananLosRepresentantes := true, informesPsicosociales := true } = false ∧
    rectificacionProcede { edad := 30, vecesUsado := 1 } = false := by decide

inductive Documento where
  | cedula
  | partidaDeNacimiento
  deriving Repr, DecidableEq

/-- Art. 94: "Este cambio no se realizará en los datos del registro de la inscripción de nacimiento de la
persona relativos al sexo." El dato que muestra cada documento después de rectificar. -/
def sexoQueConsta (inscrito rectificado : String) : Documento → String
  | .cedula => rectificado
  | .partidaDeNacimiento => inscrito

/-- Fin del aplazamiento de la sentencia 4-23-IN/26, publicada el 23 de noviembre de 2026. -/
def finDelDiferimiento : Fecha := finPlazoMeses ⟨2026, 11, 23⟩ 6

example : finDelDiferimiento = ⟨2027, 5, 23⟩ := by decide

/-- Art. 94, numeral 17: la cédula contiene la "Condición de discapacidad y porcentaje", siempre. Desde
el día siguiente al fin del aplazamiento, salvo que el titular o su representante pidan ocultarla
(sentencia 4-23-IN/26; Código Civil, Art. 34, para el día). -/
def constaLaDiscapacidad (hoy : Fecha) (pidioOcultarla : Bool) : Bool :=
  !(derechoNacidoOExpirado finDelDiferimiento hoy && pidioOcultarla)

/-- Hoy pedirlo no cambia nada; el 24 de mayo de 2027, sí. -/
example : constaLaDiscapacidad ⟨2026, 12, 25⟩ true = true ∧
    constaLaDiscapacidad ⟨2027, 5, 23⟩ true = true ∧
    constaLaDiscapacidad ⟨2027, 5, 24⟩ true = false ∧
    constaLaDiscapacidad ⟨2027, 5, 24⟩ false = true := by decide

/-! ## Arts. 95 y 97: la cédula como partida y la identidad ficticia -/

/-- Art. 95: quien pida partidas de nacimiento debe aceptar la cédula, "con la sola excepción de las
actuaciones judiciales y otras que forzosamente requieran de certificación o de copia autorizada de
la partida de nacimiento." -/
def puedenExigirLaPartida (actuacionJudicial exigeCopiaForzosamente : Bool) : Bool :=
  actuacionJudicial || exigeCopiaForzosamente

/-- Dato del sexo que se ve en un trámite: el de la cédula, salvo que puedan exigir la partida. -/
def sexoQueSeVe (inscrito rectificado : String) (actuacionJudicial exigeCopiaForzosamente : Bool) :
    String :=
  sexoQueConsta inscrito rectificado
    (if puedenExigirLaPartida actuacionJudicial exigeCopiaForzosamente then .partidaDeNacimiento
     else .cedula)

/-- La rectificación vale para los trámites comunes; en una actuación judicial que pida la partida
aparece el dato anterior. -/
theorem en_juicio_aparece_el_dato_anterior (i r : String) (e : Bool) :
    sexoQueSeVe i r false false = r ∧ sexoQueSeVe i r true e = i := ⟨rfl, rfl⟩

/-- Art. 97: la cédula con identidad ficticia de un agente encubierto dura "por el período que dure la
investigación, con autorización previa de la Fiscalía General del Estado." -/
def cedulaFicticiaProcede (investigacionAbierta autorizacionDeFiscalia : Bool) : Bool :=
  investigacionAbierta && autorizacionDeFiscalia

/-- El Art. 97 no pone tope, pero el COIP sí (Art. 484): ni con prórroga la identidad encubierta llega a
la mitad de lo que dura una cédula ordinaria. -/
theorem identidad_ficticia_dura_menos (prorroga : Bool) :
    2 * COIP.identidadEncubierta prorroga < COIP.anios 10 := by
  cases prorroga <;> decide

end LeyesEcuador.IdentidadCivil
