import LeyesEcuador.Basico

/-!
# Gratuidad, organizaciones sociales y formación ciudadana (Ley Orgánica de Participación Ciudadana, Arts. 4, 30, 33, 34, 36, 38, 40 y 43 y los innumerados tras el 36)

Autor: Daniel Sánchez

Cuándo se puede cobrar por participar, qué deben garantizar las organizaciones sociales, qué pasa si
no actualizan su registro y por qué causas se las puede disolver. Los Arts. 30, 33 y 36 y los cinco
artículos innumerados tras el 36 son los de la Ley Orgánica de Transparencia Social (R.O.-3S. 112,
28-VIII-2025), que la copia consolidada todavía no recoge.
-/

namespace LeyesEcuador.ParticipacionCiudadana

/-! ## Art. 4: gratuidad -/

/-- Art. 4: "Ninguna persona o institución podrá cobrar valor alguno por atender solicitudes o
reuniones en el sector público, en cualquier función o nivel de gobierno, salvo en los casos
expresamente establecidos por ley." Una ordenanza o un reglamento que fije el cobro no basta. -/
def puedeCobrarse (casoExpresoEnLey _casoEnNormaInferior : Bool) : Bool := casoExpresoEnLey

theorem ordenanza_no_autoriza_cobro : puedeCobrarse false true = false := rfl

/-! ## Art. 30: qué deben garantizar las organizaciones -/

/-- Cómo está compuesta y gobernada una organización social. -/
structure OrganizacionSocial where
  democraciaInterna : Bool
  alternabilidad : Bool
  rendicionDeCuentas : Bool
  transparencia : Bool
  integridad : Bool
  respetaDerechos : Bool
  directivaParitaria : Bool
  /-- Es exclusiva de mujeres o de hombres. -/
  exclusivaDeUnGenero : Bool
  /-- Tiene miembros suficientes de cada género para una directiva paritaria. -/
  miembrosSuficientesDeCadaGenero : Bool
  deriving Repr

/-- Art. 30: las organizaciones "deberán garantizar la democracia interna, la alternabilidad de sus
dirigentes, la rendición de cuentas, la transparencia, una cultura de integridad y el respeto a los
derechos establecidos en la Constitución y la ley, así como la paridad de género, salvo en aquellos
casos en los cuales se trate de organizaciones exclusivas de mujeres o de hombres; o, en aquellas
en cuya integración no existan miembros suficientes de un género para integrar de manera paritaria
su directiva". -/
def organizacionConforme (o : OrganizacionSocial) : Bool :=
  o.democraciaInterna && o.alternabilidad && o.rendicionDeCuentas && o.transparencia
    && o.integridad && o.respetaDerechos
    && (o.directivaParitaria || o.exclusivaDeUnGenero || !o.miembrosSuficientesDeCadaGenero)

/-- Las salvedades valen solo para la paridad: ninguna organización conforme carece de las otras seis
garantías, sea o no exclusiva de un género. -/
theorem seis_garantias_sin_salvedad (o : OrganizacionSocial) (h : organizacionConforme o = true) :
    o.democraciaInterna = true ∧ o.alternabilidad = true ∧ o.rendicionDeCuentas = true ∧
      o.transparencia = true ∧ o.integridad = true ∧ o.respetaDerechos = true := by
  simp only [organizacionConforme, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- Sin directiva paritaria: conforme si es exclusiva de un género o si no hay miembros suficientes,
y no conforme en los demás casos. -/
example : organizacionConforme ⟨true, true, true, true, true, true, false, true, true⟩ = true ∧
    organizacionConforme ⟨true, true, true, true, true, true, false, false, false⟩ = true ∧
    organizacionConforme ⟨true, true, true, true, true, true, false, false, true⟩ = false := by
  decide

/-- Qué se hace con un excedente. -/
inductive DestinoDelExcedente where
  | objetivosSociales
  | desarrolloDeLaOrganizacion
  | reservaParaEjerciciosPosteriores
  | repartoEntreMiembros
  deriving Repr, DecidableEq

/-- Art. 30: "Las organizaciones sociales no tendrán fines de lucro; los excedentes que generen en
el ejercicio de sus actividades deberán reinvertirse exclusivamente en la consecución de sus
objetivos sociales, en el desarrollo de la organización o como reserva para ser utilizada en los
ejercicios posteriores". -/
def destinoPermitido : DestinoDelExcedente → Bool
  | .repartoEntreMiembros => false
  | _ => true

/-! ## Arts. 33, 34 y 43: apoyo, cogestión y fondos -/

/-- Art. 33: el apoyo estatal "no podrá estar condicionado a la afiliación política, ideológica o a
la adhesión a iniciativas gubernamentales, sin perjuicio de los requisitos que la ley exija". Art.
43: toda asignación de recursos "deberá determinarse a través de procesos concursales,
transparentes, públicos y abiertos, que garanticen la aplicación del principio de pluralismo". -/
def asignacionValida (condicionPolitica concursal transparente publicaYAbierta pluralista : Bool) :
    Bool :=
  !condicionPolitica && concursal && transparente && publicaYAbierta && pluralista

/-- Art. 43: "La funcionaria o el funcionario público que intente condicionar o condicione la
posición político partidista de las organizaciones sociales o individuos receptores de recursos
será sancionado de acuerdo con la ley." El intento basta. -/
def funcionarioSancionable (intentoCondicionar condiciono : Bool) : Bool :=
  intentoCondicionar || condiciono

theorem el_intento_basta (c : Bool) : funcionarioSancionable true c = true := rfl

/-- Art. 34: las organizaciones podrán participar "en la preparación y ejecución de programas y
proyectos en beneficio de la comunidad". Art. 34: "Se verán inhabilitadas las organizaciones
sociales que se encuentren incumpliendo con la Ley Orgánica de Transparencia y Acceso a Información
Pública." -/
def habilitadaParaCogestion (incumpleLotaip : Bool) : Bool := !incumpleLotaip

/-- Artículo innumerado-tras-36-3: la detección de irregularidades "podrá dar lugar a la suspensión
temporal de la organización en los espacios de cogestión, en los procesos públicos o en el acceso a
beneficios estatales". Se suma a la inhabilidad del Art. 34. -/
def puedeCogestionar (incumpleLotaip suspendidaTemporalmente : Bool) : Bool :=
  habilitadaParaCogestion incumpleLotaip && !suspendidaTemporalmente

/-- Levantar la suspensión no basta si la organización sigue incumpliendo la ley de
transparencia. -/
theorem sin_suspension_sigue_inhabilitada : puedeCogestionar true false = false := rfl

/-! ## Art. 36: personalidad jurídica y registro -/

/-- Art. 36: la constitución de una organización con personalidad jurídica "se perfecciona con la
aprobación y registro de su estatuto por parte de la autoridad competente". -/
def tienePersonalidadJuridica (estatutoAprobado estatutoRegistrado : Bool) : Bool :=
  estatutoAprobado && estatutoRegistrado

/-- Qué arriesga una organización ya constituida que no actualiza su registro. -/
inductive EfectoDeLaOmision where
  | ninguno
  /-- Puede quedar limitada para contratar, recibir fondos públicos o acceder a beneficios. -/
  | capacidadLimitable
  /-- Procede la revocatoria de la personería jurídica. -/
  | revocatoriaDePersoneria
  deriving Repr, DecidableEq

/-- Art. 36: la omisión de actualizaciones, la falta de notificación de cambios o la exclusión de
los registros "no afectarán la existencia de la organización, pero podrán limitar su capacidad para
celebrar actos jurídicos, acceder a fondos públicos, intervenir en procesos estatales o gozar de
los beneficios que exijan constancia formal en los registros oficiales". Art. 36: "En caso de
reincidencia en la omisión de actualizaciones en el registro, la falta de notificación de cambios o
la exclusión de los registros públicos, si procederá la revocatoria de la personería jurídica."
Reincidir es faltar por segunda vez. -/
def efectoDeLaOmision (faltas : Nat) : EfectoDeLaOmision :=
  if faltas = 0 then .ninguno
  else if faltas = 1 then .capacidadLimitable
  else .revocatoriaDePersoneria

/-- La revocatoria procede exactamente desde la segunda falta. -/
theorem desde_la_segunda_revocatoria (n : Nat) :
    efectoDeLaOmision n = .revocatoriaDePersoneria ↔ 2 ≤ n := by
  simp only [efectoDeLaOmision]
  repeat' split
  all_goals simp
  all_goals omega

/-- Art. 36: si la constitución se hizo "en contravención expresa a la Constitución o la ley, o
mediante falsedad documental comprobada, la autoridad competente podrá anular el acto de registro,
garantizando el debido proceso". -/
def registroAnulable (contravencionExpresa falsedadComprobada debidoProceso : Bool) : Bool :=
  (contravencionExpresa || falsedadComprobada) && debidoProceso

/-- Art. 36: el Estado no podrá restringir el funcionamiento de las asociaciones "mediante
disposiciones que consten en normas de jerarquía inferior a la ley". -/
def restriccionValida (constaEnLey : Bool) : Bool := constaEnLey

/-! ## Innumerados tras el Art. 36: control y disolución -/

/-- Artículo innumerado-tras-36-1: las organizaciones "no podrán ser utilizadas como mecanismos
para encubrir o facilitar la comisión de actividades ilícitas". Artículo innumerado-tras-36-3: el
Estado inspecciona "cuando existan indicios fundados de la comisión de actividades ilícitas o de
violaciones a los derechos fundamentales". Sin indicios no hay inspección de oficio. -/
def procedeInspeccion (indiciosDeIlicito indiciosDeViolacionDeDerechos fundados : Bool) : Bool :=
  (indiciosDeIlicito || indiciosDeViolacionDeDerechos) && fundados

/-- Artículo innumerado-tras-36-2: las organizaciones que atienden a personas en situación de
vulnerabilidad deben cumplir las normas "aplicables a las condiciones de infraestructura,
salubridad, seguridad, atención y protección de derechos". A las demás esas normas no se les exigen
por este artículo. -/
def cumpleRequisitosDeAtencion (atiendeAGruposVulnerables infraestructura salubridad seguridad
    atencion proteccionDeDerechos : Bool) : Bool :=
  !atiendeAGruposVulnerables ||
    (infraestructura && salubridad && seguridad && atencion && proteccionDeDerechos)

/-- Los hechos que miran las causales de disolución. Las fechas son días. -/
structure SituacionDeDisolucion where
  /-- La asamblea general decidió disolver, conforme a los estatutos. -/
  decisionDeLaAsamblea : Bool
  /-- Último día del plazo de duración estatutario, si hay plazo. -/
  finDelPlazo : Option Nat
  /-- Día en que se resolvió la prórroga, si la hubo. -/
  prorrogaResuelta : Option Nat
  /-- Actividades ilícitas con sentencia condenatoria ejecutoriada. -/
  condenaEjecutoriada : Bool
  /-- Incumplimiento de obligaciones de la Constitución, la ley o los estatutos. -/
  incumplimiento : Bool
  /-- Verificado en resolución administrativa motivada. -/
  resolucionMotivada : Bool
  /-- Persistió después del plazo razonable para subsanar. -/
  persistioTrasElPlazo : Bool
  /-- Disolución ordenada judicialmente. -/
  ordenJudicial : Bool
  deriving Repr

/-- Artículo innumerado-tras-36-4, numeral 2: "Por la finalización del plazo de duración establecido
en sus estatutos, salvo que antes se haya resuelto su prórroga." La prórroga vale hasta el último
día del plazo. -/
def plazoVencidoSinProrroga (finDelPlazo prorroga : Option Nat) (hoy : Nat) : Bool :=
  match finDelPlazo with
  | none => false
  | some fin => fin < hoy && !(prorroga.any (· ≤ fin))

example : plazoVencidoSinProrroga (some 100) none 101 = true := by decide
example : plazoVencidoSinProrroga (some 100) (some 100) 101 = false := by decide
example : plazoVencidoSinProrroga (some 100) (some 101) 102 = true := by decide

/-- Artículo innumerado-tras-36-4: las organizaciones podrán ser disueltas "únicamente por las
siguientes causales, garantizando el debido proceso".

* Artículo innumerado-tras-36-4, numeral 1: "Por decisión voluntaria de sus miembros, adoptada en
  Asamblea General conforme a sus estatutos."
* Artículo innumerado-tras-36-4, numeral 3: "Por incurrir en actividades ilícitas debidamente
  comprobadas mediante sentencia condenatoria ejecutoriada".
* Artículo innumerado-tras-36-4, numeral 4: "Por incumplimiento comprobado de las obligaciones
  previstas en la Constitución, la ley, los estatutos y las normas específicas", siempre que "Haya
  sido verificado por la autoridad competente, mediante resolución administrativa motivada" y "Haya
  persistido luego de otorgar a la organización un plazo razonable para subsanar o corregir las
  infracciones".
* Artículo innumerado-tras-36-4, numeral 5: "Por disolución ordenada judicialmente, en los casos y
  bajo los procedimientos previstos en la ley." -/
def procedeDisolucion (s : SituacionDeDisolucion) (hoy : Nat) (debidoProceso : Bool) : Bool :=
  debidoProceso &&
    (s.decisionDeLaAsamblea || plazoVencidoSinProrroga s.finDelPlazo s.prorrogaResuelta hoy
      || s.condenaEjecutoriada
      || (s.incumplimiento && s.resolucionMotivada && s.persistioTrasElPlazo)
      || s.ordenJudicial)

/-- Sin debido proceso no se disuelve por ninguna causal. -/
theorem sin_debido_proceso_no_se_disuelve (s : SituacionDeDisolucion) (hoy : Nat) :
    procedeDisolucion s hoy false = false := by
  simp [procedeDisolucion]

/-- Artículo innumerado-tras-36-4, literal e): hay incumplimiento grave "Por inactividad de más de un
año". Un año son 365 días (I-02). -/
def inactividadGrave (diasSinActividad : Nat) : Bool := 365 < diasSinActividad

/-- La gravedad no ahorra pasos: una organización con años de inactividad no se disuelve por el
numeral 4 si no hubo resolución motivada y un plazo para corregir (I-2713). -/
theorem grave_tambien_se_puede_subsanar (dias hoy : Nat) (r : Bool) :
    procedeDisolucion
      ⟨false, none, none, false, inactividadGrave dias, r, false, false⟩ hoy true = false := by
  cases h : inactividadGrave dias <;> cases r <;> simp [procedeDisolucion, plazoVencidoSinProrroga]

/-- La revocatoria de la personería por reincidencia (Art. 36) no está en la lista de causales de
disolución. Por sí sola quita la personalidad jurídica y no disuelve la organización (I-2714). -/
theorem reincidir_no_disuelve (hoy : Nat) :
    efectoDeLaOmision 2 = .revocatoriaDePersoneria ∧
      procedeDisolucion ⟨false, none, none, false, false, false, false, false⟩ hoy true
        = false := by
  simp [efectoDeLaOmision, procedeDisolucion, plazoVencidoSinProrroga]

/-- Artículo innumerado-tras-36-4, numeral 5: "La disolución no afectará los derechos de los miembros
para organizarse nuevamente, salvo que existan prohibiciones expresas derivadas de sentencias
ejecutoriadas." -/
def puedenOrganizarseDeNuevo (prohibicionEnSentenciaEjecutoriada : Bool) : Bool :=
  !prohibicionEnSentenciaEjecutoriada

/-- Artículo innumerado-tras-36-5: las entidades que detecten irregularidades "deberán comunicar
dichas circunstancias a la autoridad que otorgó la personalidad jurídica de la organización y al
ente de control". Son dos destinatarios, y se cumple con los dos. -/
def comunicacionCompleta (aLaAutoridadQueOtorgo alEnteDeControl : Bool) : Bool :=
  aLaAutoridadQueOtorgo && alEnteDeControl

/-! ## Art. 38: voluntariado -/

/-- Art. 38: los acuerdos "se establecerán en convenios específicos, en los cuales se fijarán las
condiciones de la labor solidaria, sin relación de dependencia". Art. 38: el voluntariado no puede
servir para "precarización del trabajo, formas ocultas de proselitismo político, ni afectar los
derechos ciudadanos". -/
def voluntariadoValido (convenioEspecifico relacionDeDependencia precarizaElTrabajo proselitismo
    afectaDerechos : Bool) : Bool :=
  convenioEspecifico && !relacionDeDependencia && !precarizaElTrabajo && !proselitismo
    && !afectaDerechos

/-! ## Art. 40: formación ciudadana -/

/-- Art. 40, numeral 2: "En las mallas curriculares de todas las instituciones educativas a nivel
nacional, se deberá impartir en cada año lectivo, al menos una asignatura para formación humana
sobre valores, cívica, participación ciudadana y los contenidos de la Constitución". La lista tiene
el número de esas asignaturas en cada año lectivo. -/
def mallaConforme (asignaturasPorAnio : List Nat) : Bool := asignaturasPorAnio.all (1 ≤ ·)

/-- Concentrar la materia no cumple: diez asignaturas en total y ninguna en el tercer año. -/
example : mallaConforme [5, 5, 0] = false := by decide
example : mallaConforme [1, 1, 1] = true := by decide

end LeyesEcuador.ParticipacionCiudadana
