import LeyesEcuador.CodigoTributario.Reclamos

/-!
# Actos firmes, rectificación, terceros, notificación, consultas y nulidad (Código Tributario, Arts. 82 a 84, 89, innumerado tras el 94, 98, 114, 127, 134, 138, 139 y 142)

Autor: Daniel Sánchez

Cuándo un acto queda firme o ejecutoriado y por eso es ejecutivo (Arts. 82 a
84); el año para rectificar una declaración (Art. 89, I-415); los treinta días
para iniciar la determinación que pide una autoridad saliente (innumerado tras
el Art. 94); quién no está obligado a informar sobre otro (Art. 98); desde
cuándo surte efecto una notificación en hora inhábil (Art. 114); y los efectos
de la falta de informes, de la resolución tardía, de la consulta y de la queja
(Arts. 127, 134, 138 y 142).
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Arts. 82 a 84: actos firmes y ejecutoriados -/

/-- Lo que pasó con un acto administrativo tributario. -/
inductive SituacionDelActo where
  /-- Sin reclamo hasta el día de que se trate. -/
  | sinReclamo (notificacion : Fecha)
  /-- Con reclamo presentado y sin resolver. -/
  | reclamado
  /-- Resuelto en reclamo; dice si hay recurso administrativo interpuesto. -/
  | resuelto (recursoInterpuesto : Bool)
  deriving Repr, DecidableEq

/-- Art. 83: "Son actos administrativos firmes, aquellos respecto de los cuales
no se hubiere presentado reclamo alguno, dentro del plazo que la ley señala."

El plazo es el del Art. 115 (`diasParaReclamar`). -/
def actoFirme (feriados : List Fecha) (s : SituacionDelActo) (hoy : Fecha) : Bool :=
  match s with
  | .sinReclamo n => !(reclamoOportuno feriados n hoy)
  | .reclamado | .resuelto _ => false

/-- Art. 84: "respecto de los cuales no se hubiere interpuesto o no se hubiere
previsto recurso ulterior, en la misma vía administrativa." -/
def actoEjecutoriado : SituacionDelActo → Bool
  | .resuelto recursoInterpuesto => !recursoInterpuesto
  | .sinReclamo _ | .reclamado => false

/-- Art. 82: "serán ejecutivos, desde que se encuentren firmes o se hallen
ejecutoriados." -/
def actoEjecutivo (feriados : List Fecha) (s : SituacionDelActo) (hoy : Fecha) : Bool :=
  actoFirme feriados s hoy || actoEjecutoriado s

/-- Mientras el reclamo está pendiente, el acto no es ejecutivo. -/
theorem reclamado_no_ejecutivo (fer : List Fecha) (h : Fecha) :
    actoEjecutivo fer .reclamado h = false := rfl

/-- Mientras corre el plazo para reclamar, el acto no es firme. -/
theorem con_plazo_no_firme (fer : List Fecha) (n h : Fecha)
    (hr : reclamoOportuno fer n h = true) : actoFirme fer (.sinReclamo n) h = false := by
  simp [actoFirme, hr]

set_option maxRecDepth 4000 in
/-- Notificado el martes 1 de diciembre de 2026 y sin reclamo, el acto queda
firme el miércoles 30. -/
example : actoFirme [] (.sinReclamo ⟨2026, 12, 1⟩) ⟨2026, 12, 29⟩ = false ∧
    actoFirme [] (.sinReclamo ⟨2026, 12, 1⟩) ⟨2026, 12, 30⟩ = true := by decide

/-! ## Art. 89: rectificación de la declaración -/

/-- Art. 89: "se podrá rectificar los errores de hecho o de cálculo en que se
hubiere incurrido, dentro del año siguiente a la presentación de la
declaración, siempre que con anterioridad no se hubiere establecido y
notificado el error por la administración."

El año vence el día equivalente del Art. 12 (I-415). -/
def puedeRectificar (feriados : List Fecha) (presentacion : Fecha) (errorNotificado : Option Fecha)
    (hoy : Fecha) : Bool :=
  hoy.noDespues (vencimientoEnAnios feriados presentacion 1) &&
    match errorNotificado with
    | none => true
    | some n => !(n.noDespues hoy)

/-- Una declaración del 10 de marzo de 2026 se rectifica hasta el 10 de marzo
de 2027. -/
example : puedeRectificar [] ⟨2026, 3, 10⟩ none ⟨2027, 3, 10⟩ = true := by decide

example : puedeRectificar [] ⟨2026, 3, 10⟩ none ⟨2027, 3, 11⟩ = false := by decide

/-- Notificado antes el error, ya no se puede. -/
example : puedeRectificar [] ⟨2026, 3, 10⟩ (some ⟨2026, 8, 3⟩) ⟨2026, 9, 1⟩ = false := by decide

/-! ## Innumerado tras el Art. 94: determinación a pedido de la autoridad saliente -/

/-- Innumerado tras el Art. 94 (`innumerado-tras-94-1`): "deberá dar inicio a
los procesos de determinación dentro de los treinta (30) días hábiles
siguientes a la recepción de la solicitud, siempre que no haya operado la
caducidad conforme a lo previsto en este Código."

Último día para iniciar la determinación. -/
def limiteParaIniciarLaPedida (feriados : List Fecha) (solicitud : Fecha) : Fecha :=
  vencimientoEnDias feriados solicitud 30

/-- Innumerado tras el Art. 94 (`innumerado-tras-94-1`): "Si la caducidad
ocurriere en el transcurso de este plazo, no se establecerá responsabilidad
administrativa para el servidor o servidora."

Hay responsabilidad si venció el plazo sin iniciar y la caducidad no ocurrió
antes. `finCaducidad` es el último día de la facultad determinadora. -/
def responsablePorNoIniciar (feriados : List Fecha) (solicitud finCaducidad hoy : Fecha) : Bool :=
  let limite := limiteParaIniciarLaPedida feriados solicitud
  !(hoy.noDespues limite) && limite.noDespues finCaducidad

set_option maxRecDepth 8000 in
/-- Una solicitud del lunes 2 de febrero de 2026 obliga a iniciar hasta el
lunes 16 de marzo. -/
example : limiteParaIniciarLaPedida [] ⟨2026, 2, 2⟩ = ⟨2026, 3, 16⟩ := by decide

/-- Quién puede pedir que se determinen sus tributos. -/
inductive Solicitante where
  | autoridad
  | familiarPorConsanguinidad (grado : Nat)
  | familiarPorAfinidad (grado : Nat)
  deriving Repr, DecidableEq

/-- Innumerado tras el Art. 94 (`innumerado-tras-94-1`): "sus familiares hasta
el segundo grado de consanguinidad y segundo de afinidad, podrán requerir en
cualquier momento a la Administración Tributaria Central el ejercicio de la
facultad determinadora". -/
def puedePedirDeterminacion : Solicitante → Bool
  | .autoridad => true
  | .familiarPorConsanguinidad g | .familiarPorAfinidad g => decide (g ≤ 2)

example : puedePedirDeterminacion (.familiarPorConsanguinidad 3) = false := by decide

/-! ## Art. 98: deber de informar sobre otro -/

/-- Relación del tercero con el sujeto sobre el que se pide información. -/
inductive RelacionDelTercero where
  | ministroDelCulto (asuntoDeSuMinisterio : Bool)
  | profesional (secretoProfesional : Bool)
  | conyugeOConviviente
  | consanguineo (grado : Nat)
  | afin (grado : Nat)
  | otra
  deriving Repr, DecidableEq

/-- Art. 98: "No podrá requerirse la información a la que se refiere el inciso
anterior, a los ministros del culto, en asuntos relativos a su ministerio; a
los profesionales, en cuanto tengan derecho a invocar el secreto profesional;
al cónyuge, o conviviente con derecho, y a los parientes dentro del cuarto
grado civil de consanguinidad y segundo de afinidad." -/
def obligadoAInformar : RelacionDelTercero → Bool
  | .ministroDelCulto ministerio => !ministerio
  | .profesional secreto => !secreto
  | .conyugeOConviviente => false
  | .consanguineo g => decide (4 < g)
  | .afin g => decide (2 < g)
  | .otra => true

/-- Un primo hermano (cuarto grado) no está obligado; un cuñado (segundo de
afinidad), tampoco. -/
example : obligadoAInformar (.consanguineo 4) = false ∧ obligadoAInformar (.afin 2) = false := by
  decide

example : obligadoAInformar (.afin 3) = true := by decide

/-! ## Art. 114: notificación en día u hora inhábil -/

/-- Art. 114: "si la notificación fuere recibida en un día u hora inhábil,
surtirá efectos el primer día hábil o laborable siguiente a la recepción." -/
def efectoDeLaNotificacion (feriados : List Fecha) (recepcion : Fecha) (horaHabil : Bool) :
    Fecha :=
  if esHabil feriados recepcion && horaHabil then recepcion
  else vencimientoEnDias feriados recepcion 1

/-- Recibida el viernes 11 de diciembre de 2026 en la noche, o el sábado 12,
surte efecto el lunes 14. -/
example : efectoDeLaNotificacion [] ⟨2026, 12, 11⟩ false = ⟨2026, 12, 14⟩ ∧
    efectoDeLaNotificacion [] ⟨2026, 12, 12⟩ true = ⟨2026, 12, 14⟩ := by decide

example : efectoDeLaNotificacion [] ⟨2026, 12, 11⟩ true = ⟨2026, 12, 11⟩ := by decide

/-! ## Arts. 127 y 134: falta de informes y resolución tardía -/

/-- Art. 127: "no interrumpirá el plazo que la autoridad administrativa tiene
para resolver el reclamo, a menos que aquellos hubieren sido solicitados por el
reclamante, o se trate del caso previsto en el inciso segundo del artículo
anterior." -/
def faltaDeInformesInterrumpe (losPidioElReclamante casoDelInciso2Del126 : Bool) : Bool :=
  losPidioElReclamante || casoDelInciso2Del126

example : faltaDeInformesInterrumpe false false = false := by decide

/-- Lo que decide una resolución expresa dictada después del silencio. -/
inductive ResolucionTardia where
  | admiteTodo
  | admiteEnParte
  | negativa
  deriving Repr, DecidableEq

/-- Su efecto sobre el juicio (Art. 134). -/
inductive EfectoTardio where
  | terminaLaControversia
  | elementoDeJuicio
  | ninguno
  deriving Repr, DecidableEq

/-- Art. 134: "si la resolución expresa admite en su totalidad el reclamo,
terminará la controversia; si lo hace en parte, servirá de elemento de juicio
para la sentencia; y si la resolución fuere íntegramente negativa, no surtirá
efecto alguno." -/
def efectoTardio : ResolucionTardia → EfectoTardio
  | .admiteTodo => .terminaLaControversia
  | .admiteEnParte => .elementoDeJuicio
  | .negativa => .ninguno

/-- La administración nunca mejora su posición negando tarde. -/
theorem negar_tarde_no_sirve : efectoTardio .negativa = .ninguno := rfl

/-! ## Art. 138: consulta -/

/-- Art. 138: "Si los datos proporcionados para la consulta fueren exactos, la
absolución obligará a la administración a partir de la fecha de notificación.
De no serlo, no surtirá tal efecto." -/
def consultaObliga (datosExactos : Bool) (notificacion hoy : Fecha) : Bool :=
  datosExactos && notificacion.noDespues hoy

theorem datos_inexactos_no_obligan (n h : Fecha) : consultaObliga false n h = false := rfl

/-! ## Art. 139: nulidad del acto -/

/-- Art. 139, numeral 1: "Cuando provengan o hubieren sido expedidos por
autoridad manifiestamente incompetente".

Art. 139, numeral 2: "siempre que se haya obstado el derecho de defensa o que la
omisión hubiere influido en la decisión del reclamo." -/
def actoNulo (incompetenciaManifiesta omitioProcedimiento obstoLaDefensa influyoEnLaDecision :
    Bool) : Bool :=
  incompetenciaManifiesta || (omitioProcedimiento && (obstoLaDefensa || influyoEnLaDecision))

/-- Una omisión de forma que no afectó la defensa ni la decisión no anula. -/
theorem omision_inocua_no_anula : actoNulo false true false false = false := rfl

/-! ## Art. 142: efecto de la queja -/

/-- Art. 142: "le impondrá una sanción de cuarenta a cuatrocientos dólares de
los Estados Unidos de América según la gravedad del caso".

La sanción pedida, ajustada al rango, en centavos. -/
def sancionPorQueja (pedida : Nat) : Nat := min (max pedida 4000) 40000

theorem sancion_por_queja_en_rango (p : Nat) :
    4000 ≤ sancionPorQueja p ∧ sancionPorQueja p ≤ 40000 := by
  simp only [sancionPorQueja]
  omega

/-- Art. 142: "pudiendo ordenar aun la destitución del cargo de comprobarse
reincidencia". -/
def puedeDestituirsePorQueja (reincidente : Bool) : Bool := reincidente

end LeyesEcuador.CodigoTributario
