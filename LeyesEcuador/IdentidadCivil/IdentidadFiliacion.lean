import LeyesEcuador.IdentidadCivil.IdentidadNacimiento
import LeyesEcuador.CodigoCivil.CivilFamilia
import LeyesEcuador.Constitucion.Familia

/-!
# Filiación, adopción y reconocimiento (LOGIDC, Arts. 35, 39, 45, 46, 48 y 51)

Autor: Daniel Sánchez

Cómo se prueba quiénes son los progenitores, qué vale como reconocimiento y qué pide el
registro de una adopción.

La Corte Constitucional ha fijado tres reglas que el texto no dice. La sentencia
184-18-SEP-CC prohíbe negar la inscripción con doble filiación materna o paterna por falta
de ley. La 6-17-IN/25 declaró que los Arts. 46 y 47, que limitan la adopción a parejas de
distinto sexo, no son contrarios a la Constitución. La 806-24-JP/26 admite, en casos de
reproducción asistida, la filiación por la voluntad de ser progenitor cuando esa voluntad es
previa, voluntaria e inequívoca; el modelo no la calcula, porque depende de la prueba de cada
caso.
-/

namespace LeyesEcuador.IdentidadCivil

open CodigoCivil CodigoCivil.Familia

/-! ## Art. 35: prueba de la filiación -/

/-- Quiénes comparecen a inscribir. No se registra el sexo de los progenitores: por la sentencia
184-18-SEP-CC no puede negarse la inscripción por él. -/
structure Comparecencia where
  comparecePrimero : Bool
  compareceSegundo : Bool
  /-- Matrimonio o unión de hecho registrada entre los dos. -/
  vinculoRegistrado : Bool
  deriving Repr, DecidableEq

/-- Art. 35: "La filiación se probará con la comparecencia del padre o la madre o ambos. En caso de no
tener vínculo matrimonial o unión de hecho registrada, la filiación se probará con la comparecencia
de ambos." El resultado dice cuál de las dos filiaciones queda probada: con vínculo, la
comparecencia de uno prueba las dos; sin vínculo, cada uno prueba solo la suya (I-3212). -/
def filiacionProbada (c : Comparecencia) : Bool × Bool :=
  if c.vinculoRegistrado && (c.comparecePrimero || c.compareceSegundo) then (true, true)
  else (c.comparecePrimero, c.compareceSegundo)

/-- Sin vínculo registrado, las dos filiaciones exigen que comparezcan los dos. -/
theorem sin_vinculo_comparecen_ambos (c : Comparecencia) (h : c.vinculoRegistrado = false) :
    filiacionProbada c = (true, true) ↔
      c.comparecePrimero = true ∧ c.compareceSegundo = true := by
  simp [filiacionProbada, h]

/-- Registrar la unión de hecho importa: con ella basta uno, igual que en el matrimonio. -/
example : filiacionProbada ⟨true, false, true⟩ = (true, true) ∧
    filiacionProbada ⟨true, false, false⟩ = (true, false) := by decide

/-- Por qué la madre no puede probar la filiación compareciendo con documento. -/
inductive SituacionDeLaMadre where
  | fallecidaEnElParto
  /-- No está inscrita, o es extranjera sin documento de identidad o de viaje. Dice si el parto fue
  sin asistencia médica. -/
  | sinDocumento (partoSinAsistencia : Bool)
  deriving Repr, DecidableEq

/-- Art. 35: si la madre falleció en el parto, se presenta el "Certificado Estadístico de Nacido Vivo y
la historia clínica o su epicrisis debidamente legalizada." Si no está inscrita o es extranjera sin
documento, el certificado; "en caso de ser un parto sin asistencia médica, se requerirá la
declaración de dos testigos". -/
def filiacionMaternaProbada (s : SituacionDeLaMadre) (certificado historiaClinica : Bool)
    (testigos : Nat) : Bool :=
  match s with
  | .fallecidaEnElParto => certificado && historiaClinica
  | .sinDocumento sinAsistencia => certificado && (!sinAsistencia || decide (2 ≤ testigos))

/-- El certificado de nacido vivo hace falta siempre. -/
theorem sin_certificado_no_hay_prueba (s : SituacionDeLaMadre) (h : Bool) (t : Nat) :
    filiacionMaternaProbada s false h t = false := by
  cases s <;> rfl

/-! ## Art. 45: la inscripción como reconocimiento -/

/-- Art. 45: la inscripción "tendrá el valor de reconocimiento, si ha sido realizada personalmente por
el o los progenitores o su mandatario facultado para el efecto." -/
def valeComoReconocimiento : Solicitante → Bool
  | .progenitor _ => true
  | .tercero poder => poder
  | .parejaDelInscrito | .pariente .. | .institucionDeNinez _ | .albergue => false

/-- Quien reconoce al inscribir es siempre alguien que podía pedir la inscripción (Art. 32). -/
theorem reconocer_supone_poder_inscribir (s : Solicitante)
    (h : valeComoReconocimiento s = true) : puedePedirLaInscripcion s = true := by
  cases s <;> simp_all [valeComoReconocimiento, puedePedirLaInscripcion, ordenDelObligado]

/-- Al revés no: la abuela puede inscribir al niño, pero su inscripción no reconoce a nadie. -/
example : puedePedirLaInscripcion (.pariente (.consanguinidad 2) 60 true) = true ∧
    valeComoReconocimiento (.pariente (.consanguinidad 2) 60 true) = false := by decide

/-! ## Arts. 39 y 46: adopción -/

/-- Art. 39: la madre casada o en unión de hecho puede autorizar que su cónyuge adopte a su hijo "en
caso de desconocerse la identidad o paradero del padre biológico", o "previo consentimiento del padre
biológico del futuro adoptado en caso de conocerse su identidad y paradero, quien perderá la
filiación". -/
def madrePuedeAutorizarLaAdopcion (casadaOEnUnion seConoceIdentidad seConoceParadero
    consienteElPadre : Bool) : Bool :=
  casadaOEnUnion && (!(seConoceIdentidad && seConoceParadero) || consienteElPadre)

/-- Art. 39: si el padre no fue ubicado, la adopción se hace "dejando a salvo el derecho de
reconocimiento"; el padre que consintió pierde la filiación. -/
def padreConservaElReconocimiento (seConoceIdentidad seConoceParadero : Bool) : Bool :=
  !(seConoceIdentidad && seConoceParadero)

/-- Una adopción que llega al Registro Civil. -/
structure RegistroDeAdopcion where
  enElExterior : Bool := false
  /-- Quien adoptó es ecuatoriano o residente permanente en el Ecuador. Solo cuenta si adoptó en el
  exterior. -/
  ecuatorianoOResidentePermanente : Bool := true
  /-- Sentencia del juez ecuatoriano o, si fue en el exterior, sentencia homologada. -/
  sentencia : Bool := false
  /-- Resolución administrativa, según las leyes del país donde se adoptó. -/
  resolucionExtranjera : Bool := false
  contravieneLaLey : Bool := false
  /-- `none` si adopta una sola persona; si es una pareja, dice si es del mismo sexo. -/
  parejaDelMismoSexo : Option Bool := none
  deriving Repr

/-- Art. 46: "será necesaria la sentencia del juez competente". La adopción hecha en el exterior "por personas ecuatorianas o residentes permanentes en el
Ecuador" pide "la
sentencia homologada de la adopción o la resolución del acto administrativo cuando corresponda",
siempre "que no contravenga a lo dispuesto en la legislación ecuatoriana." Y: "En cualquier caso, la
adopción corresponderá sólo a parejas de distinto sexo." Esa frase se lee como límite para las
parejas, no como prohibición de adoptar para una persona sola (I-3213). -/
def adopcionRegistrable (r : RegistroDeAdopcion) : Bool :=
  (r.sentencia || (r.enElExterior && r.resolucionExtranjera)) &&
    (!r.enElExterior || r.ecuatorianoOResidentePermanente) && !r.contravieneLaLey &&
    match r.parejaDelMismoSexo with
    | none => true
    | some mismo => Constitucion.puedeAdoptarPareja mismo

/-- Haber adoptado en otro país no evita la regla del Art. 68 de la Constitución. -/
theorem adopcion_en_el_exterior_misma_regla (r : RegistroDeAdopcion)
    (h : r.parejaDelMismoSexo = some true) : adopcionRegistrable r = false := by
  simp [adopcionRegistrable, h, Constitucion.puedeAdoptarPareja]

/-- La regla del Art. 46 sobre parejas es la del Código de la Niñez que ya recoge el Código Civil: una
pareja que cumple aquellos requisitos es de distinto sexo y pasa este control. -/
theorem requisitos_de_adopcion_bastan (a : AdopcionAplicable) (m : Nat)
    (hm : a.mesesDeUnion = some m) (h : requisitosAplicables a = true) :
    adopcionRegistrable
      { sentencia := true, parejaDelMismoSexo := some (!a.parejaDeDistintoSexo) } = true := by
  simp only [requisitosAplicables, hm, Bool.and_eq_true] at h
  simp [adopcionRegistrable, Constitucion.puedeAdoptarPareja, h.2.1]

example : adopcionRegistrable { enElExterior := true, resolucionExtranjera := true } = true ∧
    adopcionRegistrable { resolucionExtranjera := true } = false ∧
    adopcionRegistrable
      { enElExterior := true, sentencia := true, ecuatorianoOResidentePermanente := false } = false := by
  decide

/-- Art. 46: la adopción "generará una nueva inscripción de nacimiento, en la que no se mencionará tal
circunstancia", con la cancelación de la original y conservando "el número único de identificación
(NUI) inicial". -/
structure InscripcionDeNacimiento where
  nui : Nat
  vigente : Bool
  mencionaLaAdopcion : Bool
  deriving Repr, DecidableEq

def registrarAdopcion (original : InscripcionDeNacimiento) :
    InscripcionDeNacimiento × InscripcionDeNacimiento :=
  ({ original with vigente := false, mencionaLaAdopcion := true },
   { original with vigente := true, mencionaLaAdopcion := false })

/-- La persona adoptada conserva su número, tiene una sola inscripción vigente y esa inscripción no
habla de la adopción. -/
theorem adoptado_conserva_su_numero (o : InscripcionDeNacimiento) :
    (registrarAdopcion o).2.nui = o.nui ∧ (registrarAdopcion o).1.vigente = false ∧
      (registrarAdopcion o).2.vigente = true ∧
      (registrarAdopcion o).2.mencionaLaAdopcion = false := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Arts. 48 y 51: reconocimiento posterior -/

/-- Quién tiene que aceptar que lo reconozcan. -/
inductive QuienAcepta where
  | representanteLegal
  | laPropiaPersona
  deriving Repr, DecidableEq

/-- Art. 48: el reconocimiento posterior a la inscripción se registra "con notificación previa y
aceptación del reconocimiento por parte del o la representante legal a cuyo cuidado se encuentre la
persona menor de edad o incapaz y de la propia persona que sea reconocida en caso de ser mayor de
edad y con capacidad legal".

Art. 51: si reconoce una persona no nacional, se requiere el consentimiento "por parte del
representante legal a cuyo cuidado se encuentre la persona si es menor de edad o incapaz, y de la
propia persona reconocida, en caso de ser mayor de edad y con capacidad legal." -/
def aceptaElReconocimiento (edad : Nat) (incapacidadAbsoluta interdiccion : Bool) : QuienAcepta :=
  if capacidad edad incapacidadAbsoluta interdiccion = .capaz then .laPropiaPersona
  else .representanteLegal

/-- Una adolescente consiente su adopción desde los doce años (Código de la Niñez, Art. 161), pero no
decide si acepta que la reconozcan: hasta los dieciocho lo hace su representante. -/
theorem adolescente_consiente_adopcion_no_reconocimiento (e : Nat) (h : esAdolescente e = true) :
    consienteElAdoptadoAplicable e = true ∧
      aceptaElReconocimiento e false false = .representanteLegal := by
  refine ⟨?_, by simp [aceptaElReconocimiento, adolescente_relativamente_incapaz h]⟩
  rw [adolescente_iff] at h
  simp [consienteElAdoptadoAplicable, h.1]

example : aceptaElReconocimiento 18 false false = .laPropiaPersona ∧
    aceptaElReconocimiento 17 false false = .representanteLegal ∧
    aceptaElReconocimiento 40 true false = .representanteLegal := by decide

end LeyesEcuador.IdentidadCivil
