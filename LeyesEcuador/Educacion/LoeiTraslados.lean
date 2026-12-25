import LeyesEcuador.LOSEP.Licencias
import LeyesEcuador.LOSEP.MovilidadYOcasionales

/-!
# Traslados, licencias y permisos docentes (LOEI, Arts. 17, 169 a 172 y 177)

Autor: Daniel Sánchez

Cuándo se mueve un docente de institución, por cuánto tiempo y por qué causas, y qué permisos tiene. La
ley toma de la LOSEP casi todas las figuras: los teoremas dicen en qué coinciden.
-/

namespace LeyesEcuador.Educacion

open LOSEP (Vinculo parienteHasta CausaDeIntercambio)

/-! ## Art. 17: permisos, vacaciones y licencias -/

/-- Condición del familiar a cargo. -/
inductive CondicionDelFamiliar where
  | discapacidadSevera
  | enfermedadCatastrofica
  | enfermedadDeAltaComplejidadORara
  | otra
  deriving Repr, DecidableEq

/-- Art. 17, literal u: "dos horas de permiso diario remunerado cuando a su cargo, responsabilidad y
cuidado tenga un familiar hasta el cuarto grado de consanguinidad y segundo de afinidad con
discapacidad severa o enfermedad catastrófica, de alta complejidad o raras". Horas de permiso al día. -/
def permisoDocentePorCuidado (v : Vinculo) (aSuCargo : Bool) (c : CondicionDelFamiliar) : Nat :=
  if aSuCargo && parienteHasta 4 2 v && c != .otra then 2 else 0

/-- El docente tiene el mismo permiso que el Art. 33 de la LOSEP da a cualquier servidor, y además lo
tiene por enfermedades de alta complejidad o raras, que ese artículo no nombra. -/
theorem permiso_docente_y_losep (v : Vinculo) :
    permisoDocentePorCuidado v true .discapacidadSevera = LOSEP.permisoCuidadoDeFamiliares v true ∧
      permisoDocentePorCuidado v true .enfermedadCatastrofica =
        LOSEP.permisoCuidadoDeFamiliares v true ∧
      permisoDocentePorCuidado v true .enfermedadDeAltaComplejidadORara =
        LOSEP.permisoCuidadoDeFamiliares v true := by
  simp [permisoDocentePorCuidado, LOSEP.permisoCuidadoDeFamiliares]

example : permisoDocentePorCuidado (.consanguinidad 4) true .enfermedadDeAltaComplejidadORara = 2 := by
  decide
example : permisoDocentePorCuidado (.consanguinidad 5) true .discapacidadSevera = 0 := by decide

/-- Art. 17, literal s: "treinta días de vacaciones anuales ininterrumpidos según el régimen
correspondiente." -/
def vacacionesDocentes : Nat := 30

/-- Son los treinta días de la LOSEP. -/
theorem vacaciones_igual_losep : vacacionesDocentes = LOSEP.diasDeVacaciones 11 := rfl

/-- Días que un docente estuvo ausente en el año, por causa. -/
structure Ausencias where
  porSalud : Nat
  porCalamidadDomestica : Nat
  feriados : Nat
  otrosImputables : Nat
  deriving Repr, DecidableEq

/-- Art. 17, literal s: "Los permisos por salud o calamidad doméstica debidamente justificados y feriados
no serán imputables a vacaciones". -/
def vacacionesRestantes (a : Ausencias) : Nat := vacacionesDocentes - a.otrosImputables

/-- Enfermarse no quita vacaciones. -/
theorem salud_no_descuenta (s c f s' c' f' o : Nat) :
    vacacionesRestantes ⟨s, c, f, o⟩ = vacacionesRestantes ⟨s', c', f', o⟩ := rfl

/-- Art. 17, literal f: el docente que por enfermedad o accidente no puede seguir en su cargo "podrá pasar
a desempeñar otro cargo sin que sea disminuida su remuneración", salvo que se acoja a la jubilación por
invalidez. -/
def reubicacionPorSaludValida (remuneracionAnterior remuneracionNueva : Nat) : Bool :=
  decide (remuneracionAnterior ≤ remuneracionNueva)

/-- Art. 17, literal p: en la licencia con sueldo por enfermedad y calamidad doméstica, "el distrito
educativo suscribirá un contrato de servicios ocasionales por el tiempo que dure el reemplazo". Días de
contrato según los días de licencia. -/
def diasDeContratoDelReemplazo (diasDeLicencia : Nat) : Nat := diasDeLicencia

/-! ## Art. 170: reubicación dispuesta por la autoridad -/

/-- Una reubicación de partida que dispone la autoridad. -/
structure Reubicacion where
  hayJustificacionTecnica : Bool
  cambiaDeResidencia : Bool
  /-- Reubicaciones con cambio de residencia que el docente ya tuvo. -/
  vecesAnteriores : Nat
  mismaZona : Bool
  meses : Nat
  /-- Meses en la carrera docente cuando se dispone la reubicación. -/
  mesesDeCarrera : Nat
  deriving Repr, DecidableEq

/-- Art. 170: ante un exceso o déficit de docentes se puede reubicar una partida "previo análisis y
justificación técnica del área de planificación", "siempre que aquello no implique cambio de
residencia." Por excepción puede implicarlo, "por una sola vez y dentro de una misma zona, por un máximo
de dos años y dentro de los cinco primeros años de permanencia en la carrera docente." Los cinco años se
miden cuando se dispone la reubicación (I-2308). -/
def reubicacionValida (r : Reubicacion) : Bool :=
  r.hayJustificacionTecnica &&
    (!r.cambiaDeResidencia ||
      (decide (r.vecesAnteriores = 0) && r.mismaZona && decide (r.meses ≤ 24) &&
        decide (r.mesesDeCarrera < 60)))

/-- Desde los cinco años de carrera, la autoridad no puede disponer una mudanza. -/
theorem veterano_no_se_muda (r : Reubicacion) (hc : r.cambiaDeResidencia = true)
    (hm : 60 ≤ r.mesesDeCarrera) : reubicacionValida r = false := by
  have : ¬ r.mesesDeCarrera < 60 := by omega
  simp [reubicacionValida, hc, this]

example : reubicacionValida ⟨true, true, 0, true, 24, 59⟩ = true := by decide
example : reubicacionValida ⟨true, true, 1, true, 24, 59⟩ = false := by decide

/-! ## Art. 171: traslado, traspaso y cambio administrativo -/

/-- Las tres figuras del Art. 171. -/
inductive FiguraDeMovilidad where
  | traslado
  | traspaso
  | cambioAdministrativo
  deriving Repr, DecidableEq

/-- Quién pide el movimiento. -/
inductive Origen where
  | peticionDeParte
  | necesidadInstitucional
  deriving Repr, DecidableEq

/-- Art. 171: el traslado "Se gestionará a petición de parte y no por necesidad institucional, el cuál
será de manera permanente." El traspaso y el cambio administrativo se gestionan "a petición de parte o
por necesidad institucional". -/
def origenAdmitido : FiguraDeMovilidad → Origen → Bool
  | .traslado, .necesidadInstitucional => false
  | _, _ => true

/-- Un docente no puede ser trasladado de forma permanente por necesidad de la institución. -/
theorem traslado_solo_a_peticion (o : Origen) (h : origenAdmitido .traslado o = true) :
    o = .peticionDeParte := by
  cases o
  · rfl
  · simp [origenAdmitido] at h

/-- Art. 171: el traslado se da "únicamente cuando un puesto quede vacante, y éste sea de igual clase,
categoría, pero siempre de igual remuneración." Y "será dentro de la misma unidad educativa y no
implicará un cambio de domicilio." -/
def trasladoDocenteValido (o : Origen) (vacante mismaClaseYCategoria : Bool)
    (remuneracionOrigen remuneracionDestino : Centavos) (mismaUnidad cambiaDomicilio : Bool) : Bool :=
  origenAdmitido .traslado o && vacante && mismaClaseYCategoria &&
    decide (remuneracionOrigen = remuneracionDestino) && mismaUnidad && !cambiaDomicilio

/-- Todo traslado docente válido lo es también según la LOSEP, si la unidad educativa se toma como la
entidad y la igualdad de clase y categoría como el cumplimiento de los requerimientos del puesto. -/
theorem traslado_docente_cumple_losep (o : Origen) (v m u d : Bool) (a b : Centavos)
    (h : trasladoDocenteValido o v m a b u d = true) :
    LOSEP.trasladoValido a b v u d m = true := by
  simp only [trasladoDocenteValido, LOSEP.trasladoValido, Bool.and_eq_true] at *
  simp [h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2]

/-- Art. 171: para el traspaso "se contará con la autorización de la persona que ocupa la partida." -/
def traspasoValido (autorizaElDocente : Bool) : Bool := autorizaElDocente

/-- Art. 171: el cambio administrativo es "bajo las mismas condiciones laborales" y "por un periodo máximo
de diez meses en un año calendario." -/
def cambioAdministrativoDocenteValido (mesesEnElAnioCalendario : Nat) (mismasCondiciones : Bool) : Bool :=
  decide (mesesEnElAnioCalendario ≤ 10) && mismasCondiciones

/-- Es el mismo tope de diez meses de la LOSEP. -/
theorem cambio_administrativo_igual_losep (m : Nat) :
    cambioAdministrativoDocenteValido m true = LOSEP.cambioAdministrativoValido m false := by
  simp [cambioAdministrativoDocenteValido, LOSEP.cambioAdministrativoValido]

/-- Situación personal que alega el docente (Art. 171, literales a a e). -/
inductive SituacionPersonal where
  | atencionMedicaPropiaODiscapacidad
  /-- Familiar que necesita atención; el dato dice si depende económicamente del docente o de su
  cónyuge o conviviente. -/
  | atencionMedicaDeFamiliar (v : Vinculo) (dependeEconomicamente : Bool)
  | amenazaOAcosoLaboral (comprobado : Bool)
  | hijoMenor (edad : Nat)
  | familiarTrasCatastrofeNatural (v : Vinculo)
  | laboroEnZonaRural
  | otra
  deriving Repr, DecidableEq

/-- Art. 171: da derecho a pedir el movimiento, a, la atención médica o la discapacidad "propia, o de un
familiar hasta el segundo grado de consanguinidad o primero de afinidad, que dependa económicamente de
él o de su cónyuge o conviviente"; b, la "amenaza a su integridad física o acoso laboral, debidamente
comprobada"; c, tener "a su cargo hijos menores de doce años"; d, en una catástrofe natural, el cuidado
"de un familiar dentro del cuarto grado de consanguinidad y segundo de afinidad"; y, e, haber "laborado
en áreas o zonas rurales." El cónyuge no tiene grado y queda fuera de los literales a y d (I-2309). -/
def puedePedirMovilidad : SituacionPersonal → Bool
  | .atencionMedicaPropiaODiscapacidad => true
  | .atencionMedicaDeFamiliar v dep => parienteHasta 2 1 v && dep
  | .amenazaOAcosoLaboral c => c
  | .hijoMenor edad => decide (edad < 12)
  | .familiarTrasCatastrofeNatural v => parienteHasta 4 2 v
  | .laboroEnZonaRural => true
  | .otra => false

example : puedePedirMovilidad (.hijoMenor 11) = true ∧ puedePedirMovilidad (.hijoMenor 12) = false := by
  decide

/-- La ley permite pedir el cambio por la enfermedad de un suegro que dependa del docente, y no nombra la
del cónyuge. -/
theorem conyuge_enfermo_no_consta :
    puedePedirMovilidad (.atencionMedicaDeFamiliar (.afinidad 1) true) = true ∧
      puedePedirMovilidad (.atencionMedicaDeFamiliar .conyuge true) = false := by decide

/-- Los familiares de la catástrofe natural incluyen a todos los de la atención médica. -/
theorem catastrofe_es_mas_amplia (v : Vinculo) (d : Bool)
    (h : puedePedirMovilidad (.atencionMedicaDeFamiliar v d) = true) :
    puedePedirMovilidad (.familiarTrasCatastrofeNatural v) = true := by
  simp only [puedePedirMovilidad, Bool.and_eq_true] at *
  exact LOSEP.parienteHasta_monotono (by decide) (by decide) v h.1

/-- Art. 227 (Disposición General Décima Segunda, que en la copia sigue a ese artículo): en las denuncias
de agresión o acoso sexual, el denunciado queda suspendido "sin posibilidad de que pueda solicitar su
traslado o traspaso administrativo a otro establecimiento educativo." -/
def puedePedirTraslado (denunciadoPorAgresionSexual : Bool) (s : SituacionPersonal) : Bool :=
  !denunciadoPorAgresionSexual && puedePedirMovilidad s

/-- Ninguna situación personal permite moverse a quien está denunciado. -/
theorem denunciado_no_se_traslada (s : SituacionPersonal) : puedePedirTraslado true s = false := rfl

/-! ## Art. 172: intercambio voluntario -/

/-- Art. 172: se puede autorizar el intercambio "siempre que sean puestos de los mismos niveles y
categoría", por "Enfermedad", "Cambio de estado civil" o "Seguridad familiar o personal". -/
def intercambioDocenteValido (c : CausaDeIntercambio) (mismoNivel mismaCategoria autorizado : Bool) :
    Bool :=
  c != .otra && mismoNivel && mismaCategoria && autorizado

/-- Son las causas de la LOSEP. Si no hubo pago, el intercambio docente cumple también esa ley. -/
theorem intercambio_docente_cumple_losep (c : CausaDeIntercambio) (n k a : Bool)
    (h : intercambioDocenteValido c n k a = true) : LOSEP.intercambioValido c n false = true := by
  simp only [intercambioDocenteValido, LOSEP.intercambioValido, Bool.and_eq_true] at *
  simp [h.1.1.1, h.1.1.2]

/-! ## Arts. 169 y 177: preferencias -/

/-- Rasgos de un candidato que dan preferencia. -/
structure Candidato where
  resideDondeEstaLaVacante : Bool
  mesesFiscalEnZonaRural : Nat
  pideTraslado : Bool
  mujerJefaDeFamilia : Bool
  discapacidadCertificada : Bool
  deriving Repr, DecidableEq

/-- Art. 177: tienen preferencia quienes "tengan su domicilio y residan en el lugar donde exista la
vacante", "los docentes fiscales que hayan laborado por más de dos años en zonas rurales y soliciten su
traslado", "las docentes mujeres jefas de familia" y quienes "tengan alguna discapacidad
certificada". -/
def tienePreferencia (c : Candidato) : Bool :=
  c.resideDondeEstaLaVacante || (decide (24 < c.mesesFiscalEnZonaRural) && c.pideTraslado) ||
    c.mujerJefaDeFamilia || c.discapacidadCertificada

/-- Dos años exactos en zona rural no bastan: el texto pide más. -/
example : tienePreferencia ⟨false, 24, true, false, false⟩ = false := by decide
example : tienePreferencia ⟨false, 25, true, false, false⟩ = true := by decide

/-- Art. 169: entre las solicitudes de traslado se prioriza a los docentes "que tengan discapacidad
debidamente acreditada, y de aquellos que tengan una antigüedad superior a dos años en la carrera
educativa." Meses de antigüedad. -/
def trasladoPrioritario (discapacidadAcreditada : Bool) (mesesDeAntiguedad : Nat) : Bool :=
  discapacidadAcreditada || decide (24 < mesesDeAntiguedad)

example : trasladoPrioritario false 24 = false ∧ trasladoPrioritario true 0 = true := by decide

end LeyesEcuador.Educacion
