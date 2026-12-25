import LeyesEcuador.Basico

/-!
# Presidencia, ministros y consejos de igualdad (Constitución, Arts. 142, 144, 146, 149, 151 a 153 y 157, 147 y 154)

Autor: Daniel Sánchez

Requisitos para la candidatura, límite de reelección, y quién reemplaza a la
Presidencia y a la Vicepresidencia en las ausencias. El texto del Art. 144
es el vigente desde el referéndum del 4-II-2018 (R.O.-S. 180, 14-II-2018),
que volvió a limitar la reelección a una sola vez.
-/

namespace LeyesEcuador.Constitucion

/-- Lo que los Arts. 142 y 144 necesitan saber de una candidatura.
`vecesElecto` cuenta los períodos regulares para los que la persona ya fue elegida
Presidenta o Presidente (I-06, `mandatosQueCuentan`). -/
structure Candidatura where
  ecuatorianoPorNacimiento : Bool
  edadAlInscribirse : Nat
  enGoceDerechosPoliticos : Bool
  incursoEnInhabilidad : Bool
  vecesElecto : Nat
  deriving Repr

/-- Art. 142:

> La Presidenta o Presidente de la República debe ser ecuatoriano por
> nacimiento, haber cumplido treinta y cinco años de edad a la fecha de
> inscripción de su candidatura, estar en goce de los derechos políticos y no
> encontrarse incurso en ninguna de las inhabilidades o prohibiciones
> establecidas en la Constitución. -/
def cumpleArt142 (c : Candidatura) : Bool :=
  c.ecuatorianoPorNacimiento && 35 ≤ c.edadAlInscribirse
    && c.enGoceDerechosPoliticos && !c.incursoEnInhabilidad

/-- Art. 144, inciso segundo: "La Presidenta o Presidente de la República
permanecerá cuatro años en sus funciones y podrá ser reelecto por una sola
vez." -/
def aniosPeriodo : Nat := 4

/-- Cómo llegó una persona al cargo. -/
inductive OrigenDelMandato where
  /-- La elección de cada cuatro años. -/
  | eleccionRegular
  /-- La elección que sigue a la destitución (Art. 130). -/
  | eleccionTrasDestitucion
  /-- La elección que sigue a la disolución de la Asamblea (Art. 148). -/
  | eleccionTrasDisolucion
  /-- La Vicepresidencia que asume la Presidencia (Art. 146). -/
  | sucesion
  deriving Repr, DecidableEq

/-- Si un mandato cuenta para el límite de reelección de los Arts. 114 y 144. La Corte
Constitucional interpretó que quien llega por los Arts. 130, 146 o 148 solo completa el período
de otro (sentencia 002-10-SIC-CC, puntos 2 a 4; I-267). -/
def cuentaParaReeleccion : OrigenDelMandato → Bool
  | .eleccionRegular => true
  | _ => false

/-- Los mandatos de una persona que cuentan para el límite. -/
def mandatosQueCuentan (mandatos : List OrigenDelMandato) : Nat :=
  (mandatos.filter cuentaParaReeleccion).length

/-- Completar el período de otro no acerca a nadie al límite. -/
theorem completar_no_cuenta (o : OrigenDelMandato) (ms : List OrigenDelMandato)
    (h : o ≠ .eleccionRegular) : mandatosQueCuentan (o :: ms) = mandatosQueCuentan ms := by
  cases o <;> simp_all [mandatosQueCuentan, cuentaParaReeleccion]

/-- Art. 144: se puede postular quien no ha sido elegido o lo fue una vez, sin contar las
elecciones para completar un período (I-06 e I-267). -/
def puedeReelegirse (c : Candidatura) : Bool := c.vecesElecto ≤ 1

/-- Una candidatura es admisible si cumple los Arts. 142 y 144. -/
def admisible (c : Candidatura) : Bool := cumpleArt142 c && puedeReelegirse c

/-- Nadie puede ser elegido para un tercer período regular. -/
theorem sin_tercer_periodo (c : Candidatura) (h : 2 ≤ c.vecesElecto) :
    admisible c = false := by
  simp [admisible, puedeReelegirse]
  omega

/-- Quien completó un período tras la muerte cruzada y después ganó una elección regular puede
postularse una vez más; con dos elecciones regulares, ya no. -/
example : decide (mandatosQueCuentan [.eleccionTrasDisolucion, .eleccionRegular] ≤ 1) = true ∧
    decide (mandatosQueCuentan [.eleccionRegular, .eleccionRegular] ≤ 1) = false := by decide

/-- Nadie llega a la Presidencia antes de los 35 años. -/
theorem edad_minima (c : Candidatura) (h : admisible c = true) :
    35 ≤ c.edadAlInscribirse := by
  simp [admisible, cumpleArt142] at h
  exact h.1.1.1.2

/-! ## Arts. 146 y 149: ausencias y reemplazos -/

/-- Art. 146: "Se considerará ausencia temporal la enfermedad u otra circunstancia
de fuerza mayor que le impida ejercer su función durante un período máximo de tres
meses, o la licencia concedida por la Asamblea Nacional." Tres meses son 90 días
(I-29). -/
def ausenciaTemporal (fuerzaMayor : Bool) (diasImpedido : Nat) (licencia : Bool) : Bool :=
  licencia || (fuerzaMayor && diasImpedido ≤ 90)

/-- Una enfermedad de cuatro meses no es ausencia temporal; una licencia de la
Asamblea sí, sea cual sea su duración. -/
example : ausenciaTemporal true 120 false = false := by decide
example : ausenciaTemporal false 500 true = true := by decide

/-- Quién asume la Presidencia cuando faltan a la vez la Presidencia y la
Vicepresidencia. -/
inductive Sucesor where
  /-- La Presidenta o Presidente de la Asamblea Nacional. -/
  | presidenteAsamblea
  /-- Una elección convocada por el Consejo Nacional Electoral. -/
  | eleccion
  deriving Repr, DecidableEq

/-- Art. 146: "En el caso de que faltare un año o menos, la Presidenta o
Presidente de la Asamblea Nacional asumirá la Presidencia de la República por el
resto del período." Si faltan más de 365 días, el Consejo convoca elección "en el
término de cuarenta y ocho horas". -/
def sucesorVacanteDoble (diasQueFaltan : Nat) : Sucesor :=
  if diasQueFaltan ≤ 365 then .presidenteAsamblea else .eleccion

/-- Solo con más de un año por delante hay elección. -/
theorem eleccion_solo_con_mas_de_un_anio (dias : Nat) (h : sucesorVacanteDoble dias = .eleccion) :
    365 < dias := by
  unfold sucesorVacanteDoble at h
  split at h
  · cases h
  · omega

example : sucesorVacanteDoble 365 = .presidenteAsamblea := by decide
example : sucesorVacanteDoble 366 = .eleccion := by decide

/-- Art. 149: quien ejerza la Vicepresidencia "cumplirá los mismos requisitos,
estará sujeto a las mismas inhabilidades y prohibiciones establecidas para la
Presidenta o Presidente de la República, y desempeñará sus funciones por igual
período". Las prohibiciones incluyen el límite de reelección del Art. 144
(I-30); aquí `vecesElecto` cuenta los períodos regulares para los que la persona
fue elegida a la Vicepresidencia. -/
def cumpleArt149 (c : Candidatura) : Bool := admisible c

/-- Nadie puede ser elegido para un tercer período regular en la Vicepresidencia. -/
theorem vicepresidencia_sin_tercer_periodo (c : Candidatura) (h : 2 ≤ c.vecesElecto) :
    cumpleArt149 c = false :=
  sin_tercer_periodo c h

/-! ## Arts. 151 a 153: ministras y ministros de Estado -/

/-- Lo que los Arts. 151 y 152 necesitan saber de quien aspira a un ministerio.
Los grados de parentesco con quien ejerce la Presidencia o la Vicepresidencia
son `none` cuando no hay parentesco. -/
structure CandidatoMinistro where
  ecuatoriano : Bool
  enGoceDerechosPoliticos : Bool
  consanguinidad : Option Nat
  afinidad : Option Nat
  /-- Contrato del tipo que indica el Art. 152, numeral 2: obras públicas, prestación de servicios
  públicos o explotación de recursos naturales. -/
  contratistaDelEstado : Bool
  militarEnServicioActivo : Bool
  deriving Repr

/-- Art. 152, numeral 1: no pueden ser ministras o ministros "los parientes hasta
el cuarto grado de consanguinidad y segundo de afinidad de quienes ejerzan la
Presidencia o la Vicepresidencia de la República". -/
def parienteProhibido (c : CandidatoMinistro) : Bool :=
  (match c.consanguinidad with
    | some g => decide (g ≤ 4)
    | none => false)
    || (match c.afinidad with
    | some g => decide (g ≤ 2)
    | none => false)

/-- Art. 151 exige "ninguno de los casos de inhabilidad o incompatibilidad
previstos en la Constitución"; el modelo toma esas inhabilidades del Art. 152
(I-34). Los contratistas del Estado (numeral 2) y los militares y
policías en servicio activo (numeral 3) tampoco pueden ser ministros. -/
def puedeSerMinistro (c : CandidatoMinistro) : Bool :=
  c.ecuatoriano && c.enGoceDerechosPoliticos && !parienteProhibido c
    && !c.contratistaDelEstado && !c.militarEnServicioActivo

/-- Un ministro no es pariente prohibido de quien ejerce la Presidencia. -/
theorem ministro_sin_parientes_prohibidos (c : CandidatoMinistro)
    (h : puedeSerMinistro c = true) : parienteProhibido c = false := by
  simp only [puedeSerMinistro, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.2

def ministroBase : CandidatoMinistro := ⟨true, true, none, none, false, false⟩

example : puedeSerMinistro { ministroBase with consanguinidad := some 4 } = false := by decide
example : puedeSerMinistro { ministroBase with consanguinidad := some 5 } = true := by decide
example : puedeSerMinistro { ministroBase with afinidad := some 2 } = false := by decide
example : puedeSerMinistro { ministroBase with afinidad := some 3 } = true := by decide

/-- Art. 153: quienes "hayan ejercido la titularidad de los ministerios de Estado"
y "una vez hayan cesado en su cargo y durante los siguientes dos años" no pueden
formar parte del directorio de empresas con contratos con el Estado. El Art. 153
incluye a "las servidoras y servidores públicos de nivel jerárquico superior
definidos por la ley" y agrega "ni ser funcionarias o funcionarios de
instituciones financieras internacionales acreedoras del país". -/
def aniosRestriccionTrasCese : Nat := 2

def restringidoTrasCese (ministroONivelJerarquicoSuperior
    empresaConContratoOAcreedorInternacional : Bool) (aniosDesdeCese : Nat) : Bool :=
  ministroONivelJerarquicoSuperior && empresaConContratoOAcreedorInternacional && decide (aniosDesdeCese < aniosRestriccionTrasCese)

/-- Pasados dos años desde el cese, la restricción termina. -/
theorem restriccion_termina_a_los_dos_anios (aniosDesdeCese : Nat) (h : 2 ≤ aniosDesdeCese) :
    restringidoTrasCese true true aniosDesdeCese = false := by
  unfold restringidoTrasCese aniosRestriccionTrasCese
  simp only [Bool.true_and, decide_eq_false_iff_not]
  omega

/-- Quien dejó el cargo hace un año sigue restringido si la empresa tiene contrato con el
Estado; quien no ejerció ninguno de esos cargos no lo está (I-35). -/
example : restringidoTrasCese true true 1 = true := by decide
example : restringidoTrasCese false true 1 = false := by decide
example : restringidoTrasCese true false 1 = false := by decide

/-! ## Art. 157: consejos nacionales para la igualdad -/

/-- Art. 157: los consejos "se integrarán de forma paritaria, por representantes
de la sociedad civil y del Estado". Paritaria es igual número de cada lado. -/
def integracionParitaria (civil estado : Nat) : Bool := civil == estado

/-- En un consejo paritario el Estado nunca tiene más de la mitad de los
asientos. -/
theorem estado_no_es_mayoria (civil estado : Nat) (h : integracionParitaria civil estado = true) :
    estado * 2 ≤ civil + estado := by
  simp [integracionParitaria] at h
  omega

example : integracionParitaria 4 4 = true := by decide
example : integracionParitaria 4 3 = false := by decide

/-! ## Arts. 147 y 154: atribuciones del Presidente y de las ministras y ministros -/

/-- Art. 147: atribuciones del Presidente que el modelo usa, con quién recibe el acto. -/
inductive AtribucionPresidencial where
  /-- Art. 147, numeral 7: "Presentar anualmente a la Asamblea Nacional, el informe sobre el cumplimiento del
  Plan Nacional de Desarrollo". -/
  | informeAnualALaAsamblea
  /-- Art. 147, numeral 8: "Enviar la proforma del Presupuesto General del Estado a la Asamblea Nacional". -/
  | proformaALaAsamblea
  /-- Art. 147, numeral 15: "Convocar a la Asamblea Nacional a períodos extraordinarios de sesiones". -/
  | convocarExtraordinarios
  /-- Art. 147, numeral 12: "Sancionar los proyectos de ley aprobados por la Asamblea Nacional". -/
  | sancionarLey
  /-- Art. 147, numeral 18: "Indultar, rebajar o conmutar las penas, de acuerdo con la ley". -/
  | indultar
  deriving Repr, DecidableEq

def receptorDelActo : AtribucionPresidencial → Bool
  | .informeAnualALaAsamblea => true
  | .proformaALaAsamblea => true
  | .convocarExtraordinarios => true
  | .sancionarLey => false
  | .indultar => false

/-- Los informes y la proforma van a la Asamblea. -/
theorem informe_y_proforma_a_la_asamblea :
    receptorDelActo .informeAnualALaAsamblea = true ∧ receptorDelActo .proformaALaAsamblea = true :=
  ⟨rfl, rfl⟩

/-- Art. 154: las ministras y los ministros tienen, entre otras, "Ejercer la rectoría de las
políticas públicas del área a su cargo y expedir los acuerdos y resoluciones administrativas que
requiera su gestión", y "comparecer cuando sean convocados o sometidos a enjuiciamiento político". -/
def puedeExpedirAcuerdo (materiaDeSuArea requiereSuGestion : Bool) : Bool :=
  materiaDeSuArea && requiereSuGestion

theorem acuerdo_fuera_de_su_area_no_es_valido (requiere : Bool) :
    puedeExpedirAcuerdo false requiere = false := rfl

/-- Dentro de su área, el acuerdo que no requiere su gestión tampoco es válido. -/
theorem acuerdo_sin_gestion_no_es_valido (area : Bool) :
    puedeExpedirAcuerdo area false = false := by
  cases area <;> rfl

def debeComparecer (convocado sometidoAEnjuiciamientoPolitico : Bool) : Bool :=
  convocado || sometidoAEnjuiciamientoPolitico

theorem sin_convocatoria_no_comparece : debeComparecer false false = false := rfl

end LeyesEcuador.Constitucion
