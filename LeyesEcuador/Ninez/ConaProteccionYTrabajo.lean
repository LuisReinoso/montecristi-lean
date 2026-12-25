import LeyesEcuador.CodigoTrabajo.Aprendices
import LeyesEcuador.CodigoTrabajo.JornadaEspecial
import LeyesEcuador.CodigoTrabajo.ProteccionMenores
import LeyesEcuador.Ninez.ConaPrincipios

/-!
# Maltrato, denuncia y trabajo de adolescentes (Código de la Niñez y Adolescencia, Arts. 67 a 95)

Autor: Daniel Sánchez

Quién debe denunciar y en cuántas horas (Arts. 17 y 72), qué medidas puede tomar una entidad de
atención antes que la autoridad (Art. 79), la edad mínima y la jornada del trabajo (Arts. 82, 84 y
86), los trabajos prohibidos (Art. 87), el registro del contrato (Art. 88), el aprendizaje (Art.
90), el permiso municipal (Art. 93) y las sanciones (Art. 95).

Lean compara estas reglas con el Código del Trabajo: la jornada diaria y la duración del aprendizaje
son las mismas, y el Art. 84 limita además los días de la semana, cosa que el Art. 136 de ese código
no hace.
-/

namespace LeyesEcuador.Ninez

open CodigoTrabajo

/-! ## Arts. 72 y 79: denuncia y medidas urgentes -/

/-- Quién conoce el hecho. -/
inductive QuienConoce where
  /-- Lo sabe "por su profesión u oficio". -/
  | porProfesionUOficio
  | cualquierOtraPersona
  deriving Repr, DecidableEq

/-- Art. 72: quienes conocen el hecho por su profesión u oficio "deberán denunciarlo dentro de las
veinticuatro horas siguientes de dicho conocimiento". Los demás tienen el plazo general del Art. 17,
"cuarenta y ocho horas." -/
def horasParaDenunciar : QuienConoce → Nat
  | .porProfesionUOficio => 24
  | .cualquierOtraPersona => 48

/-- La denuncia de un profesional que llega a tiempo cumple también el plazo general. -/
theorem plazo_profesional_mas_corto {h : Nat} (hp : h ≤ horasParaDenunciar .porProfesionUOficio) :
    denunciaATiempo h = true := by
  simp only [horasParaDenunciar] at hp
  simp only [denunciaATiempo, decide_eq_true_eq]
  omega

/-- Un docente que denuncia a las 30 horas llega tarde; un vecino, no. -/
example : ¬ 30 ≤ horasParaDenunciar .porProfesionUOficio ∧ denunciaATiempo 30 = true := by decide

/-- Quién ordena o ejecuta una medida del Art. 79. -/
inductive QuienActua where
  | juez
  | autoridadAdministrativa
  | entidadDeAtencionAutorizada
  deriving Repr, DecidableEq

/-- Art. 79, numeral 1: sobre el allanamiento, "Esta medida sólo podrá ser decretada por el Juez de
la Niñez y Adolescencia". Las demás las ordenan "las autoridades administrativas y judiciales
competentes". En emergencia con indicios serios de agresión, amenaza o delito flagrante, "las
entidades de atención autorizadas podrán ejecutar provisionalmente las medidas de los numerales 2 a
9, 12 y 13". `numeral` es el número de la medida en la lista. -/
def puedeTomarLaMedida (q : QuienActua) (numeral : Nat) (emergencia : Bool) : Bool :=
  match q with
  | .juez => decide (1 ≤ numeral) && decide (numeral ≤ 13)
  | .autoridadAdministrativa => decide (2 ≤ numeral) && decide (numeral ≤ 13)
  | .entidadDeAtencionAutorizada =>
    emergencia && ((decide (2 ≤ numeral) && decide (numeral ≤ 9)) || numeral == 12 || numeral == 13)

/-- Solo el juez ordena el allanamiento. -/
theorem allanamiento_solo_juez (q : QuienActua) (e : Bool)
    (h : puedeTomarLaMedida q 1 e = true) : q = .juez := by
  cases q <;> cases e <;> simp_all [puedeTomarLaMedida]

/-- Todo lo que hace una entidad de atención lo puede ordenar la autoridad administrativa. -/
theorem entidad_dentro_de_la_autoridad (n : Nat) (e : Bool)
    (h : puedeTomarLaMedida .entidadDeAtencionAutorizada n e = true) :
    puedeTomarLaMedida .autoridadAdministrativa n e = true := by
  simp only [puedeTomarLaMedida, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h ⊢
  omega

/-- Suspender al agresor en su trabajo (10) o cerrar la entidad (11) no lo puede hacer por sí sola
una entidad de atención. -/
example : puedeTomarLaMedida .entidadDeAtencionAutorizada 10 true = false ∧
    puedeTomarLaMedida .entidadDeAtencionAutorizada 11 true = false := by decide

/-- Art. 79: la entidad lo pone "en conocimiento de la autoridad competente en el plazo máximo de
setenta y dos horas, para que disponga las medidas definitivas." -/
def avisoDeLaEntidadATiempo (horas : Nat) : Bool := decide (horas ≤ 72)

/-- Art. 80: "Salvo que ello sea imprescindible para su tratamiento y recuperación, se prohíbe
volver a someter a un niño, niña o adolescente víctima de alguna de las formas de maltrato o abuso
señalados en este título, a un mismo examen o reconocimiento médico legal." -/
def examenPermitido (yaPracticado imprescindibleParaTratarYRecuperar : Bool) : Bool :=
  !yaPracticado || imprescindibleParaTratarYRecuperar

/-! ## Arts. 82, 84 y 86: edad mínima y jornada -/

/-- Las cuatro condiciones del Art. 86 para las prácticas ancestrales formativas. -/
structure PracticaAncestral where
  /-- 1. "solamente tareas acordes con sus capacidades y etapa evolutiva". -/
  tareasAcordes : Bool
  /-- 2. "Que contribuyan a la formación y desarrollo de las destrezas y habilidades". -/
  formaDestrezas : Bool
  /-- 3. "Que transmitan valores y normas culturales". -/
  transmiteValores : Bool
  /-- 4. "en el ámbito y beneficio de la comunidad a la que pertenece". -/
  beneficiaALaComunidad : Bool
  deriving Repr, DecidableEq

def PracticaAncestral.cumple (p : PracticaAncestral) : Bool :=
  p.tareasAcordes && p.formaDestrezas && p.transmiteValores && p.beneficiaALaComunidad

/-- Art. 82: "Se fija en quince años la edad mínima para todo tipo de trabajo, incluido el servicio
doméstico, con las salvedades previstas en este Código, más leyes e instrumentos internacionales".
Art. 86: "La limitación de edad señalada en el artículo 82 no se aplicará a los trabajos
considerados como prácticas ancestrales formativas, siempre que reúnan las siguientes condiciones".
Las condiciones hablan del adolescente, así que la salvedad se lee desde los doce años (I-1906). -/
def edadMinimaCumplida (edad : Nat) (practica : Option PracticaAncestral) : Bool :=
  decide (15 ≤ edad) ||
    match practica with
    | some p => decide (12 ≤ edad) && p.cumple
    | none => false

/-- Sin práctica ancestral, la edad mínima es la del Código del Trabajo. -/
theorem edad_minima_como_codigo_del_trabajo (e : Nat) :
    edadMinimaCumplida e none = !trabajoProhibido e := by
  simp only [edadMinimaCumplida, trabajoProhibido, Bool.or_false]
  by_cases h : e < 15
  · have : ¬ 15 ≤ e := by omega
    simp [h, this]
  · have : 15 ≤ e := by omega
    simp [h, this]

/-- Una sola condición que falte quita la salvedad. -/
example : edadMinimaCumplida 13 (some ⟨true, true, true, true⟩) = true ∧
    edadMinimaCumplida 13 (some ⟨true, true, true, false⟩) = false ∧
    edadMinimaCumplida 11 (some ⟨true, true, true, true⟩) = false := by decide

/-- Art. 84: la jornada no puede "exceder de seis horas diarias durante un período máximo de cinco
días a la semana". El Código del Trabajo, Art. 48, repite la regla, así que se usa la suya. `semana`
trae las horas de cada día. -/
def jornadaDelArt84 (semana : List Nat) : Bool := jornadaAdolescenteArt48 semana

/-- La jornada del Art. 84 cumple siempre la del Art. 136 del Código del Trabajo: seis horas al día
y treinta a la semana. -/
theorem jornada_del_art84_cumple_art136 (s : List Nat)
    (h : jornadaDelArt84 s = true) : jornadaAdolescenteValida s = true :=
  art48_conforme_art136 s h

/-- Al revés no: cinco horas durante seis días cumplen el Art. 136 del Código del
Trabajo (treinta horas) y violan el Art. 84, que permite cinco días. -/
theorem seis_dias_violan_el_art84 :
    jornadaAdolescenteValida [5, 5, 5, 5, 5, 5] = true ∧
      jornadaDelArt84 [5, 5, 5, 5, 5, 5] = false := by decide

/-! ## Arts. 87, 88 y 90: trabajos prohibidos, contrato y aprendizaje -/

/-- Lo que rodea al trabajo de un adolescente, según los siete numerales del Art. 87. -/
structure CircunstanciasDelTrabajo where
  minaBasuralCamalOCantera : Bool := false
  substanciasPeligrosas : Bool := false
  lugarInconveniente : Bool := false
  maquinariaPeligrosaORuido : Bool := false
  agravaSuDiscapacidad : Bool := false
  prohibidoPorOtraNorma : Bool := false
  hogarConAntecedentesDeAbuso : Bool := false
  deriving Repr

/-- Art. 87, numeral 1: "En minas, basurales, camales, canteras e industrias extractivas de
cualquier clase". Numeral 4: "En actividades que requieran el empleo de maquinaria peligrosa o que
lo exponen a ruidos que exceden los límites legales de tolerancia". Numeral 7: "En hogares cuyos
miembros tengan antecedentes como autores de abuso o maltrato." Basta una circunstancia. -/
def trabajoAdolescenteProhibido (c : CircunstanciasDelTrabajo) : Bool :=
  c.minaBasuralCamalOCantera || c.substanciasPeligrosas || c.lugarInconveniente ||
    c.maquinariaPeligrosaORuido || c.agravaSuDiscapacidad || c.prohibidoPorOtraNorma ||
    c.hogarConAntecedentesDeAbuso

/-- Art. 87, numeral 6, y Código del Trabajo, Art. 138: lo que ese código prohíbe a menores de
dieciocho queda prohibido también aquí. -/
theorem lo_prohibido_en_el_codigo_del_trabajo (edad : Nat) (t : List TrabajoPeligroso)
    (h : tareaPermitida edad t = false) :
    trabajoAdolescenteProhibido { prohibidoPorOtraNorma := !tareaPermitida edad t } = true := by
  simp [trabajoAdolescenteProhibido, h]

/-- Art. 88: "El patrono tiene la obligación de registrar el contrato de trabajo en el plazo de
treinta días, sin perjuicio del derecho del adolescente para solicitar por sí mismo dicho registro."
-/
def registroDelContratoATiempo (diasDesdeElContrato : Nat) : Bool :=
  decide (diasDesdeElContrato ≤ 30)

/-- Art. 90: los contratos de aprendizaje "no durarán más de dos años, en el caso del trabajo
artesanal, y seis meses, en el trabajo industrial u otro tipo de trabajo." En meses. -/
def duracionMaximaDelAprendizaje (artesanal : Bool) : Nat := if artesanal then 24 else 6

/-- Es la misma duración que fija el Art. 157 del Código del Trabajo para adolescentes. -/
theorem aprendizaje_como_codigo_del_trabajo (artesanal : Bool) :
    duracionMaximaDelAprendizaje artesanal = duracionMaximaAprendizajeMeses true artesanal := by
  cases artesanal <;> rfl

/-- Art. 90: "En ningún caso la remuneración del adolescente aprendiz será inferior al 80% de la
remuneración que corresponde al adulto para este tipo de trabajo, arte u oficio." En centavos, sin
redondear hacia abajo. -/
def pagoDeAprendizValido (pago pagoDelAdulto : Nat) : Bool :=
  decide (80 * pagoDelAdulto ≤ 100 * pago)

/-- Quien paga el 80 % exacto paga al menos el mínimo del Código del Trabajo. -/
theorem pago_valido_cumple_codigo_del_trabajo {p a : Nat} (h : pagoDeAprendizValido p a = true) :
    remuneracionMinimaAprendiz a ≤ p := by
  simp only [pagoDeAprendizValido, decide_eq_true_eq] at h
  simp only [remuneracionMinimaAprendiz, porcentaje]
  show a * 80 / 100 ≤ p
  omega

example : pagoDeAprendizValido 38560 48200 = true ∧ pagoDeAprendizValido 38559 48200 = false := by
  decide

/-! ## Arts. 93 y 95: cuenta propia y sanciones -/

/-- Art. 93: los municipios otorgan permisos "para que los adolescentes que hayan cumplido quince
años ejerzan actividades económicas por cuenta propia, siempre que no sean de aquellas consideradas
como perjudiciales o nocivas o que se encuentren prohibidas en este u otros cuerpos legales." -/
def permisoMunicipalProcede (edad : Nat) (actividadNociva actividadProhibida : Bool) : Bool :=
  decide (15 ≤ edad) && decide (edad < 18) && !actividadNociva && !actividadProhibida

/-- Quién infringe las reglas del trabajo. -/
inductive InfractorLaboral where
  | progenitorOResponsable
  | empleadorOBeneficiario
  deriving Repr, DecidableEq

/-- Art. 95, numeral 2: "Multa de cincuenta a trescientos dólares, si los infractores son los
progenitores o responsables del cuidado". Numeral 3: "Multa de doscientos a mil dólares, si se trata
del empleador o cualquier persona que se beneficie directa o indirectamente del trabajo". Mínimo y
máximo. -/
def rangoDeMultaLaboral : InfractorLaboral → Centavos × Centavos
  | .progenitorOResponsable => (usd 50, usd 300)
  | .empleadorOBeneficiario => (usd 200, usd 1000)

def multaLaboralValida (i : InfractorLaboral) (monto : Centavos) : Bool :=
  decide ((rangoDeMultaLaboral i).1 ≤ monto) && decide (monto ≤ (rangoDeMultaLaboral i).2)

/-- El rango del empleador es más alto en los dos extremos. -/
theorem empleador_paga_mas :
    (rangoDeMultaLaboral .progenitorOResponsable).1 < (rangoDeMultaLaboral .empleadorOBeneficiario).1 ∧
      (rangoDeMultaLaboral .progenitorOResponsable).2 <
        (rangoDeMultaLaboral .empleadorOBeneficiario).2 := by decide

/-- Los rangos se cruzan: US$ 250 caben en los dos. -/
example : multaLaboralValida .progenitorOResponsable (usd 250) = true ∧
    multaLaboralValida .empleadorOBeneficiario (usd 250) = true := by decide

/-- Art. 95, numeral 4: "Clausura del establecimiento donde se realiza el trabajo, en caso de
reincidencia." -/
def procedeClausuraLaboral (infraccion reincidente : Bool) : Bool := infraccion && reincidente

end LeyesEcuador.Ninez
