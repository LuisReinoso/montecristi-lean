import LeyesEcuador.LOGJCC.NormasComunes
import LeyesEcuador.LOGJCC.ControlAbstracto
import LeyesEcuador.Constitucion.Participacion

/-!
# Corte Constitucional: integración, designación, mayorías y plazos (LOGJCC, Arts. 146, 148 a 153, 155, 160, 164, 171 a 174, 176, 179 a 183, 185, 186, 190, 191 y 197 a 199)

Autor: Daniel Sánchez

Las mayorías del Pleno (cinco votos, dos terceras partes, siete votos), los plazos de los
dictámenes sobre juicio político, destitución, abandono del cargo y disolución de la Asamblea,
la integración y renovación de la Corte, los requisitos e inhabilidades de sus jueces, y los
términos del concurso de designación. Se comparan con los Arts. 431 a 434 de la Constitución
(`Organismos.lean`) y con el respaldo de firmas del Art. 103 (`Participacion.lean`).

Las dos terceras partes "de los integrantes del Pleno" se cuentan sobre los nueve jueces
(I-1113).
-/

namespace LeyesEcuador.LOGJCC

open Constitucion (alMenos miembrosCorte aniosPeriodoCorte aniosEntreRenovaciones
  CandidaturaCorte cumpleArt433 sinDirectivaReciente)

/-! ## Mayorías del Pleno -/

/-- Art. 190: "Las decisiones se tomarán por al menos cinco votos de las juezas o jueces de la
Corte, excepto en el caso de la destitución de una jueza o juez, evento en el cual se requiere
el voto conforme de las dos terceras partes del Pleno." El Art. 191, numeral 1, pide para elegir
a la Presidenta o Presidente "por lo menos cinco votos de sus integrantes". -/
def votosOrdinarios : Nat := 5

/-- Art. 190: "El Quórum deliberatorio del Pleno será de cinco juezas o jueces." -/
def quorumDeliberatorio : Nat := 5

/-- Arts. 148 a 152 y 185: las dos terceras partes de los integrantes del Pleno. -/
def dosTerciosDelPleno (votos : Nat) : Bool := alMenos 2 3 votos miembrosCorte

/-- Art. 160: "La promulgación de un dictamen interpretativo requiere el voto conforme de siete
de las juezas o jueces de la Corte Constitucional." -/
def votosDictamenInterpretativo : Nat := 7

/-- Las dos terceras partes de nueve son seis votos. -/
theorem dos_tercios_son_seis (v : Nat) : dosTerciosDelPleno v = decide (6 ≤ v) := by
  rw [Bool.eq_iff_iff]
  simp only [dosTerciosDelPleno, alMenos, decide_eq_true_eq]
  unfold miembrosCorte
  omega

/-- Los cinco votos ordinarios son la mayoría del Art. 90 para las sentencias de control. -/
theorem cinco_como_el_art90 : decisionAdoptada votosOrdinarios = true := rfl

/-- Tres escalones: cinco votos, seis (dos tercios) y siete (dictamen interpretativo). Cinco
votos no destituyen ni interpretan. -/
theorem tres_mayorias :
    votosOrdinarios < 6 ∧ 6 < votosDictamenInterpretativo
      ∧ dosTerciosDelPleno votosOrdinarios = false
      ∧ dosTerciosDelPleno votosDictamenInterpretativo = true := by decide

/-- Con el quórum mínimo de cinco presentes, la decisión exige unanimidad. -/
theorem quorum_minimo_unanimidad : quorumDeliberatorio = votosOrdinarios := rfl

/-- Art. 185: las causales de cesación las determina el Pleno "con el voto favorable de las dos
terceras partes de sus integrantes." Es la misma mayoría del Art. 431 de la Constitución. -/
theorem cesacion_como_la_constitucion (v : Nat) :
    dosTerciosDelPleno v = Constitucion.puedeDestituirMiembroCC v miembrosCorte := rfl

/-- Art. 186, numeral 3, letra b: el Pleno, sin la jueza o juez acusado, decide iniciar el
procedimiento de destitución "con el voto favorable de la mayoría, se aclara que la mayoría
corresponde a cinco (5) votos, teniendo la Presidenta o Presidente el voto dirimente." -/
def iniciaDestitucion (votos : Nat) : Bool := decide (votosOrdinarios ≤ votos)

/-- Sin el acusado votan ocho: cinco de ocho bastan para iniciar, pero para destituir hacen
falta seis. -/
example : iniciaDestitucion 5 = true ∧ dosTerciosDelPleno 5 = false := ⟨rfl, rfl⟩

/-! ## Arts. 148 a 152: dictámenes sobre el Presidente y la Asamblea -/

/-- Plazos de un dictamen: días hasta el proyecto del ponente, horas para convocar al Pleno y
horas para emitir el dictamen. -/
structure PlazosDictamen where
  diasProyecto : Nat
  horasProyecto : Nat
  horasConvocatoria : Nat
  horasDictamen : Nat
  deriving Repr

/-- Art. 148: el ponente "presentará el proyecto de dictamen en el plazo de tres días a partir de
la fecha del sorteo"; la Presidenta o Presidente "convocará a sesión al Pleno, dentro de las
veinticuatro horas siguientes"; "El dictamen será emitido dentro de las cuarenta y ocho horas
de presentado el proyecto por la jueza o juez ponente, y se resolverá con las dos terceras
partes de los integrantes del Pleno." -/
def plazosJuicioPolitico : PlazosDictamen := ⟨3, 72, 24, 48⟩

/-- Art. 149: "El proyecto de dictamen será presentado dentro de las veinticuatro horas del
sorteo"; en lo demás se sigue el Art. 148. "La causa se resolverá con el voto de las dos
terceras partes de los integrantes del Pleno." -/
def plazosDestitucionPresidente : PlazosDictamen := ⟨1, 24, 24, 48⟩

/-- Art. 151: el decreto de disolución de la Asamblea, "antes de ser publicado en el Registro
Oficial, deberá ser entregado en la Secretaría General de la Corte Constitucional para que la
misma emita su dictamen constitucional." "El expediente se resolverá con el voto de las dos
terceras partes de los integrantes del Pleno."

Art. 153: "Solo si el dictamen de la Corte Constitucional se pronuncia por la
constitucionalidad de la solicitud de juicio político, la moción de destitución o el decreto de
disolución de la Asamblea Nacional, podrá continuar el juicio político, la discusión y votación
de la moción de destitución o, en su caso, de la disolución de la Asamblea Nacional." El
dictamen favorable es el que reúne los dos tercios. -/
def puedeContinuar (votosPorLaConstitucionalidad : Nat) : Bool :=
  dosTerciosDelPleno votosPorLaConstitucionalidad

/-- Cinco votos por la constitucionalidad no bastan para que siga el juicio político, la
destitución o la disolución. -/
example : puedeContinuar 5 = false ∧ puedeContinuar 6 = true := ⟨rfl, rfl⟩

/-- Art. 152: el ponente "presentará un informe en veinticuatro horas." El Art. 152 remite al
trámite del Art. 151, que no fija más plazos: la convocatoria y el dictamen no tienen término
en la ley. -/
def horasInformeDisolucion : Nat := 24

/-- Horas, a lo sumo, desde el sorteo hasta el dictamen. -/
def horasTotalesDictamen (p : PlazosDictamen) : Nat :=
  p.horasProyecto + p.horasConvocatoria + p.horasDictamen

/-- Juicio político: seis días; destitución del Presidente: cuatro días. -/
theorem juicio_politico_seis_dias :
    horasTotalesDictamen plazosJuicioPolitico = 6 * 24
      ∧ horasTotalesDictamen plazosDestitucionPresidente = 4 * 24 := ⟨rfl, rfl⟩

/-- Art. 150: el Pleno se convoca "Hasta veinticuatro horas después" de recibida la solicitud y
"emitirá su dictamen dentro de las veinticuatro horas siguientes a la hora de inicio de la
sesión." "El dictamen de abandono requerirá la votación de al menos las dos terceras partes de
los integrantes del Pleno de la Corte Constitucional." -/
def horasDictamenAbandono : Nat := 24 + 24

/-- El abandono del cargo es el dictamen más rápido: dos días. -/
theorem abandono_mas_rapido :
    horasDictamenAbandono < horasTotalesDictamen plazosDestitucionPresidente := by decide

/-! ## Arts. 146 y 164: conflictos de competencia e incumplimiento de sentencias -/

/-- Art. 146, numeral 1: si la requerida se niega "o de guardar silencio la requerida, por el
término de quince días, aquella podrá acudir a la Corte Constitucional". -/
def puedeDemandarConflicto (requeridaSeNego : Bool) (diasDeSilencio : Nat) : Bool :=
  requeridaSeNego || !dentroDe 15 diasDeSilencio

example : puedeDemandarConflicto false 15 = false ∧ puedeDemandarConflicto false 16 = true :=
  ⟨rfl, rfl⟩

/-- Art. 164, numeral 2: el juez remite el expediente y su informe, "para lo cual tendrá un
término de cinco días desde el momento en que el interesado hizo la solicitud." Numeral 3: si se
rehúsa "o lo haga fuera del término establecido en el numeral anterior", el afectado acude a la Corte "dentro de los diez días siguientes al vencimiento del
término señalado". -/
def puedeAcudirDirectamente (remitioEnTermino : Bool) (diasDesdeLaSolicitud : Nat) : Bool :=
  !remitioEnTermino && 5 < diasDesdeLaSolicitud && diasDesdeLaSolicitud ≤ 5 + 10

/-- La ventana para acudir directamente es del día 6 al 15. -/
example : puedeAcudirDirectamente false 5 = false ∧ puedeAcudirDirectamente false 6 = true
    ∧ puedeAcudirDirectamente false 15 = true ∧ puedeAcudirDirectamente false 16 = false := by
  decide

/-! ## Art. 155: legitimación para pedir una interpretación -/

/-- Art. 155, numeral 6: pueden pedir dictamen de interpretación "Las personas que cuenten con el
respaldo del cero punto veinticinco por ciento del registro electoral nacional." Es el mismo
porcentaje de la iniciativa normativa del Art. 103 de la Constitución, que el modelo reutiliza. -/
def respaldoInterpretacion (firmas registro : Nat) : Bool :=
  Constitucion.alcanza .iniciativaNormativa firmas registro

/-- Con un registro de 13,7 millones, hacen falta 34.250 firmas. -/
example : respaldoInterpretacion 34250 13700000 = true
    ∧ respaldoInterpretacion 34249 13700000 = false := by decide

/-! ## Arts. 171 a 174: integración, requisitos e inhabilidades -/

/-- Art. 171: "La Corte Constitucional está integrada por nueve miembros quienes ostentan el
título de juezas o jueces." "Dichas juezas o jueces desempeñarán sus funciones por un período
institucional de nueve años, y no podrán ser reelegidos inmediatamente." "La renovación de las
juezas o jueces de la Corte Constitucional será por tercios, cada tres años." Las tres cifras son
las del Art. 432 de la Constitución. -/
theorem integracion_como_la_constitucion :
    (9, 9, 3) = (miembrosCorte, aniosPeriodoCorte, aniosEntreRenovaciones) := rfl

/-- Art. 172: ser ecuatoriano y estar "en ejercicio de sus derechos de participación política",
"Tener título de tercer nivel en Derecho legalmente reconocido en el país", haber ejercido "por
un lapso mínimo de diez años" y "Demostrar probidad y ética, que será valorada a través del
concurso público." -/
def cumpleArt172 (c : CandidaturaCorte) : Bool :=
  c.ecuatoriano && c.enEjercicioDerechosPoliticos && c.tituloTercerNivelDerecho
    && decide (10 ≤ c.aniosEjercicio) && c.probidad

/-- Art. 173, numeral 1: no pueden ser jueces "Quienes pertenezcan o hayan pertenecido a la
directiva de un partido o movimiento político en los diez años inmediatamente anteriores a su
postulación." -/
def inhabilidadPartidista (c : CandidaturaCorte) : Bool := !sinDirectivaReciente c.aniosDesdeDirectiva

/-- La ley reparte el Art. 433 de la Constitución en dos artículos: los requisitos del Art. 172
más la inhabilidad partidista del Art. 173 son exactamente el Art. 433. -/
theorem requisitos_como_la_constitucion (c : CandidaturaCorte) :
    (cumpleArt172 c && !inhabilidadPartidista c) = cumpleArt433 c := by
  simp [cumpleArt172, inhabilidadPartidista, cumpleArt433]

/-- Art. 174: quien tiene una incompatibilidad debe cesar en ella; "Si no lo hace en el término
de diez días siguientes a su designación, se presume que no acepta el cargo." -/
def presumeNoAceptacion (cesoLaIncompatibilidad : Bool) (diasDesdeLaDesignacion : Nat) : Bool :=
  !cesoLaIncompatibilidad && !dentroDe 10 diasDesdeLaDesignacion

/-- Art. 176: la recusación la resuelve la Presidenta o Presidente "de manera definitiva en el
término de tres días." -/
def diasRecusacion : Nat := 3

/-! ## Arts. 179 a 183: designación -/

/-- Art. 179, numeral 2: "La Comisión Calificadora estará integrada por dos personas nombradas
por la Función Legislativa, dos por la Función Ejecutiva y dos por la Función de Transparencia y
Control Social". Es la comisión del Art. 434 de la Constitución. -/
def integrantesComisionCalificadora : Nat := 2 + 2 + 2

theorem comision_como_la_constitucion :
    integrantesComisionCalificadora = Constitucion.integrantesComision := rfl

/-- Art. 179, numeral 1: el pedido a las funciones se hace "con una antelación de seis meses a la
conclusión del período de la terna"; ellas designan a sus delegados "en el término de diez
días". Numeral 3: los miembros se posesionan "en el término de cinco días desde su
designación". -/
def mesesDeAntelacion : Nat := 6

/-- Art. 180, numeral 3: cada función debe "presentar, cada una, nueve candidatas o candidatos
alternados, de fuera de su seno". -/
def candidatosPorFuncion : Nat := 9

/-- Veintisiete candidaturas para tres vacantes: nueve por cada una. -/
theorem nueve_por_vacante :
    candidatosPorFuncion * 3 = 27 ∧ candidatosPorFuncion * 3 / Constitucion.miembrosPorRenovacion = 9 :=
  ⟨rfl, rfl⟩

/-- Art. 181, numeral 5: "Los méritos no podrán exceder del treinta por ciento de la puntuación
total." -/
def meritosValidos (puntosMeritos puntuacionTotal : Nat) : Bool :=
  decide (puntosMeritos * 100 ≤ puntuacionTotal * 30)

example : meritosValidos 30 100 = true ∧ meritosValidos 31 100 = false := by decide

/-- Art. 181, numeral 3: "de existir dos candidaturas en iguales condiciones, se preferirá la
candidatura de la mujer." Devuelve si gana la primera candidatura. -/
def ganaLaPrimera (puntos1 puntos2 : Nat) (mujer1 mujer2 : Bool) : Bool :=
  decide (puntos2 < puntos1) || (puntos1 == puntos2 && mujer1 && !mujer2)

/-- El desempate solo opera con puntajes iguales: un punto más gana siempre. -/
theorem desempate_solo_con_empate (p : Nat) (m1 m2 : Bool) :
    ganaLaPrimera (p + 1) p m1 m2 = true := by
  simp [ganaLaPrimera]

/-- Art. 182: las impugnaciones se reciben en "un período de quince días hábiles" y las
audiencias duran "por un término de quince días." -/
def diasImpugnaciones : Nat := 15

/-- Art. 183: la comparecencia oral "deberá realizarse en el término de cinco días siguientes a la
publicación." "Las personas elegibles serán examinadas en orden alfabético y no más de tres por
día." Días que, como mínimo, toma examinar a `n` personas. -/
def diasMinimosDeComparecencia (n : Nat) : Nat := (n + 2) / 3

/-- Los 27 candidatos de un concurso no se examinan en menos de nueve días. -/
example : diasMinimosDeComparecencia 27 = 9 := rfl

/-- Nunca se examina a más de tres por día. -/
theorem a_lo_sumo_tres_por_dia (n : Nat) : n ≤ 3 * diasMinimosDeComparecencia n := by
  simp only [diasMinimosDeComparecencia]
  omega

/-! ## Arts. 197 a 199: salas -/

/-- Art. 197: la Sala de Admisión "estará integrada por tres juezas o jueces constitucionales,
que actuarán mensualmente de manera rotativa." Art. 198: la Sala de Selección, "compuesta por
tres juezas o jueces que actuarán mensualmente de manera rotativa." Art. 199: las salas de
revisión, "compuestas, cada una, por tres juezas o jueces designados para cada caso por el
Pleno". -/
def juecesPorSala : Nat := 3

/-- Con nueve jueces caben exactamente tres salas a la vez, y ninguna sala decide sola lo que
requiere el Pleno. -/
theorem tres_salas : miembrosCorte / juecesPorSala = 3 ∧ juecesPorSala < quorumDeliberatorio :=
  ⟨rfl, by decide⟩

end LeyesEcuador.LOGJCC
