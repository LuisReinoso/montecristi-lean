import LeyesEcuador.FuncionLegislativa.LoflMayorias

/-!
# Juicio político a las autoridades (Ley Orgánica de la Función Legislativa, Arts. 78 a 85)

Autor: Daniel Sánchez

Quién puede ser enjuiciado y hasta cuándo, las firmas, los plazos de cada paso y
los votos para archivar, seguir y censurar. La Constitución (Art. 131) fija las
firmas y los votos de la censura; esta ley pone el procedimiento y extiende los
dos tercios a quienes dirigen políticas públicas sin ser ministros. El juicio a la
Presidencia de la República está en `LoflJuicioPresidencial.lean`.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Arts. 78 y 79: sujetos y solicitud -/

/-- Los grupos que la ley distingue al fijar los votos (Arts. 78 y 85). -/
inductive CargoLofl where
  | ministro
  /-- "Las y los secretarios nacionales, ministros sectoriales y ministros coordinadores" y quienes
  ejercen funciones de rectoría (Art. 78). -/
  | rectorDePoliticaPublica
  | electoralOJudicatura
  /-- Las demás autoridades del Art. 131 de la Constitución. -/
  | otraDelArt131
  deriving Repr, DecidableEq

/-- Art. 78: el juicio cabe "durante el ejercicio de su cargo y hasta un año después de terminado",
y para quienes tienen rectoría "hasta un año después de concluido el mismo". Es la regla del Art.
131 de la Constitución (`juzgablePorCese`). -/
def enjuiciable (_c : CargoLofl) (enElCargo : Bool) (diasDesdeQueCesa : Nat) : Bool :=
  juzgablePorCese enElCargo diasDesdeQueCesa

/-- Los requisitos del Art. 79. -/
structure SolicitudDeJuicio where
  firmas : Nat
  miembros : Nat
  declaraFirmasVeridicas : Bool
  anunciaTodaLaPrueba : Bool
  acompanaODescribeDocumentos : Bool
  deriving Repr

/-- Art. 79: la solicitud lleva "las firmas de respaldo de al menos una cuarta parte de las y los
miembros de la Asamblea Nacional" en un formulario "en el que se declare que las firmas son
verídicas y que corresponden a sus titulares", y "contendrá el anuncio de la totalidad de la prueba
que se presentará". -/
def solicitudCompleta (s : SolicitudDeJuicio) : Bool :=
  puedeSolicitarJuicioAutoridad s.firmas s.miembros && s.declaraFirmasVeridicas
    && s.anunciaTodaLaPrueba && s.acompanaODescribeDocumentos

/-- Con 151 integrantes hacen falta 38 firmas. -/
example : solicitudCompleta ⟨38, 151, true, true, true⟩ = true ∧
    solicitudCompleta ⟨37, 151, true, true, true⟩ = false := by decide

/-- Art. 79: "La prueba no anunciada con oportunidad no podrá ser actuada, salvo que a la fecha de
la presentación de la solicitud no se contaba con la prueba o no se la conocía." -/
def pruebaActuable (anunciada seContabaConElla seLaConocia : Bool) : Bool :=
  anunciada || !seContabaConElla || !seLaConocia

/-! ## Arts. 80 a 82: plazos -/

/-- Art. 80: la Presidencia de la Asamblea tiene "un plazo máximo de cinco días" para avisar al
Consejo de Administración Legislativa, que con varias solicitudes simultáneas "podrá extenderse a un
máximo de diez días". -/
def diasParaAvisarAlCal (variasSimultaneas : Bool) : Nat := if variasSimultaneas then 10 else 5

/-- Art. 80: el informe de la Unidad de Técnica Legislativa se remite "en el plazo máximo tres días"
y el Consejo verifica los requisitos "en un plazo máximo de diez días, desde la fecha de
conocimiento de la solicitud". El informe entra dentro de ese plazo. -/
theorem informe_cabe_en_la_verificacion (dia : Nat) (h : dia ≤ 3) : dia + 7 ≤ 10 := by omega

/-- Los plazos máximos hasta el informe de la comisión. Art. 80: aviso (5), verificación (10),
remisión a la comisión "en un plazo máximo de tres días" (3) y conocimiento del pleno de la comisión
"dentro del plazo máximo de cinco días" (5). Art. 81: calificación "dentro del plazo de cinco días
desde la recepción de la solicitud" (5), contestación "en el plazo de quince días" (15) y prueba,
"el plazo de diez días adicionales" (10). Art. 82: informe "en el plazo de cinco días" (5). Se toma
como recepción el día en que el pleno de la comisión conoce la solicitud (I-2617). -/
def plazosHastaElInforme : List Nat := [5, 10, 3, 5, 5, 15, 10, 5]

theorem informe_en_58_dias : plazosHastaElInforme.sum = 58 := by decide

/-- Art. 82: el informe puede tener "una prórroga de hasta cinco días adicionales". Si no se
aprueba, las actas van a la Presidencia "en el plazo de dos días". Después se notifica "en el plazo
máximo de dos días". Art. 83: el Pleno lo recibe en el orden del día "en el plazo de cinco días".
Duración máxima hasta que el tema entra al Pleno. -/
def diasHastaElPleno (variasSimultaneas prorroga sinInformeAprobado : Bool) : Nat :=
  plazosHastaElInforme.sum + (if variasSimultaneas then 5 else 0) + (if prorroga then 5 else 0)
    + (if sinInformeAprobado then 2 else 0) + 2 + 5

/-- El trámite más corto de los máximos toma 65 días y el más largo, 77. -/
theorem entre_65_y_77_dias (a b c : Bool) : 65 ≤ diasHastaElPleno a b c ∧ diasHastaElPleno a b c ≤ 77 := by
  cases a <;> cases b <;> cases c <;> decide

/-- Art. 80.1: se acumulan las solicitudes "en caso de identidad en el sujeto y conexidad en los
hechos y que puedan ser tramitadas en los mismos tiempos procesales". -/
def acumulables (mismoSujeto hechosConexos mismosTiempos : Bool) : Bool :=
  mismoSujeto && hechosConexos && mismosTiempos

/-- Art. 81: si llega otra solicitud durante un juicio, el plazo para conocerla "correrá a partir de
la finalización del proceso en curso al interior de la Comisión". Último día para conocerla. -/
def ultimoDiaParaConocer (recepcion : Nat) (finDelProcesoEnCurso : Option Nat) : Nat :=
  match finDelProcesoEnCurso with
  | none => recepcion + 5
  | some f => max recepcion f + 5

/-- Los juicios van en fila: el segundo nunca se conoce antes por tener otro en curso. -/
theorem juicio_en_curso_solo_retrasa (r f : Nat) :
    ultimoDiaParaConocer r none ≤ ultimoDiaParaConocer r (some f) := by
  simp only [ultimoDiaParaConocer]
  omega

/-- Art. 81.1: ante la comisión, cada parte expone sus pruebas "por el lapso máximo de tres horas";
las preguntas son de "diez minutos"; "La contestación de los asambleístas solicitantes será de
máximo diez minutos por pregunta"; y las demás comparecencias "tendrán una duración máxima de
treinta minutos". Minutos de una parte que recibe `preguntas`, sin contar réplicas. -/
def minutosAnteLaComision (preguntas : Nat) : Nat := 3 * 60 + (10 + 10) * preguntas

/-- Con una pregunta de cada integrante de una comisión de diez, seis horas y veinte minutos por
parte. -/
example : minutosAnteLaComision 10 = 6 * 60 + 20 := by decide

/-! ## Art. 83: qué decide el Pleno con el informe -/

/-- Lo que llega de la comisión. -/
inductive InformeDeComision where
  | recomiendaArchivo
  /-- No hubo informe aprobado: llegan las actas y las posiciones. -/
  | sinAprobar
  | recomiendaJuicio
  deriving Repr, DecidableEq

/-- Art. 83, numeral 1: para ir a juicio contra el informe hace falta "el voto favorable de la
mayoría absoluta de sus integrantes". Numeral 2: sin informe aprobado basta "el voto favorable de la
mayoría simple de sus integrantes". Numeral 3: si el informe recomienda el juicio, "se procederá
directamente y sin más trámite, al juicio político". La mayoría simple se cuenta sobre los presentes
(I-2603). -/
def hayJuicioPolitico (i : InformeDeComision) (votos presentes miembros : Nat) : Bool :=
  match i with
  | .recomiendaArchivo => absolutaLofl votos miembros
  | .sinAprobar => mayoriaSimple votos presentes
  | .recomiendaJuicio => true

/-- Art. 83, numerales 1 y 2: archivar pide "el voto favorable de la mayoría simple de sus
integrantes" en los dos casos. Si el informe recomienda el juicio, el artículo no permite archivar
en este paso. -/
def archivaElPleno (i : InformeDeComision) (votos presentes : Nat) : Bool :=
  match i with
  | .recomiendaJuicio => false
  | _ => mayoriaSimple votos presentes

/-- Lo que pasa en la comisión cambia el costo del juicio: con 77 presentes y 40 votos, hay juicio
si la comisión no aprobó ningún informe y no lo hay si aprobó uno que recomienda archivar. -/
theorem el_informe_cambia_el_costo :
    hayJuicioPolitico .sinAprobar 40 77 151 = true ∧
      hayJuicioPolitico .recomiendaArchivo 40 77 151 = false ∧
      hayJuicioPolitico .recomiendaJuicio 0 77 151 = true := by decide

/-- Los votos que vencen un informe de archivo bastan también si no hubo informe. -/
theorem vencer_el_archivo_es_lo_mas_dificil (i : InformeDeComision) (v p n : Nat) (hp : p ≤ n)
    (h : hayJuicioPolitico .recomiendaArchivo v p n = true) : hayJuicioPolitico i v p n = true := by
  cases i
  · exact h
  · exact absoluta_alcanza_simple v p n hp h
  · rfl

/-- Art. 83: en todos los casos la convocatoria se notifica "con al menos setenta y dos horas de
anticipación a la fecha prevista para la sesión del Pleno". Si el Pleno resolvió ir a juicio en
contra del informe o sin él, el juicio entra al orden del día "en el plazo máximo de cinco días". -/
def convocatoriaAlJuicioValida (horasDeAnticipacion : Nat) (enSesionPosterior : Bool)
    (diasHastaElOrdenDelDia : Nat) : Bool :=
  decide (72 ≤ horasDeAnticipacion) && (!enSesionPosterior || decide (diasHastaElOrdenDelDia ≤ 5))

/-! ## Arts. 84 y 85: juicio, censura y destitución -/

/-- Art. 84: la interpelación dura "el lapso de dos horas", la defensa "el lapso máximo de tres
horas", cada parte replica "por un tiempo máximo de una hora" y en el debate cada asambleísta habla
"por el tiempo máximo de diez minutos, sin derecho a réplica". En minutos. -/
def minutosDelJuicio (intervienen : Nat) : Nat := 120 + 180 + 2 * 60 + 10 * intervienen

/-- Si hablan los 151, el juicio dura 32 horas y 10 minutos. -/
example : minutosDelJuicio 151 = 32 * 60 + 10 := by decide

/-- Los votos del Art. 85: "la mayoría absoluta de los miembros de la Asamblea Nacional", "con
excepción de las ministras o ministros de Estado, secretarios nacionales, ministros sectoriales,
ministros coordinadores, demás funcionarios que ejerzan funciones de rectoría, y las y los miembros
de la Función Electoral y del Consejo de la Judicatura", que piden la mayoría calificada. Art. 84:
"De no presentarse al término del debate, una moción de censura y destitución, se archivará la
solicitud." -/
def censuraAutoridad (c : CargoLofl) (hayMocion : Bool) (votos miembros : Nat) : Bool :=
  hayMocion &&
    match c with
    | .otraDelArt131 => absolutaLofl votos miembros
    | _ => calificada votos miembros

/-- El grupo del Art. 131 de la Constitución. Quien ejerce rectoría sin ser ministro no está entre
sus excepciones y cae en la regla general, si el cargo se lee a la letra (I-2618). -/
def cargoConstitucional : CargoLofl → CargoJuicio
  | .ministro => .ministro
  | .rectorDePoliticaPublica => .otro
  | .electoralOJudicatura => .electoralOJudicatura
  | .otraDelArt131 => .otro

/-- Toda censura válida con esta ley alcanza los votos que pide la Constitución. -/
theorem censura_alcanza_art131 (c : CargoLofl) (m : Bool) (v n : Nat) (hn : 4 ≤ n)
    (h : censuraAutoridad c m v n = true) :
    votosParaCensurar (cargoConstitucional c) v n = true := by
  simp only [censuraAutoridad, Bool.and_eq_true] at h
  cases c
  · exact h.2
  · exact dos_tercios_es_mayoria_de_la_asamblea v n hn h.2
  · exact h.2
  · exact (absolutaLofl_es_la_de_la_constitucion v n).symm.trans h.2

/-- La ley protege más a quien dirige una secretaría nacional: con 80 votos de 151, la Constitución
leída a la letra la censura y esta ley no. -/
theorem rectoria_mas_protegida :
    votosParaCensurar (cargoConstitucional .rectorDePoliticaPublica) 80 151 = true ∧
      censuraAutoridad .rectorDePoliticaPublica true 80 151 = false := by decide

/-- Para los ministros y para la Función Electoral y la Judicatura, la ley y la Constitución piden
lo mismo. -/
theorem ministros_como_art131 (v n : Nat) :
    censuraAutoridad .ministro true v n = votosParaCensurar .ministro v n ∧
      censuraAutoridad .electoralOJudicatura true v n
        = votosParaCensurar .electoralOJudicatura v n := by
  simp [censuraAutoridad, votosParaCensurar, calificada]

/-- Art. 85: la persona censurada "no podrá ejercer ningún cargo, en el sector público por un plazo
de dos años". Si ya dejó el cargo, la prohibición es por "dos años posteriores a la Resolución de
censura". Los dos años son 730 días. -/
def inhabilitadaPorCensura (diasDesdeLaCensura : Nat) : Bool := decide (diasDesdeLaCensura ≤ 730)

/-- Dejar el cargo no evita la prohibición: un año después de salir todavía cabe el juicio, y los
dos años corren desde la censura. Queda fuera del sector público hasta tres años después de haber
salido, sin contar lo que tarde el trámite. -/
theorem renunciar_no_evita_la_inhabilitacion (c : CargoLofl) :
    enjuiciable c false 365 = true ∧ inhabilitadaPorCensura 730 = true ∧ 365 + 730 = 3 * 365 := by
  cases c <;> decide

end LeyesEcuador.FuncionLegislativa
