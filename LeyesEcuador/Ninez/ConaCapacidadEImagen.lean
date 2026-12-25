import LeyesEcuador.Constitucion.Educacion
import LeyesEcuador.Ninez.ConaPrincipios

/-!
# Educación, imagen, reclutamiento y capacidad (Código de la Niñez y Adolescencia, Arts. 37 a 67.1)

Autor: Daniel Sánchez

La educación obligatoria (Art. 37), las sanciones escolares prohibidas (Art. 41), el uso de la
imagen (Art. 52), la reserva de antecedentes (Art. 54), la prohibición de reclutar y las
definiciones que agregó la ley del 2 de octubre de 2026 (Arts. 47.2, 57 y 67.1) y los actos que
una persona menor de edad puede celebrar (Arts. 65 y 66).

Lean prueba que el Art. 37 exige menos educación obligatoria que el Art. 28 de la Constitución, y
que un contrato de trabajo a los quince años vale para los dos códigos.
-/

namespace LeyesEcuador.Ninez

open Constitucion

/-! ## Art. 37: educación obligatoria y gratuita -/

/-- Art. 37: "La educación pública es laica en todos sus niveles, obligatoria hasta el décimo año de
educación básica y gratuita hasta el bachillerato o su equivalencia." El Art. 37 fija hasta dónde
llega la obligación y no dice nada del nivel inicial, que se lee como no obligatorio (I-1903). -/
def obligatoriaSegunElCodigo : Nivel → Bool
  | .basico => true
  | _ => false

def gratuitaSegunElCodigo : Nivel → Bool
  | .inicial | .basico | .bachillerato => true
  | _ => false

/-- Todo lo que el Código hace obligatorio lo es también en la Constitución. -/
theorem codigo_no_exige_mas (n : Nivel) (h : obligatoriaSegunElCodigo n = true) :
    obligatorio n = true := by
  cases n <;> simp_all [obligatoriaSegunElCodigo, obligatorio]

/-- El texto del Código se quedó corto: el Art. 28 de la Constitución, posterior y superior, hace
obligatorio el bachillerato y gratuito el tercer nivel. -/
theorem constitucion_exige_mas :
    obligatorio .bachillerato = true ∧ obligatoriaSegunElCodigo .bachillerato = false ∧
      gratuitaHastaTercerNivel .superiorTercerNivel = true ∧
      gratuitaSegunElCodigo .superiorTercerNivel = false := by decide

/-! ## Art. 41: sanciones en la escuela -/

/-- Sanciones escolares. Las cuatro primeras son las del Art. 41. -/
inductive SancionEscolar where
  | corporal
  | psicologicaAtentatoria
  | colectiva
  | exclusionPorCondicionPersonal
  | otra
  deriving Repr, DecidableEq

/-- Art. 41, numeral 4: "Medidas que impliquen exclusión o discriminación por causa de una condición
personal del estudiante, de sus progenitores, representantes legales o de quienes lo tengan bajo su
cuidado." Y: "en todo procedimiento orientado a establecer la responsabilidad de un niño, niña o
adolescente por un acto de indisciplina en un plantel educativo, se garantizará el derecho a la
defensa del estudiante y de sus progenitores o representantes." Una sanción vale si no es de las
prohibidas y hubo defensa. -/
def sancionEscolarValida (s : SancionEscolar) (huboDefensa : Bool) : Bool :=
  decide (s = .otra) && huboDefensa

/-- Una sanción a todo el curso no vale ni con defensa. -/
theorem sancion_colectiva_nunca_vale (d : Bool) : sancionEscolarValida .colectiva d = false := rfl

/-- Art. 41, numeral 4: "Se incluyen en esta prohibición las medidas discriminatorias por causa de
embarazo o maternidad de una adolescente. A ningún niño, niña o adolescente se le podrá negar la
matrícula o expulsar debido a la condición de sus padres." -/
def clasificarExpulsion (porEmbarazoOMaternidad porCondicionDeLosPadres : Bool) : SancionEscolar :=
  if porEmbarazoOMaternidad || porCondicionDeLosPadres then .exclusionPorCondicionPersonal
  else .otra

theorem expulsar_por_embarazo_no_vale (c d : Bool) :
    sancionEscolarValida (clasificarExpulsion true c) d = false := by
  cases c <;> cases d <;> rfl

/-! ## Arts. 47.2, 49, 52 y 54: entornos digitales, espectáculos, imagen y antecedentes -/

/-- Art. 47.2: "Cuando el incumplimiento de este deber genere una amenaza o vulneración de los
derechos de las niñas, niños y adolescentes, se adoptarán las medidas de protección previstas en
este Código". No supervisar, por sí solo, no trae la medida. -/
def medidaPorFaltaDeSupervision (incumpleElDeber generaAmenazaOVulneracion : Bool) : Bool :=
  incumpleElDeber && generaAmenazaOVulneracion

/-- Art. 49: "Se prohíbe el ingreso de niños, niñas y adolescentes a los espectáculos que hayan sido
calificados como inconvenientes para su edad." -/
def puedeIngresarAlEspectaculo (edad : Nat) (calificadoInconvenienteParaSuEdad : Bool) : Bool :=
  decide (18 ≤ edad) || !calificadoInconvenienteParaSuEdad

/-- Un uso público de la imagen de una persona menor de dieciocho años. -/
structure UsoDeImagen where
  edad : Nat
  /-- Está entre los numerales 1 a 5 del Art. 52: pornografía, proselitismo, noticias sobre
  víctimas, identificación de víctimas o de menores acusados. -/
  prohibidoPorNumeral : Bool
  autorizaElAdolescente : Bool
  autorizaElRepresentante : Bool
  lesionaSusDerechos : Bool
  deriving Repr

/-- Art. 52: "Aún en los casos permitidos por la ley, no se podrá utilizar públicamente la imagen de
un adolescente mayor de quince años, sin su autorización expresa; ni la de un niño, niña o
adolescente menor de dicha edad, sin la autorización de su representante legal, quien sólo la dará
si no lesiona los derechos de su representado." Los quince años se leen cumplidos (I-1901). -/
def usoDeImagenPermitido (u : UsoDeImagen) : Bool :=
  !u.prohibidoPorNumeral &&
    if 15 ≤ u.edad then u.autorizaElAdolescente
    else u.autorizaElRepresentante && !u.lesionaSusDerechos

/-- Ninguna autorización levanta las prohibiciones de los numerales 1 a 5. -/
theorem prohibicion_sin_autorizacion_posible (u : UsoDeImagen)
    (h : u.prohibidoPorNumeral = true) : usoDeImagenPermitido u = false := by
  simp [usoDeImagenPermitido, h]

/-- Desde los quince años, la autorización de los padres no reemplaza la del adolescente. -/
theorem representante_no_basta_desde_los_quince (u : UsoDeImagen) (h : 15 ≤ u.edad)
    (hn : u.autorizaElAdolescente = false) : usoDeImagenPermitido u = false := by
  simp [usoDeImagenPermitido, h, hn]

example : usoDeImagenPermitido ⟨15, false, false, true, false⟩ = false ∧
    usoDeImagenPermitido ⟨14, false, false, true, false⟩ = true ∧
    usoDeImagenPermitido ⟨14, false, true, true, true⟩ = false := by decide

/-- Art. 54: los adolescentes procesados "tienen derecho a que no se hagan públicos sus antecedentes
policiales o judiciales", "a menos que el Juez competente lo autorice en resolución motivada, en la
que se expongan con claridad y precisión las circunstancias que justifican hacer pública la
información." -/
def antecedentesPublicables (autorizaElJuez motivada expresaLasCircunstancias : Bool) : Bool :=
  autorizaElJuez && motivada && expresaLasCircunstancias

/-! ## Arts. 57 y 67.1: reclutamiento, uso y utilización -/

/-- Relación de una persona menor de edad con un grupo de delincuencia organizada. -/
structure Vinculacion where
  /-- Captada, incorporada, enrolada o vinculada al grupo. -/
  incorporada : Bool
  /-- "con el propósito de que sean instrumentalizados". -/
  propositoDeInstrumentalizar : Bool
  participa : Bool
  directa : Bool
  permanente : Bool
  actividadIlicita : Bool
  deriving Repr, DecidableEq

/-- Art. 67.1, numeral 1: reclutamiento es "La captación, incorporación, enrolamiento o vinculación
de niñas, niños y adolescentes a grupos de delincuencia organizada" "con el propósito de que sean
instrumentalizados en la participación de actividades u operaciones ilícitas." -/
def esReclutamiento (v : Vinculacion) : Bool := v.incorporada && v.propositoDeInstrumentalizar

/-- Art. 67.1, numeral 2: uso es la "Instrumentalización o participación indirecta u ocasional, de
niñas, niños y adolescentes en cualquier actividad realizada por o en beneficio de grupos de
delincuencia organizada", "sin que se requiera su incorporación o vinculación en dicha estructura."
Los dos adjetivos califican también a la instrumentalización (I-1904). -/
def esUso (v : Vinculacion) : Bool := v.participa && (!v.directa || !v.permanente)

/-- Art. 67.1, numeral 3: utilización es la "Participación directa y permanente de niñas, niños y
adolescentes en cualquier actividad ilícita, realizada por o en beneficio de grupos de delincuencia
organizada". -/
def esUtilizacion (v : Vinculacion) : Bool :=
  v.participa && v.directa && v.permanente && v.actividadIlicita

/-- Toda participación en una actividad ilícita es uso o utilización, y nunca las dos cosas. -/
theorem uso_o_utilizacion (v : Vinculacion) (hp : v.participa = true)
    (hi : v.actividadIlicita = true) : esUso v = !esUtilizacion v := by
  cases v with
  | mk a b c d e f => cases d <;> cases e <;> simp_all [esUso, esUtilizacion]

/-- Con esa lectura, las definiciones dejan un hueco: quien participa directa y permanentemente en
una actividad lícita del grupo, sin haberse incorporado, no cae en ninguna de las tres. -/
theorem hueco_en_las_definiciones :
    let v : Vinculacion := ⟨false, false, true, true, true, false⟩
    esReclutamiento v = false ∧ esUso v = false ∧ esUtilizacion v = false := by decide

/-- Art. 57: "Se prohíbe el reclutamiento, uso o utilización, directa o indirecta, de niñas, niños y
adolescentes en hostilidades armadas o en actividades vinculadas con la delincuencia organizada."
Art. 67.1: "Bajo ninguna circunstancia se reconocerá la existencia de consentimiento por parte de
niñas, niños y adolescentes respecto de su reclutamiento, uso o utilización." El consentimiento no
cuenta. -/
def reclutamientoProhibido (v : Vinculacion) (enHostilidades : Bool) (_consiente : Bool) : Bool :=
  enHostilidades || esReclutamiento v || esUso v || esUtilizacion v

theorem consentimiento_no_vale (v : Vinculacion) (h c d : Bool) :
    reclutamientoProhibido v h c = reclutamientoProhibido v h d := rfl

/-! ## Arts. 65 y 66: capacidad y responsabilidad -/

/-- Actos que el Art. 65 distingue. -/
inductive ActoJuridico where
  | contratoDeTrabajo
  /-- Acto comprendido en el objeto de una organización, con su cuantía. -/
  | deOrganizacion (esPersoneroORepresentante : Bool) (cuantia : Centavos)
  | otro
  deriving Repr, DecidableEq

/-- Qué pasa con el acto. -/
inductive EfectoDelActo where
  | valido
  | nulidadRelativa
  /-- Se rige por el Código Civil. -/
  | codigoCivil
  deriving Repr, DecidableEq

/-- Art. 65: la capacidad "se estará a lo previsto en el Código Civil, a excepción de los siguientes
casos". Numeral 1: "Los actos y contratos de los adolescentes que no han cumplido quince años, son
relativamente nulos sin perjuicio de la validez que la ley confiera para la celebración de
determinados actos". Numeral 2: "Las personas que han cumplido quince años, además, tienen capacidad
legal para celebrar contratos de trabajo según las normas del presente Código". Numeral 3: "Para
celebrar los actos y contratos que estén comprendidos en el objeto de una organización estudiantil,
laboral, cultural, artística, ambiental, deportiva o vecinal, de las que sean personeros o legítimos
representantes en el ejercicio de su derecho de asociación y cuya cuantía no exceda a dos mil
dólares."

El numeral 3 continúa la frase del 2 y por eso se lee para quienes cumplieron quince años (I-1905).
-/
def efectoDelActo (edad : Nat) (a : ActoJuridico) : EfectoDelActo :=
  if edad < 12 then .codigoCivil
  else if edad < 15 then .nulidadRelativa
  else match a with
    | .contratoDeTrabajo => .valido
    | .deOrganizacion esPersonero cuantia =>
      if esPersonero && decide (cuantia ≤ usd 2000) then .valido else .codigoCivil
    | .otro => .codigoCivil

/-- El contrato de trabajo de un adolescente vale desde los quince años, igual que en el Art. 35 del
Código del Trabajo. -/
theorem contrato_de_trabajo_como_codigo_del_trabajo (e : Nat) (h : e < 18) :
    (efectoDelActo e .contratoDeTrabajo = .valido) ↔
      CodigoTrabajo.habilParaContratar e false = true := by
  simp only [efectoDelActo, CodigoTrabajo.habilParaContratar, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases h1 : e < 12
  · simp [h1]; omega
  · by_cases h2 : e < 15
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

/-- Entre los doce y los catorce años la nulidad relativa del Código coincide con la incapacidad
relativa del Art. 1463 del Código Civil. -/
theorem nulidad_relativa_de_incapaz_relativo (e : Nat) (a : ActoJuridico)
    (h : efectoDelActo e a = .nulidadRelativa) :
    CodigoCivil.capacidad e false false = .relativamenteIncapaz := by
  apply CodigoCivil.adolescente_relativamente_incapaz
  rw [CodigoCivil.adolescente_iff]
  simp only [efectoDelActo] at h
  by_cases h1 : e < 12
  · simp [h1] at h
  · by_cases h2 : e < 15
    · omega
    · simp only [h1, h2, ite_false] at h
      cases a with
      | contratoDeTrabajo => simp at h
      | otro => simp at h
      | deOrganizacion p c =>
        simp only at h
        split at h <;> simp at h

example : efectoDelActo 16 (.deOrganizacion true (usd 2000)) = .valido ∧
    efectoDelActo 16 (.deOrganizacion true (usd 2000 + 1)) = .codigoCivil ∧
    efectoDelActo 14 .contratoDeTrabajo = .nulidadRelativa := by decide

/-- Art. 65: "Los adolescentes podrán ejercer directamente aquellas acciones judiciales encaminadas
al ejercicio y protección de sus derechos y garantías. Los niños y niñas podrán pedir directamente
auxilio para la protección de sus derechos cuando deban dirigir la acción contra su representante
legal." -/
def puedeAcudirDirectamente (edad : Nat) (contraSuRepresentante : Bool) : Bool :=
  esAdolescente edad || (esNino edad && contraSuRepresentante)

/-- Con qué responde cada quien por un daño o una deuda (Art. 66). -/
inductive Responde where
  | progenitoresOGuardadores
  | peculioDelAdolescente
  | bienesDeLaAsociacion
  | patrimonioPropio
  deriving Repr, DecidableEq

/-- Art. 66: "Los niños y niñas están exentos de responsabilidad jurídica. Por sus hechos y actos
dañosos, responderán civilmente sus progenitores o guardadores en los casos y formas previstos en el
Código Civil." La responsabilidad civil de los adolescentes "se hará efectiva sobre su peculio
profesional o industrial o sobre los bienes de la asociación que representen". -/
def quienResponde (edad : Nat) (actuaPorUnaAsociacion : Bool) : Responde :=
  if esNino edad then .progenitoresOGuardadores
  else if esAdolescente edad then
    if actuaPorUnaAsociacion then .bienesDeLaAsociacion else .peculioDelAdolescente
  else .patrimonioPropio

/-- Un niño o niña nunca responde con bienes propios. -/
theorem nino_exento {e : Nat} (a : Bool) (h : esNino e = true) :
    quienResponde e a = .progenitoresOGuardadores := by
  simp [quienResponde, h]

end LeyesEcuador.Ninez
