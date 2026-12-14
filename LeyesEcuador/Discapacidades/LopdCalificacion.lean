import LeyesEcuador.Basico

/-!
# Niveles de discapacidad y sujetos de la ley (Ley Orgánica de las Personas con Discapacidad, Arts. 7, 8, 9, 13 y 108)

Autor: Daniel Sánchez

La Ley Orgánica de las Personas con Discapacidad (R.O.-4S. 73, 3-VII-2025)
derogó la Ley Orgánica de Discapacidades de 2012. La ley de 2012 daba la
calidad de persona con discapacidad desde un porcentaje de la calificación.
La de 2025 no fija ningún porcentaje: la calificación se expresa en cinco
niveles, y las medidas de acción afirmativa empiezan en el nivel moderado.

Aquí están los niveles, quién puede ser persona sustituta directa, sustituta
por solidaridad humana o cuidadora, quién puede pedir la calificación y el
término para calificar.

Quedan sin regla que se pueda calcular el Art. 6 (definición de persona con
discapacidad) y los procedimientos de calificación que remiten a la normativa
del ente rector de salud (Arts. 107, 109 a 112).

Las lecturas que el texto no fija son I-1601 a I-1604 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.Discapacidades

/-! ## Art. 108: niveles de discapacidad -/

/-- Art. 108: "La calificación determinará la condición de discapacidad, su
tipo y únicamente con fines de medidas afirmativas se expresará en niveles:
leve, moderada, grave, muy grave y completa." -/
inductive Nivel where
  | leve
  | moderada
  | grave
  | muyGrave
  | completa
  deriving Repr, DecidableEq

/-- Posición de cada nivel, de menor a mayor. -/
def Nivel.rango : Nivel → Nat
  | .leve => 1
  | .moderada => 2
  | .grave => 3
  | .muyGrave => 4
  | .completa => 5

/-- Los cinco niveles, en orden. -/
def niveles : List Nivel := [.leve, .moderada, .grave, .muyGrave, .completa]

/-- Arts. 7, 8 y 9: los tres hablan de una persona con discapacidad "grave,
muy grave o completa". -/
def graveOMas (n : Nivel) : Bool := Nivel.grave.rango ≤ n.rango

example : niveles.filter graveOMas = [.grave, .muyGrave, .completa] := by decide

/-! ## Art. 13: desde qué nivel rigen las medidas de acción afirmativa -/

/-- Art. 13: "Las medidas de acción afirmativa previstas en esta Ley se
aplicarán en cuanto la persona presente una discapacidad moderada." Se lee
como un umbral: rigen desde el nivel moderado (I-1601). -/
def tieneAccionAfirmativa (n : Nivel) : Bool := Nivel.moderada.rango ≤ n.rango

/-- Con discapacidad leve no hay medidas de acción afirmativa. -/
theorem leve_sin_accion_afirmativa : tieneAccionAfirmativa .leve = false := rfl

/-- Cuatro de los cinco niveles reciben las medidas. -/
example : (niveles.filter tieneAccionAfirmativa).length = 4 := by decide

/-- Quien tiene un nivel grave o mayor también tiene las medidas de acción
afirmativa. -/
theorem grave_tiene_accion_afirmativa (n : Nivel) (h : graveOMas n = true) :
    tieneAccionAfirmativa n = true := by
  cases n <;> simp_all [graveOMas, tieneAccionAfirmativa, Nivel.rango]

/-- Art. 13: "El Consejo Nacional para la Igualdad de Discapacidades evaluará
cada dieciocho meses la eficacia de las acciones afirmativas". -/
def evaluacionAlDia (mesesDesdeLaUltima : Nat) : Bool := mesesDesdeLaUltima ≤ 18

example : evaluacionAlDia 18 = true := by decide
example : evaluacionAlDia 19 = false := by decide

/-! ## Art. 7: persona en calidad de sustituta directa -/

/-- Vínculo de una persona con la persona con discapacidad. -/
inductive Vinculo where
  /-- Pariente por consanguinidad, con su grado. -/
  | consanguinidad (grado : Nat)
  /-- Pariente por afinidad, con su grado. -/
  | afinidad (grado : Nat)
  /-- Cónyuge o pareja en unión de hecho. -/
  | conyugeOPareja
  | representanteLegal
  | apoderadoLegal
  /-- Quien tiene bajo su responsabilidad la manutención o el cuidado. -/
  | aCargo
  /-- Ningún vínculo de los anteriores. -/
  | ninguno
  deriving Repr, DecidableEq

/-- Pariente dentro de los grados que nombran los Arts. 7 y 108: hasta el
cuarto de consanguinidad y el segundo de afinidad. -/
def parienteDentroDeLosGrados : Vinculo → Bool
  | .consanguinidad g => 1 ≤ g && g ≤ 4
  | .afinidad g => 1 ≤ g && g ≤ 2
  | _ => false

/-- Art. 7: "se considera persona en calidad de sustituta directa a los
parientes hasta el cuarto grado de consanguinidad y segundo de afinidad,
cónyuge, pareja en unión de hecho, representante o apoderado legal, o aquella
que tenga bajo su responsabilidad la manutención o cuidado de una persona con
discapacidad grave, muy grave o completa". -/
def vinculoDeSustitutaDirecta : Vinculo → Bool
  | .consanguinidad g => 1 ≤ g && g ≤ 4
  | .afinidad g => 1 ≤ g && g ≤ 2
  | .ninguno => false
  | _ => true

/-- Lo que se comprueba para certificar a una persona sustituta directa. -/
structure CandidataASustituta where
  vinculo : Vinculo
  /-- Nivel de la persona con discapacidad. -/
  nivel : Nivel
  /-- La persona con discapacidad es niña, niño o adolescente. -/
  menorDeEdad : Bool
  /-- La candidata es su madre, padre o representante legal. -/
  madrePadreORepresentante : Bool
  /-- Adeuda pensiones alimenticias en favor de la persona con discapacidad. -/
  adeudaPensiones : Bool
  /-- Recibe una prestación económica del Estado. -/
  recibePrestacionDelEstado : Bool
  /-- La persona con discapacidad ya tiene otra sustituta. -/
  yaTieneSustituta : Bool
  deriving Repr

/-- Art. 7: "Los padres y madres o representantes legales de niñas, niños o
adolescentes con discapacidad, independientemente del tipo o porcentaje de
discapacidad, serán consideradas también como personas en calidad de
sustitutas directas." Y: "No podrá beneficiarse con la condición de sustituta
directa quien adeude pensiones alimenticias en favor de la persona con
discapacidad." Y: "No podrá certificarse como sustituta de una persona con
discapacidad quien reciba una prestación económica por parte del Estado." Y:
"Este beneficio no podrá trasladarse a más de una persona por persona con
discapacidad." Las tres prohibiciones valen también para madres, padres y
representantes de menores (I-1602). -/
def esSustitutaDirecta (c : CandidataASustituta) : Bool :=
  ((vinculoDeSustitutaDirecta c.vinculo && graveOMas c.nivel)
      || (c.menorDeEdad && c.madrePadreORepresentante))
    && !c.adeudaPensiones && !c.recibePrestacionDelEstado && !c.yaTieneSustituta

/-- Una madre de un niño con discapacidad leve. -/
def madreDeNinoLeve : CandidataASustituta :=
  { vinculo := .consanguinidad 1, nivel := .leve, menorDeEdad := true,
    madrePadreORepresentante := true, adeudaPensiones := false,
    recibePrestacionDelEstado := false, yaTieneSustituta := false }

/-- Para la madre de un menor, el nivel no importa. -/
example : esSustitutaDirecta madreDeNinoLeve = true := by decide

/-- La misma madre, si el hijo es adulto con discapacidad leve, no es
sustituta. -/
example : esSustitutaDirecta { madreDeNinoLeve with menorDeEdad := false } = false := by
  decide

/-- Un primo hermano (cuarto grado) de un adulto con discapacidad grave sí;
un pariente de quinto grado no. -/
example : esSustitutaDirecta
    { madreDeNinoLeve with vinculo := .consanguinidad 4, nivel := .grave,
                           menorDeEdad := false, madrePadreORepresentante := false } = true := by
  decide
example : esSustitutaDirecta
    { madreDeNinoLeve with vinculo := .consanguinidad 5, nivel := .grave,
                           menorDeEdad := false, madrePadreORepresentante := false } = false := by
  decide

/-- Quien adeuda pensiones alimenticias nunca es sustituta directa. -/
theorem deudor_de_pensiones_no_es_sustituta (c : CandidataASustituta)
    (h : c.adeudaPensiones = true) : esSustitutaDirecta c = false := by
  simp [esSustitutaDirecta, h]

/-- Solo una sustituta por persona con discapacidad. -/
theorem una_sola_sustituta (c : CandidataASustituta) (h : c.yaTieneSustituta = true) :
    esSustitutaDirecta c = false := by
  simp [esSustitutaDirecta, h]

/-! ## Art. 8: persona en calidad de sustituta por solidaridad humana -/

/-- Art. 8: "se considera persona en calidad de sustituta por solidaridad
humana, a toda aquella que tenga bajo su encargo el cuidado de una persona con
discapacidad grave, muy grave o completa, que no se encuentren dentro de los
grados de consanguinidad o afinidad, ni cuente con referente familiar". Los
grados son los del Art. 7 (I-1603). -/
def esSustitutaPorSolidaridad (v : Vinculo) (nivel : Nivel) (tieneASuEncargoElCuidado
    cuentaConReferenteFamiliar : Bool) : Bool :=
  tieneASuEncargoElCuidado && graveOMas nivel && !parienteDentroDeLosGrados v
    && !cuentaConReferenteFamiliar

/-- Un pariente dentro de los grados no es sustituta por solidaridad humana. -/
theorem pariente_no_es_por_solidaridad (v : Vinculo) (n : Nivel) (e r : Bool)
    (h : parienteDentroDeLosGrados v = true) : esSustitutaPorSolidaridad v n e r = false := by
  simp [esSustitutaPorSolidaridad, h]

/-! ## Art. 9: persona en calidad de cuidadora -/

/-- Quién puede ser cuidadora según el Art. 9. -/
inductive RolDeCuidado where
  | madre
  | padre
  | representanteLegal
  | curadora
  | otra
  deriving Repr, DecidableEq

/-- Art. 9: "se considera persona en calidad de cuidadora a la madre, al
padre, representante legal o curadora que se encuentra autorizada para cuidar
de una persona con discapacidad grave, muy grave o completa." -/
def esCuidadora (rol : RolDeCuidado) (autorizada : Bool) (nivel : Nivel) : Bool :=
  rol != .otra && autorizada && graveOMas nivel

example : esCuidadora .madre true .muyGrave = true := by decide
example : esCuidadora .madre true .moderada = false := by decide

/-! ## Art. 108: quién pide la calificación y en qué término se califica -/

/-- Quien presenta la petición de calificación. -/
inductive Solicitante where
  | laPersonaInteresada
  | otra (v : Vinculo)
  deriving Repr, DecidableEq

/-- Art. 108: "La petición de calificación o recalificación, tipo o nivel se
efectuará a petición de la persona interesada, por parientes hasta el cuarto
grado de consanguinidad y segundo de afinidad, cónyuge, pareja en unión de
hecho, representante legal o las personas que tengan bajo la responsabilidad
o cuidado a una persona con discapacidad." -/
def puedePedirCalificacion : Solicitante → Bool
  | .laPersonaInteresada => true
  | .otra (.consanguinidad g) => 1 ≤ g && g ≤ 4
  | .otra (.afinidad g) => 1 ≤ g && g ≤ 2
  | .otra .conyugeOPareja => true
  | .otra .representanteLegal => true
  | .otra .aCargo => true
  | .otra _ => false

/-- Pueden pedir la calificación las mismas personas que pueden ser
sustitutas directas (Art. 7), salvo el apoderado legal, que el Art. 108 no
nombra. -/
theorem piden_los_mismos_que_sustituyen (v : Vinculo) (h : v ≠ .apoderadoLegal) :
    puedePedirCalificacion (.otra v) = vinculoDeSustitutaDirecta v := by
  cases v <;> simp_all [puedePedirCalificacion, vinculoDeSustitutaDirecta]

example : puedePedirCalificacion (.otra .apoderadoLegal) = false := by decide
example : vinculoDeSustitutaDirecta .apoderadoLegal = true := by decide

/-- Art. 108: "El ente rector del Sistema Nacional de Salud tendrá un término
máximo de treinta días para la calificación, desde el momento que la persona la
solicite y cumpla con los requisitos. Será prorrogable por una sola vez, hasta
por el término de quince días adicionales, a criterio motivado de la
autoridad." Son días de término, hábiles (I-1604). -/
def terminoDeCalificacion (prorrogado : Bool) : Nat := if prorrogado then 30 + 15 else 30

/-- Art. 108: "El incumplimiento de estos términos será sancionado como falta
grave, de conformidad con la Ley Orgánica de Servicio Público". -/
def calificacionTardia (diasHabiles : Nat) (prorrogado : Bool) : Bool :=
  terminoDeCalificacion prorrogado < diasHabiles

/-- Nunca hay más de cuarenta y cinco días hábiles para calificar. -/
theorem termino_maximo (p : Bool) : terminoDeCalificacion p ≤ 45 := by
  cases p <;> decide

example : calificacionTardia 31 false = true := by decide
example : calificacionTardia 45 true = false := by decide
example : calificacionTardia 46 true = true := by decide

end LeyesEcuador.Discapacidades
