import LeyesEcuador.FuncionLegislativa.LoflMayorias
import LeyesEcuador.Constitucion.Legislacion

/-!
# Atribuciones del Pleno y de su Presidencia (Ley Orgánica de la Función Legislativa, Arts. 9 y 12)

Autor: Daniel Sánchez

Con qué mayoría se ejerce cada atribución del Art. 9, quién puede pedir la
comparecencia de un ministro o de otro funcionario, y los plazos que el Art. 12
pone a la Presidencia de la Asamblea.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Art. 9: mayoría de cada atribución -/

/-- Las tres mayorías del Art. 8. -/
inductive Mayoria where
  | simple
  | absoluta
  | calificada
  deriving Repr, DecidableEq

def alcanzaMayoria (m : Mayoria) (votos presentes miembros : Nat) : Bool :=
  match m with
  | .simple => mayoriaSimple votos presentes
  | .absoluta => absolutaLofl votos miembros
  | .calificada => calificada votos miembros

/-- Atribuciones del Pleno para las que el Art. 9 fija una mayoría. -/
inductive AtribucionPleno where
  /-- Numeral 2: "Declarar la incapacidad física o mental inhabilitante para ejercer el cargo". -/
  | declararIncapacidad
  /-- Numeral 3: elegir a la Vicepresidencia "de una terna propuesta por la Presidenta o el
  Presidente de la República". -/
  | elegirVicepresidencia
  /-- Numeral 6: "Expedir, codificar, reformar y derogar las leyes, e interpretarlas". -/
  | expedirLeyes
  /-- Numeral 8: "Aprobar o improbar, con el voto favorable de la mayoría absoluta de sus
  integrantes, los tratados internacionales". -/
  | tratados
  /-- Numeral 11: autorizar "el enjuiciamiento penal de la Presidenta o el Presidente, o de la
  Vicepresidenta o el Vicepresidente de la República". -/
  | autorizarEnjuiciamientoPenal
  /-- Numeral 14: "Conceder amnistías por delitos políticos e indultos por motivos
  humanitarios". -/
  | amnistiaOIndulto
  /-- Numeral 15: elegir "a las autoridades de la Asamblea Nacional, con el voto favorable de la
  mayoría absoluta de sus integrantes". -/
  | elegirAutoridades
  /-- Numeral 16: elegir "en binomio y con el voto favorable de la mayoría absoluta" a la
  Secretaría y la Prosecretaría. -/
  | elegirSecretaria
  /-- Numeral 17: elegir "a cinco asambleístas pertenecientes a distintas bancadas, que
  integrarán el Comité de Ética". -/
  | elegirComiteDeEtica
  /-- Numeral 18: "Crear comisiones especializadas ocasionales, con el voto favorable de la mayoría
  absoluta de sus integrantes". -/
  | crearComisionOcasional
  /-- Numeral 19: "Aprobar, con el voto favorable de la mayoría absoluta, la integración de las
  comisiones especializadas permanentes y ocasionales". -/
  | integrarComisiones
  /-- Numeral 23: "Destituir con el voto favorable de la mayoría calificada a las y los
  asambleístas". -/
  | destituirAsambleista
  /-- Art. 9, numeral 24: "Designar con mayoría absoluta, posesionar y remover por las causas
  legales establecidas en el Código Orgánico Monetario y Financiero, a los miembros de la Junta de
  Política y Regulación Financiera y Monetaria." Aquí, la designación; la remoción está en los Arts.
  95.1 a 95.6. -/
  | designarJuntaMonetaria
  deriving Repr, DecidableEq

/-- Art. 9: piden dos tercios la incapacidad presidencial (numeral 2), la autorización de juicio
penal (numeral 11), la amnistía y el indulto (numeral 14) y la destitución de un asambleísta
(numeral 23). Las demás, mayoría absoluta. -/
def mayoriaArt9 : AtribucionPleno → Mayoria
  | .declararIncapacidad => .calificada
  | .autorizarEnjuiciamientoPenal => .calificada
  | .amnistiaOIndulto => .calificada
  | .destituirAsambleista => .calificada
  | _ => .absoluta

/-- Ninguna atribución de la lista se ejerce por mayoría simple. -/
theorem ninguna_por_mayoria_simple (a : AtribucionPleno) : mayoriaArt9 a ≠ .simple := by
  cases a <;> decide

/-- Con dos tercios se ejerce cualquiera de ellas, en una Asamblea de cuatro o más. -/
theorem dos_tercios_ejercen_todo (a : AtribucionPleno) (v p n : Nat) (hn : 4 ≤ n)
    (h : calificada v n = true) : alcanzaMayoria (mayoriaArt9 a) v p n = true := by
  have ha := calificada_es_absoluta v n hn h
  cases a <;> simp [mayoriaArt9, alcanzaMayoria, h, ha]

/-- La incapacidad se declara con la mayoría que pide el Art. 145 de la Constitución. -/
theorem incapacidad_como_la_constitucion (v p n : Nat) :
    alcanzaMayoria (mayoriaArt9 .declararIncapacidad) v p n = declaracionValida .incapacidad v n := by
  simp [mayoriaArt9, alcanzaMayoria, calificada, declaracionValida, requiereDosTercios]

/-- Quien reúne los votos de esta ley para elegir a la Vicepresidencia reúne los del Art. 150 de la
Constitución. Al revés puede faltar un voto (`difieren_solo_por_un_voto`). -/
theorem vicepresidencia_alcanza_constitucion (v p n : Nat)
    (h : alcanzaMayoria (mayoriaArt9 .elegirVicepresidencia) v p n = true) :
    eligeVicepresidenciaPorVoto v n = true :=
  absolutaLofl_es_absoluta v n h

/-! ## Art. 9, numeral 21: comparecencias con fines informativos -/

/-- Art. 9, numeral 21: la comparecencia de "ministros, secretarios o funcionarios con rango de
ministro que ejerzan funciones de rectoría de la política pública" la dispone la mayoría absoluta
"a petición de una bancada legislativa o de un legislador con el apoyo de al menos el 10 % de los
miembros de la Asamblea Nacional". La de los demás funcionarios "será dispuesta por mayoría simple a
petición de una bancada legislativa o un legislador, con el apoyo de al menos el 5 % de los
integrantes de la Asamblea Nacional". El porcentaje se exige al legislador y no a la bancada
(I-2607). -/
def disponeComparecencia (ministro pideBancada : Bool) (apoyos votos presentes miembros : Nat) :
    Bool :=
  if ministro then
    (pideBancada || alMenos 1 10 apoyos miembros) && absolutaLofl votos miembros
  else
    (pideBancada || alMenos 1 20 apoyos miembros) && mayoriaSimple votos presentes

/-- Lo que alcanza para llamar a un ministro alcanza para llamar a cualquier otro funcionario. -/
theorem ministro_exige_mas (b : Bool) (a v p n : Nat) (hp : p ≤ n)
    (h : disponeComparecencia true b a v p n = true) :
    disponeComparecencia false b a v p n = true := by
  simp only [disponeComparecencia, ite_true, Bool.and_eq_true, Bool.or_eq_true] at h
  have h5 : alMenos 1 10 a n = true → alMenos 1 20 a n = true := diez_por_ciento_incluye_cinco a n
  simp only [disponeComparecencia, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨h.1.imp id h5, absoluta_alcanza_simple v p n hp h.2⟩

/-- El 10 % que pide el numeral es el que hace falta para formar una bancada (Art. 124 de la
Constitución): quien junta esas firmas junta tantos asambleístas como una bancada mínima. -/
theorem diez_por_ciento_es_una_bancada (a n : Nat) :
    alMenos 1 10 a n = puedeFormarBancada a n := rfl

/-- Con 151 integrantes son 16 firmas para un ministro y 8 para otro funcionario. -/
example : disponeComparecencia true false 15 77 77 151 = false ∧
    disponeComparecencia true false 16 77 77 151 = true ∧
    disponeComparecencia false false 7 40 77 151 = false ∧
    disponeComparecencia false false 8 40 77 151 = true := by decide

/-! ## Art. 12: la Presidencia de la Asamblea -/

/-- Art. 12, numeral 2: asume la Presidencia de la República "en caso de falta simultánea y
definitiva de la Presidenta o Presidente y Vicepresidenta o Vicepresidente de la República, tal como
lo dispone el inciso final del artículo 146 de la Constitución". Ese inciso le da el cargo por el
resto del período solo cuando falta un año o menos (`sucesorVacanteDoble`); si falta más, asume de
forma temporal mientras se elige. -/
def asumePorElRestoDelPeriodo (faltaSimultaneaYDefinitiva : Bool) (diasQueFaltan : Nat) : Bool :=
  faltaSimultaneaYDefinitiva && sucesorVacanteDoble diasQueFaltan == .presidenteAsamblea

/-- El numeral no repite el límite, pero la remisión lo trae: con más de un año por delante hay
elección. -/
theorem no_completa_con_mas_de_un_anio (d : Nat) (h : 365 < d) (f : Bool) :
    asumePorElRestoDelPeriodo f d = false := by
  have : ¬ d ≤ 365 := by omega
  simp [asumePorElRestoDelPeriodo, sucesorVacanteDoble, this]

example : asumePorElRestoDelPeriodo true 365 = true := by decide

/-- Quién concede una licencia a un asambleísta. -/
inductive ConcedeLicencia where
  | presidencia
  | consejo
  deriving Repr, DecidableEq

/-- Art. 12, numeral 25: la Presidencia concede licencias "hasta por treinta días consecutivos. Las
licencias por un tiempo mayor las concederá el Consejo de Administración Legislativa". -/
def quienConcedeLicencia (diasConsecutivos : Nat) : ConcedeLicencia :=
  if diasConsecutivos ≤ 30 then .presidencia else .consejo

example : quienConcedeLicencia 30 = .presidencia ∧ quienConcedeLicencia 31 = .consejo := by decide

/-- Art. 12, numeral 28: la agenda parlamentaria anual se presenta "en el plazo máximo de sesenta
días desde la posesión de la Presidenta o el Presidente de la Asamblea". -/
def agendaATiempo (diasDesdeLaPosesion : Nat) : Bool := decide (diasDesdeLaPosesion ≤ 60)

/-- Art. 12, numeral 30: contesta los requerimientos de los asambleístas "en un plazo máximo de
setenta y dos horas". -/
def respuestaATiempo (horas : Nat) : Bool := decide (horas ≤ 72)

/-- Un funcionario público tiene diez días para responderle a un asambleísta (Art. 75: "en un plazo
de diez días"); la Presidencia de la Asamblea, tres. -/
def diasParaResponderFuncionario : Nat := 10

theorem presidencia_responde_antes (h : Nat) (hh : respuestaATiempo h = true) :
    h ≤ diasParaResponderFuncionario * 24 := by
  simp only [respuestaATiempo, decide_eq_true_eq] at hh
  simp only [diasParaResponderFuncionario]
  omega

end LeyesEcuador.FuncionLegislativa
