import LeyesEcuador.FuncionLegislativa.LoflMayorias
import LeyesEcuador.CodigoDemocracia.Integracion

/-!
# Comisiones especializadas (Ley Orgánica de la Función Legislativa, Arts. 21 a 24, 26, 27 y 28)

Autor: Daniel Sánchez

Cuántos asambleístas tocan a cada una de las quince comisiones permanentes, en
qué plazo se instalan, quién no puede estar en la de Fiscalización, los límites de
las comisiones ocasionales y las mayorías para decidir y para remover a sus
autoridades.

El Art. 8 define las mayorías para el Pleno. En las comisiones se aplica la misma
definición, porque el Art. 25 dice que lo no previsto "seguirá las mismas reglas
que se aplican en las sesiones del Pleno" (I-2602).
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion LeyesEcuador.CodigoDemocracia

/-! ## Arts. 21 y 23: número e integración -/

/-- Art. 21: "Son comisiones especializadas permanentes las siguientes", y la lista tiene quince. -/
def comisionesPermanentes : Nat := 15

/-- Art. 23: los integrantes salen "de la división del número total de asambleístas para el número
total de comisiones especializadas permanentes", y si no es exacta, "el número de asambleístas
restantes integrarán las comisiones especializadas permanentes de conformidad con el orden
establecido en el artículo 21". Una lista con el tamaño de cada comisión, en ese orden. El total
incluye a la Presidencia de la Asamblea (I-2605). -/
def tamanosDeComisiones (asambleistas : Nat) : List Nat :=
  repartoParejo asambleistas comisionesPermanentes

/-- Suma de un reparto parejo: las partes completas y las que llevan uno más. -/
theorem suma_reparto (q r k : Nat) :
    ((List.range k).map fun i => q + if i < r then 1 else 0).sum = k * q + min k r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.succ_mul]
    split <;> omega

/-- La regla reparte todos los asientos: ningún asambleísta queda sin lugar por la división. -/
theorem comisiones_suman_el_total (n : Nat) : (tamanosDeComisiones n).sum = n := by
  have h : (tamanosDeComisiones n).sum = 15 * (n / 15) + min 15 (n % 15) :=
    suma_reparto (n / 15) (n % 15) 15
  omega

/-- Con 151 asambleístas, la Comisión de Justicia (la primera del Art. 21) tiene once integrantes y
las otras catorce, diez. -/
theorem comisiones_151 : tamanosDeComisiones 151 = 11 :: List.replicate 14 10 := by decide

/-- Art. 23: "Todas las y los asambleístas pertenecerán a una comisión especializada permanente, a
excepción de la Presidenta o del Presidente de la Asamblea Nacional." -/
def debeIntegrarComision (presideLaAsamblea : Bool) : Bool := !presideLaAsamblea

/-- La división cuenta a quien preside la Asamblea, que no integra ninguna comisión: con 151
asambleístas hay 151 asientos y 150 personas para ocuparlos. Sin contarla serían quince comisiones
de diez, sin sobrante. -/
theorem un_asiento_de_mas :
    (tamanosDeComisiones 151).sum = 150 + 1 ∧
      tamanosDeComisiones 150 = List.replicate 15 10 := by decide

/-- La excepción choca con el Art. 125 de la Constitución, que manda integrar comisiones en las que
participen todos los miembros: si quien preside (el número `p`) no está en ninguna, la regla
constitucional no se cumple, sean cuales sean las demás (I-2606). -/
theorem excepcion_choca_con_art125 (n p : Nat) (hp : p < n) (cs : List (List Nat))
    (h : ∀ c ∈ cs, p ∉ c) : todosLosMiembrosEnComisiones n cs = false := by
  rw [← Bool.not_eq_true]
  intro ht
  simp only [todosLosMiembrosEnComisiones, List.all_eq_true, List.any_eq_true, List.mem_range,
    List.contains_iff_mem] at ht
  obtain ⟨c, hc, hm⟩ := ht p hp
  exact h c hc hm

/-! ## Art. 23: instalación -/

/-- Quién puede convocar la primera sesión de una comisión según las horas que pasaron desde su
integración. -/
inductive ConvocaComision where
  | primerDesignado
  | segundoDesignado
  | mayoriaDeLaComision
  deriving Repr, DecidableEq

/-- Art. 23: las comisiones se instalan "En el plazo máximo de cuatro días siguientes a su
integración"; si el primer designado no convoca, el segundo "en el plazo máximo de veinticuatro
horas, realizará la convocatoria"; y después, la comisión "por iniciativa de la mayoría absoluta de
sus integrantes" se convoca sola. -/
def convocaPrimeraSesion (horasDesdeLaIntegracion : Nat) : ConvocaComision :=
  if horasDesdeLaIntegracion ≤ 4 * 24 then .primerDesignado
  else if horasDesdeLaIntegracion ≤ 4 * 24 + 24 then .segundoDesignado
  else .mayoriaDeLaComision

/-- Art. 23: "La no elección de las autoridades de las comisiones especializadas permanentes en el
plazo máximo de ocho días desde su integración, habilita al Pleno de la Asamblea Nacional a designar
a las referidas autoridades, con el voto favorable de la mayoría absoluta de sus integrantes." -/
def plenoDesignaAutoridades (diasDesdeLaIntegracion votos miembros : Nat) (yaElegidas : Bool) :
    Bool :=
  !yaElegidas && decide (8 < diasDesdeLaIntegracion) && absolutaLofl votos miembros

/-- Antes de que el Pleno pueda intervenir, la comisión ya pudo convocarse sola: le quedan tres días
completos entre el quinto y el octavo. -/
theorem autoconvocatoria_antes_del_pleno (h : Nat) (h5 : 5 * 24 < h) (h8 : h ≤ 8 * 24)
    (v n : Nat) (e : Bool) :
    convocaPrimeraSesion h = .mayoriaDeLaComision ∧ plenoDesignaAutoridades (h / 24) v n e = false := by
  constructor
  · unfold convocaPrimeraSesion
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · have : ¬ 8 < h / 24 := by omega
    simp [plenoDesignaAutoridades, this]

/-! ## Art. 22: Comisión de Fiscalización -/

/-- Lo que el Art. 22 necesita saber de un candidato a la Comisión de Fiscalización. -/
structure CandidatoFiscalizacion where
  enOtraComision : Bool
  enElCal : Bool
  enComiteDeEtica : Bool
  /-- La integró en el período de dos años inmediatamente anterior. -/
  laIntegroElPeriodoAnterior : Bool
  deriving Repr

/-- Art. 22: los de Fiscalización "no podrán integrar otras comisiones especializadas permanentes u
ocasionales, el Consejo de Administración Legislativa o el Comité de Ética", y "no podrán ser parte
de esta Comisión, en un nuevo período consecutivo". -/
def puedeIntegrarFiscalizacion (c : CandidatoFiscalizacion) : Bool :=
  !c.enOtraComision && !c.enElCal && !c.enComiteDeEtica && !c.laIntegroElPeriodoAnterior

/-- Art. 23: en las demás comisiones se puede repetir "hasta completar el total del período
legislativo, excepto en el caso de la Comisión de Fiscalización y Control Político". -/
def puedeRepetirComision (esFiscalizacion : Bool) : Bool := !esFiscalizacion

/-- Los dos artículos dicen lo mismo: quien ya estuvo no repite en Fiscalización. -/
theorem fiscalizacion_no_se_repite (c : CandidatoFiscalizacion)
    (h : c.laIntegroElPeriodoAnterior = true) :
    puedeIntegrarFiscalizacion c = false ∧ puedeRepetirComision true = false := by
  simp [puedeIntegrarFiscalizacion, puedeRepetirComision, h]

/-- Art. 22: los de Fiscalización "no podrán ser interpelantes dentro de los procesos de juicio
político". -/
def puedeSerInterpelante (integraFiscalizacion : Bool) : Bool := !integraFiscalizacion

/-! ## Art. 24: comisiones ocasionales -/

/-- Art. 24: "estarán conformadas por un número impar no mayor a siete integrantes", con un plazo
"que podrá ser prorrogado por el Consejo de Administración Legislativa por una sola vez", y "En
ningún caso las comisiones especializadas ocasionales funcionarán por más de doce meses, incluyendo
los tiempos de la prórroga." -/
def comisionOcasionalValida (integrantes mesesPlazo : Nat) (prorrogas : List Nat) : Bool :=
  integrantes % 2 == 1 && decide (integrantes ≤ 7) && decide (prorrogas.length ≤ 1)
    && decide (mesesPlazo + prorrogas.sum ≤ 12)

/-- Solo hay cuatro tamaños posibles. -/
theorem tamanos_de_ocasional (n m : Nat) (p : List Nat)
    (h : comisionOcasionalValida n m p = true) : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 := by
  simp only [comisionOcasionalValida, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

/-- Un año completo de plazo no deja sitio para prorrogar. -/
example : comisionOcasionalValida 7 12 [] = true ∧ comisionOcasionalValida 7 12 [1] = false ∧
    comisionOcasionalValida 7 6 [6] = true ∧ comisionOcasionalValida 7 6 [3, 3] = false := by decide

/-- Art. 24: los asambleístas "no podrán pertenecer, de manera simultánea, a más de una comisión
especializada ocasional". Con el Art. 22, los de Fiscalización no pueden estar en ninguna. -/
def puedeIntegrarOcasional (ocasionalesActuales : Nat) (integraFiscalizacion : Bool) : Bool :=
  ocasionalesActuales == 0 && !integraFiscalizacion

/-! ## Arts. 26, 27 y 28: decisiones, remoción y reemplazo -/

/-- Art. 26: "Las comisiones adoptarán sus decisiones con el voto favorable de la mayoría absoluta
de sus integrantes. En caso de empate, la Presidenta o el Presidente de la comisión especializada
tendrá voto dirimente." El voto dirimente suma uno a los votos a favor, como en el Consejo (I-2604).
-/
def decideComision (favor contra integrantes : Nat) (dirimeAFavor : Bool) : Bool :=
  absolutaLofl (favor + if favor == contra && dirimeAFavor then 1 else 0) integrantes

/-- En una comisión de diez, el empate de cinco a cinco lo resuelve la Presidencia. En la de once no
hay empate que alcance: hacen falta siete votos y un empate da, con el dirimente, seis. -/
theorem dirimente_segun_el_tamano :
    decideComision 5 5 10 true = true ∧ decideComision 5 5 10 false = false ∧
      decideComision 5 5 11 true = false := by decide

/-- El voto dirimente solo sirve cuando están todos y la comisión es par. -/
theorem dirimente_solo_con_todos (f c n : Nat) (hn : f + c ≤ n)
    (h : decideComision f c n true = true) (h0 : decideComision f c n false = false) :
    f = c ∧ f + c = n := by
  simp only [decideComision, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false,
    Nat.add_zero, beq_iff_eq] at h h0
  rw [← Bool.not_eq_true, absolutaLofl_iff] at h0
  rw [absolutaLofl_iff] at h
  split at h <;> omega

/-- Art. 26: la comisión remueve a su Presidencia o Vicepresidencia, "por incumplimiento de
funciones, con el voto favorable de la mayoría calificada de sus integrantes, remoción que será
ratificada por el Pleno de la Asamblea Nacional con el voto de la mayoría absoluta y previo informe
elaborado por una comisión ad hoc imparcial de cinco asambleístas de distintas bancadas". Antes de
resolver, el Pleno escucha a la autoridad. -/
def remueveAutoridadDeComision (incumplimiento informeAdHoc escuchada : Bool)
    (votosComision integrantes votosPleno miembros : Nat) : Bool :=
  incumplimiento && informeAdHoc && escuchada && calificada votosComision integrantes
    && absolutaLofl votosPleno miembros

/-- La comisión sola no remueve a nadie: en una de diez hacen falta siete votos y, después, 77 del
Pleno. -/
example : remueveAutoridadDeComision true true true 7 10 77 151 = true ∧
    remueveAutoridadDeComision true true true 6 10 77 151 = false ∧
    remueveAutoridadDeComision true true true 10 10 76 151 = false := by decide

/-- Art. 27: en ausencia definitiva de su Presidencia, "la comisión elegirá su reemplazo en el plazo
máximo de ocho días por el tiempo que reste para la culminación del período de elección y con el
voto favorable de la mayoría absoluta de sus integrantes". -/
def reemplazoDePresidenciaValido (dias votos integrantes : Nat) : Bool :=
  decide (dias ≤ 8) && absolutaLofl votos integrantes

/-- Reponer a la Presidencia de una comisión cuesta menos votos que removerla: con seis de diez se
la elige y con seis no se la remueve. -/
theorem elegir_cuesta_menos_que_remover :
    reemplazoDePresidenciaValido 8 6 10 = true ∧ calificada 6 10 = false := by decide

/-- Art. 28, numeral 3: la convocatoria y los documentos se remiten "por lo menos con veinticuatro
horas de anticipación a la sesión". -/
def convocatoriaComisionValida (horasAntes : Nat) : Bool := decide (24 ≤ horasAntes)

end LeyesEcuador.FuncionLegislativa
