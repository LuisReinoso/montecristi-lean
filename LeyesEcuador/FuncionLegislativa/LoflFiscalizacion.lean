import LeyesEcuador.FuncionLegislativa.LoflMayorias

/-!
# Pedidos de información e investigaciones (Ley Orgánica de la Función Legislativa, Arts. 75 a 77)

Autor: Daniel Sánchez

Qué pasa cuando una autoridad no entrega la información que le piden, cuánto dura
la comparecencia, con qué votos decide la comisión y qué plazos tiene una
investigación. El juicio político está en `LoflJuicioPolitico.lean`.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Art. 75: pedido de información -/

/-- Quién hizo el pedido. -/
inductive RequirenteDeInformacion where
  | asambleista
  | comision
  deriving Repr, DecidableEq

/-- Art. 75: hay incumplimiento si "en un plazo de diez días, las y los funcionarios no entreguen la
información solicitada o la entreguen de forma incompleta". `entrega` es el día en que llegó, si
llegó, y `hoy`, los días que pasaron desde el pedido. -/
def incumplePedido (hoy : Nat) (entrega : Option Nat) (completa : Bool) : Bool :=
  match entrega with
  | none => decide (10 < hoy)
  | some d => decide (10 < d) || !completa

/-- La entrega incompleta cuenta como incumplimiento aunque llegue el primer día. -/
theorem incompleta_es_incumplimiento (h d : Nat) : incumplePedido h (some d) false = true := by
  simp [incumplePedido]

example : incumplePedido 11 (some 10) true = false ∧ incumplePedido 11 (some 11) true = true ∧
    incumplePedido 10 none false = false ∧ incumplePedido 11 none false = true := by decide

/-- Art. 75: si el pedido fue de un asambleísta, el caso pasa por el Consejo de Administración
Legislativa, que lo remite "en el plazo máximo de cinco días". "Si el pedido de información fue
realizado por una comisión, procederá directamente conforme al artículo siguiente." -/
def diasHastaLaComision : RequirenteDeInformacion → Nat
  | .asambleista => 5
  | .comision => 0

/-! ## Art. 76: contestación y comparecencia -/

/-- Art. 76: la autoridad contesta de nuevo o completa "en el plazo de cinco días"; si no lo hace,
"en un plazo de diez días, comparecerá en persona ante la comisión, previa convocatoria". Con el
plazo inicial de diez días, este es el último día para comparecer. -/
def ultimoDiaParaComparecer (r : RequirenteDeInformacion) : Nat :=
  10 + diasHastaLaComision r + 5 + 10

/-- Quien ignora el pedido de un asambleísta puede tardar treinta días en dar la cara; si pide una
comisión, veinticinco. -/
theorem comparecencia_en_treinta_dias :
    ultimoDiaParaComparecer .asambleista = 30 ∧ ultimoDiaParaComparecer .comision = 25 := by decide

/-- Art. 76: la autoridad absuelve los cuestionamientos "durante un tiempo máximo de cuarenta
minutos"; cada asambleísta pregunta "por un tiempo no mayor de diez minutos cada uno, en un máximo
de dos intervenciones"; y la réplica "no podrá durar más de veinte minutos". Los diez minutos se
toman como el total de cada asambleísta, repartido en una o dos intervenciones (I-2614). -/
def minutosDeComparecencia (preguntan : Nat) : Nat := 40 + 10 * preguntan + 20

/-- Con una comisión de diez y el asambleísta que inició el trámite, casi tres horas. -/
example : minutosDeComparecencia (10 + 1) = 2 * 60 + 50 := by decide

/-- Lo que la comisión decide después de la comparecencia. -/
inductive DecisionTrasComparecencia where
  | archivar
  | pedirJuicioPolitico
  deriving Repr, DecidableEq

/-- Art. 76: archiva "con la mayoría absoluta de sus miembros" y pide el juicio político "con la
mayoría de sus miembros". Las dos se leen como mayoría absoluta de la comisión (I-2615). -/
def comisionDecide (_d : DecisionTrasComparecencia) (votos integrantes : Nat) : Bool :=
  absolutaLofl votos integrantes

/-- Los votos de una comisión nunca reemplazan las firmas. Ni la comisión entera, si tiene hasta 37
integrantes, llega a la cuarta parte de 151 que el Art. 131 de la Constitución pide para el juicio
político. La petición del Art. 76 sirve si después se juntan las 38 firmas del Art. 79 (I-2616). -/
theorem comision_no_reemplaza_las_firmas (votos integrantes : Nat) (h : integrantes ≤ 37)
    (hv : votos ≤ integrantes) : puedeSolicitarJuicioAutoridad votos 151 = false := by
  simp only [puedeSolicitarJuicioAutoridad, alMenos, decide_eq_false_iff_not]
  omega

/-- Art. 76: "Si la o el funcionario público no comparece en la fecha y hora fijada en la
convocatoria o no remite la información, será causal de enjuiciamiento político." -/
def causalPorNoResponder (comparecio remitioLaInformacion : Bool) : Bool :=
  !comparecio || !remitioLaInformacion

/-- Comparecer sin entregar la información sigue siendo causal. -/
example : causalPorNoResponder true false = true ∧ causalPorNoResponder true true = false := by decide

/-! ## Art. 77: investigaciones -/

/-- Art. 77: la comisión tiene "un plazo no mayor a treinta días para la presentación del informe
correspondiente", con "una prórroga máxima de treinta días y por una sola vez", y "no podrá remitir
el informe antes de los primeros veinte días de investigación". `prorroga` son los días concedidos,
0 si no hubo. -/
def informeDeInvestigacionATiempo (dias prorroga : Nat) : Bool :=
  decide (20 ≤ dias) && decide (prorroga ≤ 30) && decide (dias ≤ 30 + prorroga)

theorem investigacion_entre_20_y_60 (d p : Nat) (h : informeDeInvestigacionATiempo d p = true) :
    20 ≤ d ∧ d ≤ 60 := by
  simp only [informeDeInvestigacionATiempo, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Art. 77: el informe "será puesto en conocimiento del Pleno de la Asamblea Nacional en el plazo
máximo de treinta días". Con la prórroga completa, el Pleno lo conoce a lo más noventa días después
de empezada la investigación. -/
theorem pleno_conoce_en_90_dias (d p k : Nat) (h : informeDeInvestigacionATiempo d p = true)
    (hk : k ≤ 30) : d + k ≤ 90 := by
  have := (investigacion_entre_20_y_60 d p h).2
  omega

/-- Quién puede pedir la investigación. Art. 77: "el Pleno de la Asamblea Nacional o el Consejo de
Administración Legislativa, podrá requerir a una de las comisiones especializadas, o a la Comisión
de Fiscalización y Control Político, la investigación". Un asambleísta por su cuenta no puede. -/
def puedeOrdenarInvestigacion (decideElPleno decideElCal : Bool) : Bool := decideElPleno || decideElCal

end LeyesEcuador.FuncionLegislativa
