import LeyesEcuador.LeyCompanias.CompaniasSociosYCapital

/-!
# Disolución, liquidación y prescripción (Ley de Compañías, Arts. 20, 183.3, 359, 360, 365, 366, 368, 377, 380, 383, 393, 394, 404, 410, 414.1, 420 y 421)

Autor: Daniel Sánchez

Las causas de disolución, las causales de pleno derecho de las compañías y de
la sociedad por acciones simplificada (SAS), los plazos de la liquidación y la
prescripción de la responsabilidad de los socios.

Desde la reforma de 2023 la ley ya no disuelve a una compañía por sus
pérdidas: el numeral 5 del Art. 377 y el innumerado de la SAS sobre pérdidas
operacionales están derogados. Lo que queda es el Art. 183.3: con pérdidas sin
cubrir no se reparten utilidades.

La ley distingue "término" y "plazo". El modelo cuenta el término en días
hábiles y el plazo en días calendario, y recibe los días ya contados (I-1217).
-/

namespace LeyesEcuador.LeyCompanias

/-! ## Causas de disolución (Art. 359) -/

/-- Art. 359: "Las sociedades se disuelven: a.- De pleno derecho; b.- Por
voluntad de los socios o accionistas; c.- Por decisión de la Superintendencia
de Compañías, Valores y Seguros; o d.- Por sentencia ejecutoriada." -/
inductive CausaDeDisolucion where
  | plenoDerecho
  | voluntad
  | decisionDeLaSuperintendencia
  | sentencia
  deriving Repr, DecidableEq

/-! ## Disolución de pleno derecho (Art. 360) -/

/-- Los hechos que el Art. 360 toma en cuenta. -/
structure HechosArt360 where
  plazoIndefinido : Bool
  plazoVencido : Bool
  prorrogaInscritaAntesDelVencimiento : Bool
  autoDeQuiebraEjecutoriado : Bool
  capitalBajoElMinimo : Bool
  plazoDeLaSuperintendenciaVencido : Bool
  especie : Especie
  socios : Nat
  mesesConMasDeQuinceSocios : Nat
  planDeLiquidacionSimplificadaAprobado : Bool

/-- Art. 360, numeral 4: "Que en las compañías de responsabilidad limitada el
número de socios excediere de quince y que, transcurrido el plazo de seis
meses, no se hubiere transformado en otra especie de compañía, o no se hubiere
reducido su número a quince socios o menos." Meses completos (I-1216). -/
def limitadaConExcesoDeSocios (h : HechosArt360) : Bool :=
  h.especie == .responsabilidadLimitada && decide (15 < h.socios) &&
    decide (6 ≤ h.mesesConMasDeQuinceSocios)

/-- Art. 360: "Son causales de disolución de pleno derecho de las compañías,
las siguientes: 1. El vencimiento del plazo de duración fijado en el contrato
social, salvo que antes de dicho vencimiento, se hubiera inscrito, en el
Registro Mercantil correspondiente, la escritura de prórroga de plazo. Esta
causal no tendrá aplicación si la compañía se hubiera constituido con su plazo
de duración indefinido; 2. El auto de quiebra de la sociedad legalmente
ejecutoriado." Y "3. No elevar el capital social a los mínimos establecidos en
esta ley dentro del plazo establecido por la Superintendencia". Y "5. La
aprobación del plan de liquidación, en los términos previstos en la Ley para la
liquidación simplificada de una compañía." -/
def disueltaDePlenoDerecho (h : HechosArt360) : Bool :=
  (!h.plazoIndefinido && h.plazoVencido && !h.prorrogaInscritaAntesDelVencimiento) ||
    h.autoDeQuiebraEjecutoriado ||
    (h.capitalBajoElMinimo && h.plazoDeLaSuperintendenciaVencido) ||
    limitadaConExcesoDeSocios h ||
    h.planDeLiquidacionSimplificadaAprobado

/-- Una compañía sin ninguna de las causales no se disuelve de pleno derecho. -/
def sinCausales (e : Especie) (n : Nat) : HechosArt360 :=
  { plazoIndefinido := true, plazoVencido := false,
    prorrogaInscritaAntesDelVencimiento := false, autoDeQuiebraEjecutoriado := false,
    capitalBajoElMinimo := false, plazoDeLaSuperintendenciaVencido := false,
    especie := e, socios := n, mesesConMasDeQuinceSocios := 0,
    planDeLiquidacionSimplificadaAprobado := false }

/-- Una limitada con dieciséis socios no se disuelve antes de seis meses; a los
seis, sí. -/
example : disueltaDePlenoDerecho
    { sinCausales .responsabilidadLimitada 16 with mesesConMasDeQuinceSocios := 5 } = false := by
  decide
example : disueltaDePlenoDerecho
    { sinCausales .responsabilidadLimitada 16 with mesesConMasDeQuinceSocios := 6 } = true := by
  decide

/-- Con plazo indefinido, el paso del tiempo no disuelve. -/
example : disueltaDePlenoDerecho
    { sinCausales .anonima 3 with plazoVencido := true } = false := by decide

/-- La causal del numeral 4 solo alcanza a quien ya no puede funcionar como
limitada según el Art. 95 (`sociosAdmisibles`). -/
theorem exceso_de_socios_es_inadmisible (h : HechosArt360)
    (hx : limitadaConExcesoDeSocios h = true) :
    sociosAdmisibles .responsabilidadLimitada h.socios = false := by
  simp only [limitadaConExcesoDeSocios, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hx
  simp only [sociosAdmisibles, minimoDeSocios, maximoDeSocios, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  right
  omega

/-- Las otras especies nunca caen en la causal del numeral 4. -/
theorem exceso_solo_en_limitada (h : HechosArt360) (he : h.especie ≠ .responsabilidadLimitada) :
    limitadaConExcesoDeSocios h = false := by
  simp [limitadaConExcesoDeSocios, he]

/-! ## Falta de información anual (Arts. 20 y 377) -/

/-- Art. 20: las compañías "enviarán a ésta, en el primer cuatrimestre de cada
año o según lo establezcan los períodos de presentación aprobados por la
máxima autoridad o su delegado" sus estados financieros y la nómina de
administradores y socios. Mes de envío (1 = enero), salvo otro período
aprobado. -/
def informacionAnualATiempo (mes : Nat) : Bool := decide (1 ≤ mes) && decide (mes ≤ 4)

/-- Art. 377, numeral 7: la Superintendencia puede declarar disuelta a la
compañía por "Incumplir, por el lapso de dos años seguidos, con lo dispuesto en
el artículo 20 de esta ley." Es una facultad ("podrá"). -/
def superintendenciaPuedeDisolverPorArt20 (aniosSeguidosSinInformar : Nat) : Bool :=
  decide (2 ≤ aniosSeguidosSinInformar)

/- `innumerado-tras-317-57`: "Son causales de disolución de pleno derecho de
las sociedades por acciones simplificadas, las siguientes: 1. Incumplir, por
tres ejercicios económicos consecutivos, con lo dispuesto en el artículo 20 de
la presente Ley". -/
def sasDisueltaPorArt20 (ejerciciosConsecutivosSinInformar : Nat) : Bool :=
  decide (3 ≤ ejerciciosConsecutivosSinInformar)

/-- Si la SAS ya se disolvió de pleno derecho por no informar, la
Superintendencia habría podido disolver por lo mismo a cualquier otra compañía
(I-1219). -/
theorem sas_disuelta_implica_facultad (n : Nat) (h : sasDisueltaPorArt20 n = true) :
    superintendenciaPuedeDisolverPorArt20 n = true := by
  simp only [sasDisueltaPorArt20, superintendenciaPuedeDisolverPorArt20,
    decide_eq_true_eq] at *
  omega

example : superintendenciaPuedeDisolverPorArt20 2 = true := by decide
example : sasDisueltaPorArt20 2 = false := by decide

/-! ## Pérdidas y reparto de utilidades (Art. 183.3) -/

/-- Art. 183.3: "Cuando la sociedad registre pérdidas operacionales y disponga
de reservas, éstas serán llamadas a enjugarlas automáticamente." Y "las
utilidades obtenidas en un ejercicio económico no podrán ser distribuidas
mientras no se cubran las pérdidas operacionales de ejercicios anteriores."
Utilidad que se puede repartir: lo que queda después de cubrir con ella las
pérdidas que las reservas no alcanzaron a cubrir (I-1218). -/
def utilidadRepartible (utilidad perdidasAnteriores reservasDisponibles : Nat) : Nat :=
  utilidad - (perdidasAnteriores - reservasDisponibles)

/-- Sin pérdidas pendientes, toda la utilidad es repartible. -/
theorem sin_perdidas_todo_repartible (u r : Nat) : utilidadRepartible u 0 r = u := by
  simp [utilidadRepartible]

/-- Nunca se reparte más que la utilidad del ejercicio. -/
theorem repartible_no_excede (u p r : Nat) : utilidadRepartible u p r ≤ u := by
  simp only [utilidadRepartible]
  omega

/-- Más pérdidas nunca dejan más para repartir. -/
theorem mas_perdidas_menos_reparto (u r : Nat) {p q : Nat} (h : p ≤ q) :
    utilidadRepartible u q r ≤ utilidadRepartible u p r := by
  simp only [utilidadRepartible]
  omega

/-- Con US$ 1.000 de pérdidas y US$ 400 de reservas, de una utilidad de
US$ 1.500 solo se reparten US$ 900. -/
example : utilidadRepartible (usd 1500) (usd 1000) (usd 400) = usd 900 := by decide

/-! ## Plazos de la liquidación -/

/-- Art. 365: "En un término no mayor de treinta días, contado a partir de la
inscripción de la resolución de liquidación en el Registro Mercantil, el
representante legal elaborará el balance inicial de liquidación". Art. 393
da el mismo término al liquidador: "en un término no mayor a treinta días desde
la inscripción de su nombramiento". -/
def balanceInicialATiempo (diasHabiles : Nat) : Bool := decide (diasHabiles ≤ 30)

/-- Art. 380, numeral 5: convocar a los acreedores "con el fin de que en el
término de sesenta días presenten a la compañía los documentos que justifiquen
sus acreencias". -/
def terminoDeAcreedores : Nat := 60

/-- Art. 366: el representante legal "dispondrá de un término no mayor a sesenta
días para calificarlas y hacerlas constar en un nuevo balance." Art. 394: "el
liquidador en un término no mayor a sesenta días elaborará un nuevo balance". -/
def terminoParaCalificar : Nat := 60

/-- Días hábiles, desde el inicio del término de acreedores, en que debe estar
el nuevo balance: 120. -/
theorem nuevo_balance_a_los_120 : terminoDeAcreedores + terminoParaCalificar = 120 := rfl

/-- Art. 368: "Extinguido el pasivo, el representante legal a cargo de la
liquidación, en un plazo no mayor a sesenta días deberá elaborar el balance
final de liquidación". -/
def balanceFinalATiempo (diasDesdeQueSeExtinguioElPasivo : Nat) : Bool :=
  decide (diasDesdeQueSeExtinguioElPasivo ≤ 60)

/-- Art. 368: "se distribuirá o adjudicará el remanente en proporción a lo que a
cada socio o accionista le corresponda de acuerdo con su participación en el
capital social. Se respetarán, en todo caso, los acuerdos a los que lleguen los
accionistas o socios respecto del remanente." Sin acuerdo, reparto
proporcional. -/
def repartoDelRemanente (remanente : Nat) (participaciones : List Nat)
    (acuerdo : Option (List Nat)) : List Nat :=
  acuerdo.getD (repartir remanente participaciones)

theorem remanente_sin_acuerdo_no_excede (r : Nat) (ps : List Nat) :
    (repartoDelRemanente r ps none).sum ≤ r :=
  repartir_sum_le r ps

example : repartoDelRemanente (usd 900) [60, 30, 10] none = [usd 540, usd 270, usd 90] := by
  decide

/-- Art. 383: el liquidador "dispondrá del término de cinco días, contados a
partir de dicha inscripción, para actualizar el Registro Único de
Contribuyentes de la compañía". -/
def rucActualizadoATiempo (diasHabiles : Nat) : Bool := decide (diasHabiles ≤ 5)

/-- Art. 404: "Las cuotas no reclamadas dentro de los noventa días siguientes a
la aprobación del balance final, se depositarán a orden de un juez de lo
Civil". -/
def cuotaSeDepositaEnElJuzgado (reclamada : Bool) (diasDesdeLaAprobacion : Nat) : Bool :=
  !reclamada && decide (90 < diasDesdeLaAprobacion)

example : cuotaSeDepositaEnElJuzgado false 90 = false := by decide
example : cuotaSeDepositaEnElJuzgado false 91 = true := by decide

/-- Art. 410: "si no hubiere terminado el trámite de disolución y liquidación en
el lapso de nueve meses desde que se inscribió la resolución respectiva en el
Registro Mercantil, la Superintendencia podrá cancelar la inscripción de la
compañía en el Registro Mercantil, salvo que el representante legal a cargo de
la liquidación o el liquidador, justificadamente, soliciten una prórroga." Sin pasivos no hay espera: "En el caso de que la compañía no
cuente con pasivos, la Superintendencia, de oficio o a petición de parte, deberá emitir
una resolución de cancelación." -/
def superintendenciaPuedeCancelar (sinPasivos terminado prorrogaSolicitada : Bool)
    (meses : Nat) : Bool :=
  !terminado && (sinPasivos || (!prorrogaSolicitada && decide (9 ≤ meses)))

example : superintendenciaPuedeCancelar false false false 9 = true := by decide
example : superintendenciaPuedeCancelar false false true 12 = false := by decide
example : superintendenciaPuedeCancelar true false false 2 = true := by decide

/-! ## Reactivación (Art. 414.1) -/

/-- Art. 414.1: "Cualquiera que haya sido la causa de disolución, la compañía
puede reactivarse hasta antes de que se cancele su inscripción en el Registro
Mercantil, siempre que se hubiere solucionado la causa que motivó su
disolución." Si la disolución de oficio vino de un informe de inspección o control, "se
tendrá que contar con un informe favorable del área pertinente". -/
def puedeReactivarse (inscripcionCancelada causaSolucionada disueltaPorInforme
    informeFavorable : Bool) : Bool :=
  !inscripcionCancelada && causaSolucionada && (!disueltaPorInforme || informeFavorable)

/-- Una vez cancelada la inscripción, ya no hay reactivación. -/
theorem cancelada_no_se_reactiva (c d i : Bool) :
    puedeReactivarse true c d i = false := by simp [puedeReactivarse]

/-! ## Prescripción (Arts. 420 y 421) -/

/-- Art. 420: "la responsabilidad de los socios o de sus sucesores en derecho
en las compañías prescribirá a los cinco años contados desde fecha de
inscripción de la resolución de cancelación en el Registro Mercantil". Art.
421: "La prescripción de que trata el artículo anterior no tiene lugar en el
caso de que la compañía termine por quiebra". Años completos desde la
inscripción de la cancelación (I-1220). -/
def responsabilidadDeSociosPrescrita (terminoPorQuiebra : Bool) (anios : Nat) : Bool :=
  !terminoPorQuiebra && decide (5 ≤ anios)

/-- Si la compañía terminó por quiebra, la prescripción del Art. 420 no corre. -/
theorem quiebra_sin_prescripcion_especial (a : Nat) :
    responsabilidadDeSociosPrescrita true a = false := rfl

example : responsabilidadDeSociosPrescrita false 5 = true := by decide
example : responsabilidadDeSociosPrescrita false 4 = false := by decide

end LeyesEcuador.LeyCompanias
