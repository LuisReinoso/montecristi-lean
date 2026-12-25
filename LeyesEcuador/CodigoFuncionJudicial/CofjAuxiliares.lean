import LeyesEcuador.CodigoFuncionJudicial.CofjInhabilidades

/-!
# Depositarios, síndicos, liquidadores y justicia abierta (Código Orgánico de la Función Judicial, Arts. 309, 310, 312, 313, 314, 316, 317 y 319)

Autor: Daniel Sánchez

Los demás órganos auxiliares, con el texto que puso el Código Orgánico Administrativo en 2017, y la
información que la Función Judicial tiene que publicar desde la ley del 8 de diciembre de 2020.
-/

namespace LeyesEcuador.CodigoFuncionJudicial

/-! ## Art. 309: incompatibilidad -/

/-- Art. 309: depositarios, síndicos y liquidadores "no podrán actuar en causas en que tuvieren interés ella o él, su cónyuge o
conviviente o sus parientes dentro del cuarto grado de consanguinidad o segundo de afinidad." El interesado se da por su
vínculo con el auxiliar; `none` es que no hay ningún interesado cercano. -/
def auxiliarPuedeActuar (interesPropio : Bool) (interesado : Option LOSEP.Vinculo) : Bool :=
  !interesPropio && (interesado.map LOSEP.vinculoDeNepotismo).getD false == false

/-- Es el mismo círculo de parientes que impide a un juez resolver (Art. 128). -/
theorem auxiliar_como_juez (v : LOSEP.Vinculo) :
    auxiliarPuedeActuar false (some v) = !juezImpedido false v := by
  simp only [auxiliarPuedeActuar, juezImpedido, Option.map_some, Option.getD_some]
  cases LOSEP.vinculoDeNepotismo v <;> rfl

/-! ## Arts. 310 a 314: el depositario judicial -/

/-- Art. 310: el juez designa "a la persona propuesta por la parte solicitante", o por circunstancias especiales al mismo poseedor del
bien. "En caso de oposición justificada de la o el acreedor a esta designación, la o el propietario del bien deberá caucionar el
valor total de los bienes depositados." Caución que se exige. -/
def caucionExigida (sigueElPoseedor oposicionJustificada : Bool) (valorDeLosBienes : Nat) : Nat :=
  if sigueElPoseedor && oposicionJustificada then valorDeLosBienes else 0

/-- Art. 312: si "la cosa depositada produjo una cantidad mayor que la recaudada, la o el depositario perderá los derechos que le asigna la
ley y pagará la diferencia". Devuelve los derechos que cobra y lo que paga. -/
def cuentaDelDepositario (derechos producido recaudado : Nat) : Nat × Nat :=
  if recaudado < producido then (0, producido - recaudado) else (derechos, 0)

/-- El depositario nunca cobra derechos y paga diferencia a la vez. -/
theorem o_cobra_o_paga (d p r : Nat) :
    (cuentaDelDepositario d p r).1 = 0 ∨ (cuentaDelDepositario d p r).2 = 0 := by
  unfold cuentaDelDepositario
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

example : cuentaDelDepositario 300 1000 800 = (0, 200) ∧ cuentaDelDepositario 300 1000 1000 = (300, 0) := by decide

/-- Art. 313: "está prohibido de hacer uso o de aprovecharse de la cosa depositada, por cualquier medio", y tiene que procurar que
rinda frutos para el dueño y el acreedor. -/
def depositarioPuedeUsar (_conPermisoDelJuez : Bool) : Bool := false

/-- Art. 314: el remate anticipado procede para "bienes muebles y papeles fiduciarios" cuando "su conservación sea onerosa o esté sujeta a
deterioros o manifiesta y grave desvalorización." -/
def remateAnticipado (muebleOPapel conservacionOnerosa deterioro desvalorizacionGrave : Bool) : Bool :=
  muebleOPapel && (conservacionOnerosa || deterioro || desvalorizacionGrave)

/-- Un inmueble no se remata por esta vía aunque se deteriore. -/
theorem inmueble_sin_remate_anticipado (o d g : Bool) : remateAnticipado false o d g = false := rfl

/-- Art. 314: contra la orden de remate "habrá únicamente recurso de apelación en efecto no suspensivo". Apelar no
lo detiene. -/
def remateSigue (ordenado _apelado : Bool) : Bool := ordenado

/-! ## Arts. 316 y 317: síndicos y liquidadores -/

/-- Art. 316, numeral 3: el síndico deposita "diariamente, en el banco correspondiente, las cantidades que recaude" e informa "cada seis
meses" al juez y al Consejo, "bajo pena de destitución." -/
def sindicoAlDia (depositaCadaDia : Bool) (ultimoInforme hoy : CodigoTributario.Fecha) : Bool :=
  depositaCadaDia && dentroDeMeses ultimoInforme 6 hoy

example : sindicoAlDia true ⟨2026, 1, 15⟩ ⟨2026, 7, 15⟩ = true ∧
    sindicoAlDia true ⟨2026, 1, 15⟩ ⟨2026, 7, 16⟩ = false := by decide

/-- Art. 317: "Se prohíbe expresamente que actúe como liquidadora o liquidador de costas, una o un servidor judicial." -/
def puedeLiquidarCostas (esServidorJudicial : Bool) : Bool := !esServidorJudicial

/-! ## Art. 319: qué es público -/

/-- Información que tiene la Función Judicial. -/
inductive InformacionJudicial where
  | estadisticasPorMateriaYProvincia
  | evaluacionesDeDesempeno
  | agendasDeJudicaturas
  | sentencias
  | limitadaPorLaLey
  deriving Repr, DecidableEq

/-- Art. 319: el acceso no tiene "mayores limitaciones que las expresamente establecidas por la ley". Se publican, entre otras cosas,
"Estadísticas judiciales por materia, mes, año y provincia", los "resultados de las evaluaciones de desempeño", las "Agendas de las
judicaturas, tribunales y cortes" y los "Procesos judiciales, sentencias expedidas, jurisprudencia." -/
def esPublica : InformacionJudicial → Bool
  | .limitadaPorLaLey => false
  | _ => true

/-- Cómo le fue a un juez en su evaluación es información pública. -/
example : esPublica .evaluacionesDeDesempeno = true := rfl

end LeyesEcuador.CodigoFuncionJudicial
