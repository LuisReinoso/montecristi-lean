import LeyesEcuador.CodigoTributario.PlazosTributarios

/-!
# Sanciones con montos y plazos (Código Tributario, Arts. 103, 304, 363 y los innumerados tras el 329)

Autor: Daniel Sánchez

Montos y topes de sanciones que el Código fija en cifras: la multa de 30 a
1.500 dólares a los funcionarios que no observan la ley (Art. 103), la de 40 a
400 dólares por queja infundada (Art. 304), la clausura de hasta tres meses y
la suspensión de cargo de hasta treinta días (innumerados tras el Art. 329), y
los cinco días de defensa en el procedimiento sumario (Art. 363).

La multa general por contravenciones (Art. 349) y la de faltas reglamentarias
(primer innumerado tras el Art. 351) las cambió la reforma del R.O.-9S. 392
(19-X-2026) a un rango en remuneraciones básicas, que el consolidado de Lexis
todavía no recoge; quedan pendientes.

Los tres meses de clausura son meses calendario (Art. 12) y el modelo los
cuenta desde el día en que empieza la clausura (I-410).
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Art. 103: multa a funcionarios -/

/-- Art. 103: "La inobservancia de las leyes, reglamentos, jurisprudencia
obligatoria e instrucciones escritas de la administración, será sancionada con
multa de treinta dólares de los Estados Unidos de América (30 USD) a mil
quinientos dólares de los Estados Unidos de América (1.500 USD)." Multa
mínima: US$ 30, en centavos. -/
def multaMinimaFuncionario : Nat := 3000

/-- Multa máxima: US$ 1.500, en centavos. -/
def multaMaximaFuncionario : Nat := 150000

/-- Qué se impone al funcionario que no observa la ley. -/
inductive SancionFuncionario where
  | multa (monto : Nat)
  | destitucion
  deriving Repr, DecidableEq

/-- Art. 103: "En caso de reincidencia, serán sancionados con la destitución
del cargo por la máxima autoridad de la respectiva administración tributaria".
La multa que se pide se ajusta al rango legal. -/
def sancionAFuncionario (reincidente : Bool) (multaPedida : Nat) : SancionFuncionario :=
  if reincidente then .destitucion
  else .multa (min (max multaPedida multaMinimaFuncionario) multaMaximaFuncionario)

/-- La primera vez, la multa siempre queda entre 30 y 1.500 dólares. -/
theorem multa_funcionario_en_rango (m : Nat) :
    ∃ x, sancionAFuncionario false m = .multa x ∧ 3000 ≤ x ∧ x ≤ 150000 := by
  refine ⟨min (max m 3000) 150000, rfl, ?_, ?_⟩ <;> omega

example : sancionAFuncionario true 0 = .destitucion := by decide

/-! ## Art. 304: queja infundada -/

/-- Art. 304: "Quien hubiere propuesto una queja infundada, será sancionado con
multa de cuarenta a cuatrocientos dólares de los Estados Unidos de América sin
perjuicio de las otras sanciones a que haya lugar." -/
def multaQuejaInfundadaValida (monto : Nat) : Bool :=
  decide (usd 40 ≤ monto) && decide (monto ≤ usd 400)

example : multaQuejaInfundadaValida (usd 400) = true := by decide

example : multaQuejaInfundadaValida (usd 401) = false := by decide

/-! ## Innumerados tras el Art. 329: clausura y suspensión -/

/-- Innumerado tras el Art. 329 (`innumerado-tras-329-1`): "Salvo casos
especiales previstos en la ley, la clausura de un establecimiento no podrá
exceder de tres meses."

Último día de una clausura que empieza el día `inicio` y dura `meses`, con el
tope de tres meses (I-410). -/
def finDeClausura (inicio : Fecha) (meses : Nat) : Fecha := sumarMeses inicio (min meses 3)

/-- Pedir más de tres meses da lo mismo que pedir tres. -/
theorem clausura_tope (f : Fecha) (m : Nat) (h : 3 ≤ m) : finDeClausura f m = sumarMeses f 3 := by
  simp [finDeClausura, Nat.min_eq_right h]

/-- Una clausura de cinco meses que empieza el 15 de enero de 2027 termina el
15 de abril. -/
example : finDeClausura ⟨2027, 1, 15⟩ 5 = ⟨2027, 4, 15⟩ := by decide

/-- Innumerado tras el Art. 329 (`innumerado-tras-329-6`): "La pena de
suspensión en el desempeño de cargos públicos no podrá exceder de treinta días,
de acuerdo a la gravedad de la infracción." -/
def diasDeSuspension (pedidos : Nat) : Nat := min pedidos 30

theorem suspension_hasta_treinta (p : Nat) : diasDeSuspension p ≤ 30 := Nat.min_le_right _ _

/-- Innumerado tras el Art. 329 (`innumerado-tras-329-6`): "Dicha pena se
ejecutará desde el primer día del mes siguiente al de la fecha en que se
ejecutorió la sentencia que la impuso." -/
def inicioDeSuspension (ejecutoria : Fecha) : Fecha :=
  if ejecutoria.mes < 12 then ⟨ejecutoria.anio, ejecutoria.mes + 1, 1⟩
  else ⟨ejecutoria.anio + 1, 1, 1⟩

/-- Innumerado tras el Art. 329 (`innumerado-tras-329-6`): "Mientras dure la
suspensión, el empleado sancionado no tendrá derecho a percibir remuneraciones
ni pago por concepto alguno." Remuneración que se deja de pagar, con la
remuneración mensual entre 30 días (I-09). -/
def remuneracionNoPagada (remuneracionMensual dias : Nat) : Nat :=
  remuneracionMensual * diasDeSuspension dias / 30

/-- Nunca se pierde más de un mes de remuneración. -/
theorem suspension_cuesta_a_lo_sumo_un_mes (r d : Nat) : remuneracionNoPagada r d ≤ r := by
  simp only [remuneracionNoPagada]
  have h := suspension_hasta_treinta d
  calc r * diasDeSuspension d / 30 ≤ r * 30 / 30 :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
    _ = r := by omega

example : inicioDeSuspension ⟨2026, 12, 14⟩ = ⟨2027, 1, 1⟩ := by decide

example : remuneracionNoPagada (usd 1200) 15 = usd 600 := by decide

/-! ## Art. 363: defensa en el sumario -/

/-- Art. 363: "mediante un procedimiento sumario con notificación previa al
presunto infractor, concediéndole el término de cinco días para que ejerza su
defensa y practique todas las pruebas de descargo pertinentes a la
infracción." Último día de la defensa. -/
def finDeLaDefensa (feriados : List Fecha) (notificacion : Fecha) : Fecha :=
  vencimientoEnDias feriados notificacion 5

/-- Notificado el lunes 7 de diciembre de 2026, el presunto infractor puede
defenderse hasta el lunes 14. -/
example : finDeLaDefensa [] ⟨2026, 12, 7⟩ = ⟨2026, 12, 14⟩ := by decide

end LeyesEcuador.CodigoTributario
