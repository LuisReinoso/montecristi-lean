import LeyesEcuador.COIP.Penas
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Multas y servicio comunitario (COIP, Arts. 55, 63, 69 y 70)

Autor: Daniel Sánchez

El Art. 70 asigna a cada rango de pena privativa de libertad una multa en salarios básicos
unificados. Aquí está la tabla completa, la multa en centavos para un salario básico dado, la
acumulación de multas, las formas de pago del Art. 69 y los límites del servicio comunitario del
Art. 63.

La multa sigue el rango del tipo penal, no la pena agravada o atenuada; un rango que no está en
la tabla no tiene multa por el Art. 70 (I-506). Los porcentajes del salario básico se redondean
hacia abajo al centavo (I-01).
-/

namespace LeyesEcuador.COIP

open Acuerdos

/-! ## Art. 70: la tabla de multas -/

/-- Los quince numerales del Art. 70, nombrados por el rango de pena que cubren. -/
inductive EscalaMulta where
  | unoATreintaDias
  | unoADosMeses
  | dosASeisMeses
  | seisMesesAUnAnio
  | seisMesesADosAnios
  | unoATresAnios
  | tresACincoAnios
  | cincoASieteAnios
  | sieteADiezAnios
  | diezATreceAnios
  | treceADieciseisAnios
  | dieciseisADiecinueveAnios
  | diecinueveAVeintidosAnios
  | veintidosAVeintiseisAnios
  | veintiseisATreintaAnios
  deriving Repr, DecidableEq

open EscalaMulta

/-- Los numerales en el orden del artículo. -/
def escalas : List EscalaMulta :=
  [unoATreintaDias, unoADosMeses, dosASeisMeses, seisMesesAUnAnio, seisMesesADosAnios,
    unoATresAnios, tresACincoAnios, cincoASieteAnios, sieteADiezAnios, diezATreceAnios,
    treceADieciseisAnios, dieciseisADiecinueveAnios, diecinueveAVeintidosAnios,
    veintidosAVeintiseisAnios, veintiseisATreintaAnios]

/-- El rango de pena de cada numeral, en días (I-501).

Art. 70, numeral 1: "En las infracciones sancionadas con pena privativa de libertad de uno a
treinta días, se aplicará la multa de veinticinco por ciento de un salario básico unificado del
trabajador en general."

Art. 70, numeral 15: "En las infracciones sancionadas con pena privativa de libertad de
veintiséis a treinta años se aplicará la multa de mil a mil quinientos salarios básicos
unificados del trabajador en general." -/
def EscalaMulta.rango : EscalaMulta → Rango
  | unoATreintaDias => ⟨1, 30⟩
  | unoADosMeses => ⟨meses 1, meses 2⟩
  | dosASeisMeses => ⟨meses 2, meses 6⟩
  | seisMesesAUnAnio => ⟨meses 6, anios 1⟩
  | seisMesesADosAnios => ⟨meses 6, anios 2⟩
  | unoATresAnios => ⟨anios 1, anios 3⟩
  | tresACincoAnios => ⟨anios 3, anios 5⟩
  | cincoASieteAnios => ⟨anios 5, anios 7⟩
  | sieteADiezAnios => ⟨anios 7, anios 10⟩
  | diezATreceAnios => ⟨anios 10, anios 13⟩
  | treceADieciseisAnios => ⟨anios 13, anios 16⟩
  | dieciseisADiecinueveAnios => ⟨anios 16, anios 19⟩
  | diecinueveAVeintidosAnios => ⟨anios 19, anios 22⟩
  | veintidosAVeintiseisAnios => ⟨anios 22, anios 26⟩
  | veintiseisATreintaAnios => ⟨anios 26, anios 30⟩

/-- La multa de cada numeral, en porcentaje de un salario básico unificado: el mínimo y el
máximo.

Art. 70, numeral 10: "En las infracciones sancionadas con pena privativa de libertad de diez a
trece años se aplicará la multa de cuarenta a sesenta salarios básicos unificados del trabajador
en general."

Art. 70, numeral 11: "En las infracciones sancionadas con pena privativa de libertad de trece a
dieciséis años se aplicará la multa de cien a trescientos salarios básicos unificados del
trabajador en general." -/
def EscalaMulta.porcentajeSBU : EscalaMulta → Rango
  | unoATreintaDias => ⟨25, 25⟩
  | unoADosMeses => ⟨100, 200⟩
  | dosASeisMeses => ⟨200, 300⟩
  | seisMesesAUnAnio => ⟨300, 400⟩
  | seisMesesADosAnios => ⟨300, 800⟩
  | unoATresAnios => ⟨400, 1000⟩
  | tresACincoAnios => ⟨1000, 1200⟩
  | cincoASieteAnios => ⟨1200, 2000⟩
  | sieteADiezAnios => ⟨2000, 4000⟩
  | diezATreceAnios => ⟨4000, 6000⟩
  | treceADieciseisAnios => ⟨10000, 30000⟩
  | dieciseisADiecinueveAnios => ⟨30000, 60000⟩
  | diecinueveAVeintidosAnios => ⟨60000, 80000⟩
  | veintidosAVeintiseisAnios => ⟨80000, 100000⟩
  | veintiseisATreintaAnios => ⟨100000, 150000⟩

/-- La multa en centavos, para un salario básico unificado `sbu` en centavos. -/
def multa (e : EscalaMulta) (sbu : Nat) : Rango :=
  ⟨porcentaje e.porcentajeSBU.min sbu, porcentaje e.porcentajeSBU.max sbu⟩

/-- El numeral que corresponde al rango de pena de un tipo penal, si hay uno. -/
def escalaDe (r : Rango) : Option EscalaMulta := escalas.find? (fun e => e.rango == r)

/-- Cada rango de la tabla lleva a su propio numeral: no hay dos numerales con el mismo rango, así
que la multa queda determinada. -/
theorem escalaDe_rango (e : EscalaMulta) : escalaDe e.rango = some e := by
  cases e <;> decide

/-- Art. 70: "En las infracciones en las que no existan penas privativas de libertad se aplicará la
multa prevista en cada tipo." Un rango que no está en la tabla, como el de uno a cinco años, no
recibe multa por el Art. 70 (I-506). -/
theorem uno_a_cinco_anios_sin_numeral : escalaDe ⟨anios 1, anios 5⟩ = none := by decide

/-- Todos los rangos y todas las multas de la tabla están bien formados. -/
theorem tabla_bien_formada :
    escalas.all (fun e => e.rango.bienFormado && e.porcentajeSBU.bienFormado) = true := by
  decide

/-- A más pena, más multa: a lo largo de la tabla no baja ni el máximo de la pena ni el mínimo ni
el máximo de la multa. -/
theorem multa_crece_con_la_pena :
    (escalas.zip escalas.tail).all (fun (a, b) =>
      decide (a.rango.max ≤ b.rango.max) &&
      decide (a.porcentajeSBU.min ≤ b.porcentajeSBU.min) &&
      decide (a.porcentajeSBU.max ≤ b.porcentajeSBU.max)) = true := by
  decide

/-- Ningún rango de la tabla, agravado en un tercio (Arts. 44 y 57), pasa de los cuarenta años
del Art. 59. -/
theorem tabla_agravada_cabe_en_cuarenta_anios :
    escalas.all (fun e => decide (penaReincidencia e.rango ≤ penaMaxima)) = true := by
  decide

/-- El homicidio (Art. 144) cae en el numeral 10. -/
theorem multa_del_homicidio : escalaDe homicidio = some diezATreceAnios := by decide

/-- Con el salario básico de 2026 (US$ 482), la multa del homicidio va de US$ 19.280 a
US$ 28.920. -/
example : (salarioBasico 2026).map (multa diezATreceAnios) = some ⟨usd 19280, usd 28920⟩ := by
  decide

/-- Una contravención de uno a treinta días: el 25 % de US$ 482 son US$ 120,50. -/
example : (salarioBasico 2026).map (multa unoATreintaDias) = some ⟨12050, 12050⟩ := by decide

/-! ## Art. 55: acumulación de multas -/

/-- Art. 55: "Las multas se acumulan hasta el doble de la máxima impuesta." -/
def acumularMultas (multas : List Nat) : Nat := min multas.sum (2 * masGrave multas)

theorem multas_hasta_el_doble (multas : List Nat) :
    acumularMultas multas ≤ 2 * masGrave multas := by
  simp only [acumularMultas]
  omega

/-- Acumular nunca da menos que la multa más alta. -/
theorem multas_no_bajan_de_la_mayor (multas : List Nat) :
    masGrave multas ≤ acumularMultas multas := by
  have := masGrave_le_sum multas
  simp only [acumularMultas]
  omega

example : acumularMultas [usd 1000, usd 800, usd 900] = usd 2000 := by decide

/-! ## Art. 69: cómo se paga la multa -/

/-- Art. 69, numeral 1: "Multa, cuyo valor se determina en salarios básicos unificados del
trabajador en general." Las formas de cumplirla. -/
inductive FormaDePago where
  | integraEInmediata
  | aPlazos
  | condonacionParcial
  | servicioComunitario
  deriving Repr, DecidableEq

/-- Art. 69, numeral 1, literal c: "Servicio comunitario equivalente, únicamente en las
infracciones sancionadas con penas privativas de libertad de un día a seis meses." -/
def admiteServicioComunitario (r : Rango) : Bool := decide (1 ≤ r.min) && decide (r.max ≤ meses 6)

/-- Art. 69, numeral 1: el pago íntegro es la regla; "cuando la persona sentenciada demuestre su
incapacidad material para cancelarla en las condiciones antes previstas", el juez puede autorizar
las otras formas. La condonación parcial pide además extrema pobreza. -/
def formaPermitida (incapacidadMaterial pobrezaExtrema : Bool) (r : Rango) : FormaDePago → Bool
  | .integraEInmediata => true
  | .aPlazos => incapacidadMaterial
  | .condonacionParcial => incapacidadMaterial && pobrezaExtrema
  | .servicioComunitario => incapacidadMaterial && admiteServicioComunitario r

/-- Solo los tres primeros numerales del Art. 70 admiten pagar la multa con servicio
comunitario. -/
theorem servicio_comunitario_solo_hasta_seis_meses :
    escalas.filter (fun e => admiteServicioComunitario e.rango) =
      [unoATreintaDias, unoADosMeses, dosASeisMeses] := by decide

/-- Sin incapacidad material probada, solo cabe el pago íntegro. -/
theorem sin_incapacidad_solo_pago_integro (p : Bool) (r : Rango) (f : FormaDePago)
    (h : formaPermitida false p r f = true) : f = .integraEInmediata := by
  cases f <;> simp_all [formaPermitida]

/-! ## Art. 63: servicio comunitario -/

/-- Art. 63: el servicio comunitario "en ningún caso superará las doscientas cuarenta horas."

Art. 63: "En caso de infracciones sancionadas con penas de hasta seis meses de restricción de
libertad, el servicio comunitario no se realizará por más de ciento ochenta horas; en caso de
contravenciones, por no más de ciento veinte horas". Una contravención tiene el tope de ciento
veinte horas aunque su pena tampoco pase de seis meses (I-507). -/
def horasMaximasServicioComunitario (i : Infraccion) (penaMaximaDias : Nat) : Nat :=
  match i with
  | .contravencion => 120
  | .delito => if penaMaximaDias ≤ meses 6 then 180 else 240

theorem servicio_comunitario_hasta_240 (i : Infraccion) (p : Nat) :
    horasMaximasServicioComunitario i p ≤ 240 := by
  cases i <;> simp only [horasMaximasServicioComunitario] <;> (try split) <;> omega

/-- Art. 63, numeral 3: "Que su duración diaria no exceda de tres horas ni sea menor a quince
horas semanales." Una semana de servicio, con las horas de cada día (I-507). -/
def semanaValida (horasPorDia : List Nat) : Bool :=
  horasPorDia.all (fun h => decide (h ≤ 3)) && decide (15 ≤ horasPorDia.sum)

theorem sum_le_tres_por_dia (l : List Nat) (h : l.all (fun h => decide (h ≤ 3)) = true) :
    l.sum ≤ 3 * l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.sum_cons, List.length_cons]
    have := ih h.2
    omega

/-- Con tres horas al día como máximo, las quince horas semanales piden al menos cinco días de
servicio. -/
theorem al_menos_cinco_dias (l : List Nat) (h : semanaValida l = true) : 5 ≤ l.length := by
  simp only [semanaValida, Bool.and_eq_true, decide_eq_true_eq] at h
  have := sum_le_tres_por_dia l h.1
  omega

example : semanaValida [3, 3, 3, 3, 3] = true := by decide

example : semanaValida [3, 3, 3, 3] = false := by decide

end LeyesEcuador.COIP
