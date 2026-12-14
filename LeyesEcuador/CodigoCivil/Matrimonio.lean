import LeyesEcuador.CodigoCivil.Parentesco
import LeyesEcuador.Constitucion.Familia

/-!
# Matrimonio, nulidad y divorcio (Código Civil, Arts. 81, 83, 95, 96, 99, 103, 106, 110, 112, 120 y 124)

Autor: Daniel Sánchez

> Matrimonio es un contrato solemne por el cual dos personas se unen con el fin
> de vivir juntos y auxiliarse mutuamente.

El texto vigente del Art. 81 dice "dos personas": la Corte Constitucional
declaró inconstitucionales "un hombre y una mujer" y "procrear" (Resolución 10,
R.O.-S. 96, 8-VII-2019). El proyecto lee el Art. 67 de la Constitución con el
criterio de la Corte (I-254, decidida), así que el modelo no tiene en cuenta el
sexo de los contrayentes. Lean prueba que el consentimiento que exige el Código
es el mismo que exige `matrimonioArt67`, para cualquier pareja.

Los plazos se cuentan en meses completos (Art. 33). Las demás solemnidades
(Arts. 100 a 102) y los efectos (Arts. 91 a 94, 136 a 139) no se calculan.
-/

namespace LeyesEcuador.CodigoCivil

open Constitucion

/-! ## Arts. 81, 83 y 96: contrayentes -/

/-- Lo que el modelo sabe de cada contrayente. No hay campo para el sexo
(I-254). -/
structure Contrayente where
  edad : Nat
  /-- Art. 96: error en la identidad, discapacidad intelectual que priva del
  uso de la razón, matrimonio servil o amenazas graves. -/
  vicioDelConsentimiento : Bool := false
  deriving Repr

/-- Art. 96: "Es igualmente causa de nulidad del matrimonio la falta de libre y
espontáneo consentimiento por parte de alguno o de ambos contrayentes". -/
def consientenLibremente (a b : Contrayente) : Bool :=
  !a.vicioDelConsentimiento && !b.vicioDelConsentimiento

/-- Art. 83: "Las personas que no hubieren cumplido dieciocho años no podrán
casarse." -/
def puedeCasarsePorEdad (edad : Nat) : Bool := decide (18 ≤ edad)

/-- La edad para casarse es la mayoría de edad del Art. 21. -/
theorem edad_para_casarse_es_mayoria (e : Nat) : puedeCasarsePorEdad e = esMayorDeEdad e := rfl

/-- Constitución, Art. 67, con la lectura adoptada: el consentimiento que exige
el Código Civil es exactamente el de `matrimonioArt67`, sea cual sea el sexo de
la pareja. -/
theorem consentimiento_conforme_art67 (a b : Contrayente) (mismoSexo : Bool) :
    consientenLibremente a b =
      matrimonioArt67 ⟨mismoSexo, !a.vicioDelConsentimiento, !b.vicioDelConsentimiento⟩ := by
  cases ha : a.vicioDelConsentimiento <;> cases hb : b.vicioDelConsentimiento <;>
    simp [consientenLibremente, ha, hb, matrimonioArt67, lecturaAdoptadaArt67,
      cumpleCondicionesArt67]

/-! ## Arts. 95 y 99: nulidad -/

/-- Hechos que el Art. 95 toma en cuenta, además de la edad. -/
structure Impedimentos where
  /-- Numeral 1: el cónyuge sobreviviente con el autor o cómplice del homicidio
  del otro cónyuge. -/
  conAutorDelHomicidioDelConyuge : Bool := false
  /-- Numeral 3: vínculo matrimonial no disuelto. -/
  vinculoNoDisuelto : Bool := false
  /-- Numeral 4: discapacidad intelectual que afecta el consentimiento. -/
  discapacidadQueAfectaConsentimiento : Bool := false
  /-- Numerales 5 y 6: parentesco de consanguinidad entre los contrayentes. -/
  consanguinidad : Option Consanguinidad := none

/-- Art. 95, numeral 5: "Los parientes por consanguinidad en línea recta."
Numeral 6: "Los parientes colaterales en segundo grado civil de
consanguinidad." Numerales del Art. 95 que se cumplen. -/
def causalesArt95 (a b : Contrayente) (i : Impedimentos) : List Nat :=
  let edad := if a.edad < 18 || b.edad < 18 then [2] else []
  let parentesco := match i.consanguinidad with
    | some c => if c.linea = .recta then [5]
      else if c.grado = 2 then [6] else []
    | none => []
  (if i.conAutorDelHomicidioDelConyuge then [1] else []) ++ edad ++
    (if i.vinculoNoDisuelto then [3] else []) ++
    (if i.discapacidadQueAfectaConsentimiento then [4] else []) ++ parentesco

/-- Hermanos (carnales o medios): nulo por el numeral 6. Primos: no hay
impedimento. -/
example : causalesArt95 ⟨30, false⟩ ⟨28, false⟩ { consanguinidad := some hermanos } = [6] := by
  decide

example : causalesArt95 ⟨30, false⟩ ⟨28, false⟩ { consanguinidad := some primosHermanos } = [] := by
  decide

/-- Un tío y su sobrina pueden casarse: el tercer grado no es impedimento. -/
example : causalesArt95 ⟨45, false⟩ ⟨25, false⟩ { consanguinidad := some tioYSobrino } = [] := by
  decide

example : causalesArt95 ⟨17, false⟩ ⟨20, false⟩ {} = [2] := by decide

/-- Si alguno de los dos no cumplió dieciocho años, el matrimonio es nulo por
el numeral 2: el Art. 95 sanciona lo que prohíbe el Art. 83. -/
theorem menor_de_edad_nulo (a b : Contrayente) (i : Impedimentos)
    (h : puedeCasarsePorEdad a.edad = false ∨ puedeCasarsePorEdad b.edad = false) :
    2 ∈ causalesArt95 a b i := by
  have : (a.edad < 18 || b.edad < 18) = true := by
    simp only [puedeCasarsePorEdad, decide_eq_false_iff_not] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  simp [causalesArt95, this]

/-- Causa de nulidad que se demanda. -/
inductive CausaDeNulidad where
  /-- Un numeral del Art. 95. -/
  | impedimento (numeral : Nat)
  /-- Un vicio del consentimiento del Art. 96. -/
  | vicio
  /-- Defecto esencial de forma. -/
  | forma
  deriving Repr, DecidableEq

/-- Art. 99: "Como excepción, la acción de nulidad no prescribe en los casos
de los ordinales 1., 3., 5. y 6. del artículo 95." -/
def imprescriptible : CausaDeNulidad → Bool
  | .impedimento n => n == 1 || n == 3 || n == 5 || n == 6
  | _ => false

/-- Art. 99: "La acción de nulidad del matrimonio prescribe en el plazo de dos
años contados desde la fecha de la celebración, del momento en que se tuvo
conocimiento de la causal invocada o que pueda ejercerse la acción."
"Disuelto el matrimonio por cualquier causa no podrá iniciarse la acción de
nulidad." Los meses se cuentan desde el hecho que corresponda a la causa. -/
def puedeDemandarseLaNulidad (c : CausaDeNulidad) (meses : Nat) (disuelto : Bool) : Bool :=
  !disuelto && (imprescriptible c || decide (meses < 24))

/-- Cuarenta años después, la nulidad entre hermanos todavía puede demandarse;
la de quien se casó a los diecisiete, no. -/
example : puedeDemandarseLaNulidad (.impedimento 6) 480 false = true := by decide
example : puedeDemandarseLaNulidad (.impedimento 2) 480 false = false := by decide
example : puedeDemandarseLaNulidad .vicio 23 false = true := by decide

/-- Disuelto el matrimonio, ninguna nulidad puede demandarse. -/
theorem disuelto_sin_nulidad (c : CausaDeNulidad) (m : Nat) :
    puedeDemandarseLaNulidad c m true = false := rfl

/-! ## Art. 103: testigos -/

/-- Art. 103: "Cualquier persona mayor de dieciocho años podrá ser testigo del
matrimonio, salvo que". Las dos excepciones llegan como dato. "Mayor de
dieciocho años" se lee como mayor de edad (I-1508). -/
def puedeSerTestigo (edad : Nat) (excepcion : Bool) : Bool :=
  esMayorDeEdad edad && !excepcion

example : puedeSerTestigo 18 false = true ∧ puedeSerTestigo 17 false = false := by decide

/-! ## Arts. 106 y 120: nuevo matrimonio después del divorcio -/

/-- Art. 106: "no podrá contraer matrimonio, dentro del año siguiente a la
fecha en que se ejecutorió la sentencia, quien fue actor en el juicio de
divorcio, si el fallo se produjo en rebeldía del cónyuge demandado." "Estas
prohibiciones no se extienden al caso en que el nuevo matrimonio se efectúa con
el último cónyuge." -/
def prohibidoPorArt106 (mesesDesdeEjecutoria : Nat) (actorConFalloEnRebeldia conElUltimoConyuge : Bool) :
    Bool :=
  actorConFalloEnRebeldia && decide (mesesDesdeEjecutoria < 12) && !conElUltimoConyuge

/-- Art. 120: la acción de nulidad de la sentencia de divorcio cabe "dentro del
año inmediato posterior, contado desde la media noche del día en que la
sentencia quedó ejecutoriada, tiempo dentro del cual, ninguno de los cónyuges
podrá contraer segundas o ulteriores nupcias." Se aplica a todo divorcio
contencioso (I-1509). -/
def prohibidoPorArt120 (mesesDesdeEjecutoria : Nat) (divorcioContencioso : Bool) : Bool :=
  divorcioContencioso && decide (mesesDesdeEjecutoria < 12)

/-- Un fallo en rebeldía es de un divorcio contencioso: la prohibición del Art.
106 queda dentro de la del Art. 120, que además no exceptúa al último
cónyuge. -/
theorem art106_dentro_de_art120 (m : Nat) (u : Bool)
    (h : prohibidoPorArt106 m true u = true) : prohibidoPorArt120 m true = true := by
  simp only [prohibidoPorArt106, prohibidoPorArt120, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq] at h ⊢
  exact h.1

example : prohibidoPorArt106 6 true true = false ∧ prohibidoPorArt120 6 true = true := by decide

/-! ## Arts. 110 y 124: causales de divorcio y su prescripción -/

/-- Art. 110, numeral 7: "La condena ejecutoriada a pena privativa de la
libertad mayor a diez años." Pena en meses. -/
def causalCondena (mesesDePena : Nat) : Bool := decide (120 < mesesDePena)

/-- Art. 110, numeral 9: "El abandono injustificado de cualquiera de los
cónyuges por más de seis meses ininterrumpidos." Meses completos de abandono;
seis meses y un día cuentan como más de seis meses si el abandono se mide en
días (I-1510). -/
def causalAbandono (diasDeAbandonoIninterrumpido diasDeSeisMeses : Nat) : Bool :=
  decide (diasDeSeisMeses < diasDeAbandonoIninterrumpido)

example : causalCondena 120 = false ∧ causalCondena 121 = true := by decide

/-- Seis meses desde el 1 de enero de 2026 vencen el 1 de julio (Art. 33): 181
días. Con 182 días de abandono hay causal. -/
example : causalAbandono 182 (diasEntre ⟨2026, 1, 1⟩ (finPlazoMeses ⟨2026, 1, 1⟩ 6)) = true ∧
    causalAbandono 181 (diasEntre ⟨2026, 1, 1⟩ (finPlazoMeses ⟨2026, 1, 1⟩ 6)) = false := by
  decide

/-- Desde cuándo corre el año del Art. 124. -/
inductive OrigenDelPlazo where
  | conocimiento
  | hecho
  | ejecutoria
  deriving Repr, DecidableEq

/-- Art. 124: "La acción de divorcio por las causales previstas en el artículo
110 prescribe en el plazo de un año". "En las causales uno, cinco y seis,
contado desde que el cónyuge perjudicado tuvo conocimiento de la causa de que se
trate." "En las causales dos, tres y cuatro, contado desde que se realizó el
hecho." "En la causal siete, contado desde que se ejecutorió la sentencia
respectiva." Las causales 8 y 9 no tienen origen (I-1511). -/
def origenDelPlazo : Nat → Option OrigenDelPlazo
  | 1 | 5 | 6 => some .conocimiento
  | 2 | 3 | 4 => some .hecho
  | 7 => some .ejecutoria
  | _ => none

/-- La acción ya prescribió: pasaron doce meses desde el origen que
corresponde a la causal. -/
def accionDeDivorcioPrescrita (causal mesesDesdeElOrigen : Nat) : Bool :=
  (origenDelPlazo causal).isSome && decide (12 ≤ mesesDesdeElOrigen)

/-- La ebriedad consuetudinaria (8) y el abandono (9) son estados que duran:
el Art. 124 no les fija plazo, y la acción no prescribe por este artículo. -/
theorem ebriedad_y_abandono_no_prescriben (m : Nat) :
    accionDeDivorcioPrescrita 8 m = false ∧ accionDeDivorcioPrescrita 9 m = false := by
  simp [accionDeDivorcioPrescrita, origenDelPlazo]

example : accionDeDivorcioPrescrita 1 11 = false ∧ accionDeDivorcioPrescrita 1 12 = true := by
  decide

/-! ## Art. 112: la quinta parte de los bienes -/

/-- Art. 112: "En todo divorcio el cónyuge que carece de lo necesario para su
congrua sustentación tiene derecho a que se le entregue la quinta parte de los
bienes del otro, salvo que sea el causante del divorcio." "Si tuviere bienes
pero no de tanto valor como esa quinta parte, sólo tendrá derecho al
complemento." Si carece de lo necesario llega como dato; la quinta parte se
redondea hacia abajo (I-01). -/
def quintaParteDelArt112 (bienesDelOtro bienesPropios : Nat) (careceDeLoNecesario causante : Bool) :
    Nat :=
  if careceDeLoNecesario && !causante then bienesDelOtro / 5 - bienesPropios else 0

/-- Nunca se entrega más de la quinta parte. -/
theorem quinta_parte_tope (o p : Nat) (c k : Bool) : quintaParteDelArt112 o p c k ≤ o / 5 := by
  simp only [quintaParteDelArt112]
  split <;> omega

/-- Con el complemento, el cónyuge llega a la quinta parte. -/
theorem complemento_completa (o p : Nat) (h : p ≤ o / 5) :
    p + quintaParteDelArt112 o p true false = o / 5 := by
  simp [quintaParteDelArt112]
  omega

/-- El causante del divorcio no recibe nada. -/
theorem causante_no_recibe (o p : Nat) (c : Bool) : quintaParteDelArt112 o p c true = 0 := by
  simp [quintaParteDelArt112]

/-- Bienes del otro por US$ 100.000 y propios por US$ 5.000: el complemento es
de US$ 15.000. -/
example : quintaParteDelArt112 (usd 100000) (usd 5000) true false = usd 15000 := by decide

end LeyesEcuador.CodigoCivil
