import LeyesEcuador.COIP.Responsabilidad
import LeyesEcuador.COIP.Instruccion

/-!
# Procedimientos abreviado y directo, conciliación y suspensión condicional (COIP, Arts. 630, 635, 636, 640 y 663)

Autor: Daniel Sánchez

Cuándo un caso puede salir del procedimiento ordinario y qué pena admite. Cada artículo trae su
propia lista de delitos excluidos (sexuales, violencia contra la mujer, corrupción, muerte); el
modelo la recibe como un dato ya calificado y fija solo los cortes de pena, de monto y de plazo.

Tres de estas vías usan el corte de cinco años, que es el de los delitos de prisión del Art. 541,
numeral 4. El abreviado llega a diez años y su pena no baja del mínimo del tipo reducido en un
tercio: la misma cuenta que dos atenuantes del Art. 44.
-/

namespace LeyesEcuador.COIP

/-- Una pena de hasta cinco años es exactamente la de un delito de prisión. -/
theorem hasta_cinco_anios_es_prision (d : Nat) :
    decide (d ≤ anios 5) = (claseDelito d == .prision) := by
  unfold claseDelito
  by_cases h : d ≤ anios 5
  · have h' : ¬anios 5 < d := by omega
    simp [h, h']
  · have h' : anios 5 < d := by omega
    simp [h, h']

/-! ## Arts. 635 y 636: procedimiento abreviado -/

/-- Art. 635, numeral 1: "Las infracciones sancionadas con pena máxima privativa de libertad de
hasta diez años, son susceptibles de procedimiento abreviado". `excluido` dice si el delito está
en la lista de excepciones del mismo numeral. -/
def abreviadoProcede (penaMaximaDias : Nat) (excluido : Bool) : Bool :=
  decide (penaMaximaDias ≤ anios 10) && !excluido

/-- Art. 636: "Para el caso de la pena privativa de libertad, la rebaja será de hasta un tercio de
la pena mínima prevista para el tipo penal."

Art. 635, numeral 6: "En ningún caso la pena por aplicar podrá ser superior o más grave a la
sugerida por la o el fiscal." -/
def penaAbreviadaValida (r : Rango) (sugerida impuesta : Nat) : Bool :=
  decide (minimoReducido r ≤ impuesta) && decide (impuesta ≤ sugerida)

/-- La pena más baja del abreviado es la de dos atenuantes del Art. 44. -/
theorem piso_del_abreviado (r : Rango) (s : Nat) (h : minimoReducido r ≤ s) :
    penaAbreviadaValida r s (penaSegunCircunstancias r 2 0).min = true := by
  rw [minimo_reducido_como_dos_atenuantes]
  simp [penaAbreviadaValida, h]

/-- El homicidio (hasta trece años) no admite abreviado; un delito de siete a diez años, sí. -/
example : abreviadoProcede homicidio.max false = false := by decide
example : abreviadoProcede (anios 10) false = true := by decide

/-- En un delito de siete a diez años, el abreviado no puede bajar de 1703 días (unos cuatro años
y ocho meses). -/
example : minimoReducido ⟨anios 7, anios 10⟩ = 1703 := by decide

/-! ## Art. 640: procedimiento directo -/

/-- Art. 640, numeral 2: "Procederá únicamente en los delitos calificados como flagrantes
sancionados con pena máxima privativa de la libertad de hasta cinco años y los delitos contra la
propiedad cuyo monto no exceda de treinta salarios básicos unificados del trabajador en general,
calificados como flagrantes." El monto y el salario básico van en centavos. -/
def directoProcede (flagrante : Bool) (penaMaximaDias : Nat) (contraLaPropiedad : Bool)
    (monto sbu : Nat) (excluido : Bool) : Bool :=
  flagrante && !excluido &&
    (decide (penaMaximaDias ≤ anios 5) || (contraLaPropiedad && decide (monto ≤ 30 * sbu)))

/-- Sin flagrancia no hay procedimiento directo. -/
theorem directo_exige_flagrancia (p : Nat) (c : Bool) (m s : Nat) (e : Bool) :
    directoProcede false p c m s e = false := rfl

/-- Art. 640, numeral 4: la audiencia de juicio directo se fija "en el plazo máximo de veinte
días". Art. 640, numeral 6: la suspensión, por una sola vez, "no podrá exceder de quince días a
partir de la fecha de su inicio." -/
def juicioDirectoATiempo (diasHastaLaAudiencia diasDeSuspension : Nat) : Bool :=
  decide (diasHastaLaAudiencia ≤ 20) && decide (diasDeSuspension ≤ 15)

/-- Un delito flagrante contra la propiedad de US$ 14.000, con salario básico de US$ 482 (tope de
US$ 14.460), puede ir por el directo aunque su pena pase de cinco años. -/
example : directoProcede true (anios 7) true (usd 14000) (usd 482) false = true := by decide

/-! ## Art. 663: conciliación -/

/-- Art. 663, numeral 1: "Delitos sancionados con pena máxima privativa de libertad de hasta cinco
años."

Art. 663, numeral 3: "Delitos contra la propiedad cuyo monto no exceda de treinta salarios básicos
unificados del trabajador en general."

El numeral 2 (tránsito sin muerte ni lesiones graves permanentes) se recibe como dato. -/
def conciliacionProcede (penaMaximaDias : Nat) (transitoSinMuerteNiLesionGrave contraLaPropiedad :
    Bool) (monto sbu : Nat) (excluido : Bool) : Bool :=
  !excluido && (decide (penaMaximaDias ≤ anios 5) || transitoSinMuerteNiLesionGrave ||
    (contraLaPropiedad && decide (monto ≤ 30 * sbu)))

/-- Por la pena, la conciliación cabe justo en los delitos de prisión del Art. 541, numeral 4. -/
theorem conciliacion_en_delitos_de_prision (d : Nat) :
    conciliacionProcede d false false 0 0 false = (claseDelito d == .prision) := by
  rw [← hasta_cinco_anios_es_prision]
  simp [conciliacionProcede]

/-! ## Art. 630: suspensión condicional de la pena -/

/-- Art. 630: la ejecución de la pena puede suspenderse "a petición de parte en la misma audiencia
de juicio o dentro de un plazo de hasta setenta y dos horas desde que se dio la decisión oral".

Art. 630, numeral 1: "Que la pena privativa de libertad prevista para el tipo penal no exceda de
cinco años."

Los numerales 2 y 3 (sin otra sentencia o proceso, antecedentes favorables) y la lista de delitos
excluidos se reciben como datos. -/
def suspensionCondicionalProcede (penaMaximaDias horasDesdeLaDecision : Nat)
    (sinOtraSentenciaNiProceso antecedentesFavorables excluido : Bool) : Bool :=
  decide (penaMaximaDias ≤ anios 5) && decide (horasDesdeLaDecision ≤ 72) &&
    sinOtraSentenciaNiProceso && antecedentesFavorables && !excluido

/-- Si cabe la suspensión condicional, por la pena también habría cabido la conciliación. -/
theorem suspension_implica_conciliacion_por_pena (d h : Nat) (a b e : Bool)
    (hs : suspensionCondicionalProcede d h a b e = true) :
    conciliacionProcede d false false 0 0 false = true := by
  simp only [suspensionCondicionalProcede, Bool.and_eq_true, decide_eq_true_eq] at hs
  simp [conciliacionProcede, hs.1.1.1.1]

/-- La pena que caduca a los seis meses (Art. 541) es la misma que admite suspensión condicional. -/
example : suspensionCondicionalProcede (anios 5) 72 true true false = true := by decide
example : suspensionCondicionalProcede (anios 5) 73 true true false = false := by decide

end LeyesEcuador.COIP
