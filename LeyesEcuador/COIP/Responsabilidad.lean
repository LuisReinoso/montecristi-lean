import LeyesEcuador.COIP.Penas
import LeyesEcuador.Constitucion.Jerarquia
import LeyesEcuador.Constitucion.Garantias
import LeyesEcuador.CodigoTrabajo.Principios

/-!
# Edad penal, responsabilidad atenuada y ley más favorable (COIP, Arts. 5, 6, 16, 26, 31, 35.1, 36 a 38)

Autor: Daniel Sánchez

Quién responde ante el COIP y con qué pena cuando la responsabilidad está disminuida: la edad
penal (Art. 38) y su presunción (Art. 6), el exceso en la legítima defensa y figuras afines
(Art. 31), el error de prohibición (Art. 35.1), el trastorno mental (Art. 36), la embriaguez
(Art. 37) y el delito preterintencional (Art. 26). Cinco de estas reglas bajan la pena al mínimo
del tipo reducido en un tercio, igual que dos atenuantes del Art. 44; aquí se prueba que es la
misma cuenta.

También la favorabilidad (Arts. 5 y 16), que repite el Art. 76, numeral 5, de la Constitución, y
el rango del COIP frente a la Constitución y al Código del Trabajo.
-/

namespace LeyesEcuador.COIP

/-! ## Rango del COIP -/

/-- El COIP es un código orgánico: tiene rango de ley orgánica (I-510). -/
def coip : Constitucion.Norma :=
  { nombre := "Código Orgánico Integral Penal (2014)"
    rango := .leyOrganica }

/-- Si el COIP choca con la Constitución, se aplica la Constitución. -/
theorem constitucion_prevalece_coip :
    Constitucion.prevaleciente Constitucion.constitucion coip = some Constitucion.constitucion :=
  Constitucion.constitucion_prevalece coip (by decide) rfl

/-- Frente al Código del Trabajo, ley ordinaria (I-07), prevalece el COIP. -/
theorem coip_prevalece_codigo_trabajo :
    Constitucion.prevaleciente coip CodigoTrabajo.codigoTrabajo = some coip := by decide

/-! ## Arts. 6 y 38: edad penal -/

/-- Art. 38: "Las personas menores de dieciocho años en conflicto con la ley penal, estarán
sometidas al Código Orgánico de la Niñez y Adolescencia."

Art. 6, numeral 3: "Se verificará la edad de la persona procesada y, en caso de duda, se aplicará
la presunción de minoría de edad hasta que esta sea desvirtuada por parte de la o el fiscal dentro
de la investigación."

`edadAcreditada` es `none` mientras haya duda sobre la edad. Responde ante el COIP quien tenía
dieciocho años cumplidos al cometer la infracción (I-511). -/
def sometidaAlCOIP (edadAcreditada : Option Nat) : Bool :=
  match edadAcreditada with
  | none => false
  | some e => decide (18 ≤ e)

/-- Mientras haya duda sobre la edad, la persona se trata como adolescente. -/
theorem duda_favorece_la_minoria : sometidaAlCOIP none = false := rfl

/-- Nadie menor de dieciocho años queda sometido al COIP. -/
theorem menores_fuera_del_coip {e : Nat} (h : e < 18) : sometidaAlCOIP (some e) = false := by
  simp only [sometidaAlCOIP, decide_eq_false_iff_not]
  omega

example : sometidaAlCOIP (some 18) = true := by decide
example : sometidaAlCOIP (some 17) = false := by decide

/-! ## Arts. 31, 35.1, 36 y 37: el mínimo reducido en un tercio -/

/-- El mínimo del tipo penal reducido en un tercio. -/
def minimoReducido (r : Rango) : Nat := r.min - r.min / 3

/-- Es la misma pena que dan dos atenuantes sin agravantes (Art. 44). -/
theorem minimo_reducido_como_dos_atenuantes (r : Rango) :
    penaSegunCircunstancias r 2 0 = ⟨minimoReducido r, minimoReducido r⟩ := by
  simp [penaSegunCircunstancias, minimoReducido]

/-- El mínimo reducido nunca pasa del mínimo del tipo. -/
theorem minimo_reducido_le (r : Rango) : minimoReducido r ≤ r.min := by
  simp only [minimoReducido]
  omega

/-- Art. 31: "La persona que se exceda de los límites de las causas de exclusión será sancionada
con una pena reducida en un tercio de la mínima prevista en el respectivo tipo penal." -/
def penaPorExceso (r : Rango) : Nat := minimoReducido r

/-- El error de prohibición del Art. 35.1. -/
inductive ErrorDeProhibicion where
  | ninguno
  | vencible
  | invencible
  deriving Repr, DecidableEq

/-- Art. 35.1: "Si el error es invencible no hay responsabilidad penal."

Art. 35.1: "Si el error es vencible se aplica la pena mínima prevista para la infracción,
reducida en un tercio."

`none` significa que no hay responsabilidad penal. -/
def penaConError (r : Rango) : ErrorDeProhibicion → Option Rango
  | .ninguno => some r
  | .vencible => some ⟨minimoReducido r, minimoReducido r⟩
  | .invencible => none

/-- La capacidad de comprender la ilicitud, en el Art. 36. -/
inductive Capacidad where
  | plena
  | disminuida
  | anulada
  deriving Repr, DecidableEq

/-- Art. 36: la persona sin capacidad de comprender la ilicitud por un trastorno mental "no será
penalmente responsable. En estos casos la o el juzgador dictará una medida de seguridad."

Art. 36: con la capacidad disminuida "tendrá responsabilidad penal atenuada en un tercio de la
pena mínima prevista para el tipo penal." Se lee como el mínimo reducido en un tercio (I-512).

`none` significa que no hay pena sino medida de seguridad. -/
def penaPorCapacidad (r : Rango) : Capacidad → Option Rango
  | .plena => some r
  | .disminuida => some ⟨minimoReducido r, minimoReducido r⟩
  | .anulada => none

/-- La embriaguez o intoxicación del Art. 37. -/
inductive Intoxicacion where
  | fortuitaCompleta
  | fortuitaParcial
  | noFortuita
  | premeditada
  deriving Repr, DecidableEq

/-- Art. 37, numeral 1: "Si deriva de caso fortuito y priva del conocimiento al autor en el momento
en que comete el acto, no hay responsabilidad."

Art. 37, numeral 2: "hay responsabilidad atenuada imponiendo el mínimo de la pena prevista en el
tipo penal, reducida en un tercio."

Art. 37, numeral 3: "Si no deriva de caso fortuito, ni excluye, ni atenúa, ni agrava la
responsabilidad."

Art. 37, numeral 4: "Si es premeditada con el fin de cometer la infracción o de preparar una
disculpa, siempre es agravante." La agravante se aplica como en el Art. 44.

El artículo no rige en los delitos de tránsito. -/
def penaPorIntoxicacion (r : Rango) : Intoxicacion → Option Rango
  | .fortuitaCompleta => none
  | .fortuitaParcial => some ⟨minimoReducido r, minimoReducido r⟩
  | .noFortuita => some r
  | .premeditada => some (penaSegunCircunstancias r 0 1)

/-- El error vencible, la capacidad disminuida y la intoxicación fortuita parcial llevan a la
misma pena, y es la del exceso del Art. 31. -/
theorem cuatro_reglas_una_pena (r : Rango) :
    penaConError r .vencible = some ⟨penaPorExceso r, penaPorExceso r⟩ ∧
    penaPorCapacidad r .disminuida = some ⟨penaPorExceso r, penaPorExceso r⟩ ∧
    penaPorIntoxicacion r .fortuitaParcial = some ⟨penaPorExceso r, penaPorExceso r⟩ := by
  simp [penaConError, penaPorCapacidad, penaPorIntoxicacion, penaPorExceso]

/-- Beber o drogarse para delinquir pone la pena por encima del máximo del tipo. -/
theorem premeditada_supera_el_maximo (r : Rango) :
    ∃ q, penaPorIntoxicacion r .premeditada = some q ∧ r.max ≤ q.min :=
  ⟨_, rfl, agravante_supera_el_maximo r 0 1 (Nat.le_refl 1)⟩

/-- El homicidio con capacidad disminuida: 2434 días. -/
example : penaPorCapacidad homicidio .disminuida = some ⟨2434, 2434⟩ := by decide

/-! ## Art. 26: delito preterintencional -/

/-- Art. 26: "Responde por delito preterintencional la persona que realiza una acción u omisión de
la cual se produce un resultado más grave que aquel que quiso causar, y será sancionado con dos
tercios de la pena." -/
def penaPreterintencional (pena : Nat) : Nat := 2 * pena / 3

/-- Es el techo de la tentativa del Art. 39. -/
theorem preterintencional_como_tentativa (p : Nat) :
    penaPreterintencional p = (penaTentativa p).max := rfl

/-! ## Arts. 5 y 16: ley más favorable -/

/-- Art. 5, numeral 2: "Favorabilidad: en caso de conflicto entre dos normas de la misma materia,
que contemplen sanciones diferentes para un mismo hecho, se aplicará la menos rigurosa aun cuando
su promulgación sea posterior a la infracción."

Art. 16, numeral 2: "Se aplicará la ley penal posterior más benigna sin necesidad de petición, de
preferencia sobre la ley penal vigente al tiempo de ser cometida la infracción o dictarse
sentencia."

La sanción se mide en un número; la menos rigurosa es la menor. -/
def sancionFavorable (vigenteAlHecho posterior : Nat) : Nat := min vigenteAlHecho posterior

/-- El Art. 5, numeral 2, es la regla del Art. 76, numeral 5, de la Constitución. -/
theorem favorabilidad_como_art76 (a b : Nat) :
    sancionFavorable a b = Constitucion.sancionAplicable a b := rfl

/-- Art. 5, numeral 7: "al resolver la impugnación de una sanción, no se podrá empeorar la
situación de la persona procesada cuando esta es la única recurrente." -/
def penaTrasRecurso (impuesta nueva : Nat) (unicaRecurrente : Bool) : Nat :=
  if unicaRecurrente then min impuesta nueva else nueva

theorem recurso_no_empeora (impuesta nueva : Nat) :
    penaTrasRecurso impuesta nueva true ≤ impuesta := by
  simp only [penaTrasRecurso, ↓reduceIte]
  omega

end LeyesEcuador.COIP
