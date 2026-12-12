import LeyesEcuador.Basico

/-!
# Familia (Constitución, Arts. 67 y 68)

Autor: Daniel Sánchez

Matrimonio según el Art. 67, leído con el criterio de la Corte Constitucional (I-254), y
adopción según el Art. 68.
La duración mínima de la unión de hecho la fija la ley y no se codifica aquí (I-47).
-/

namespace LeyesEcuador.Constitucion

/-- Art. 68: "La adopción corresponderá sólo a parejas de distinto sexo." -/
def puedeAdoptarPareja (mismoSexo : Bool) : Bool := !mismoSexo

theorem pareja_del_mismo_sexo_no_adopta : puedeAdoptarPareja true = false := rfl

example : puedeAdoptarPareja false = true := by decide


/-! ## Art. 67: matrimonio -/

/-- Art. 67: "El matrimonio es la unión entre hombre y mujer, se fundará en el libre
consentimiento de las personas contrayentes". Solo la mención expresa del texto (I-254). -/
def matrimonioSegunTexto (esUnionDeHombreYMujer libreConsentimiento : Bool) : Bool :=
  esUnionDeHombreYMujer && libreConsentimiento

theorem sin_consentimiento_no_hay_matrimonio (u : Bool) : matrimonioSegunTexto u false = false := by
  cases u <;> rfl

inductive LecturaArt67 where
  | mencionExpresa
  | corteConstitucional
  deriving Repr, DecidableEq

structure ParejaArt67 where
  mismoSexo : Bool
  consentimientoLibreA : Bool
  consentimientoLibreB : Bool

/-- Art. 67. Se comparan la mención expresa y el alcance reconocido por la Corte
en las sentencias 10-18-CN/19 y 11-18-CN/19 (I-254). Quedar fuera de la mención
expresa no equivale a una prohibición. Solo se evalúan la composición de la pareja
y el consentimiento libre de ambos, sin decidir la validez del matrimonio. -/
def cumpleCondicionesArt67 (lectura : LecturaArt67) (p : ParejaArt67) : Bool :=
  let ambos := p.consentimientoLibreA && p.consentimientoLibreB
  match lectura with
  | .mencionExpresa => matrimonioSegunTexto (!p.mismoSexo) ambos
  | .corteConstitucional => ambos

theorem art67_exige_ambos_consentimientos (l : LecturaArt67) (p : ParejaArt67)
    (h : cumpleCondicionesArt67 l p = true) :
    p.consentimientoLibreA = true ∧ p.consentimientoLibreB = true := by
  cases l <;> simp [cumpleCondicionesArt67, matrimonioSegunTexto] at h
  · exact h.2
  · exact h

theorem art67_corte_independiente_del_sexo (p : ParejaArt67) (s : Bool) :
    cumpleCondicionesArt67 .corteConstitucional { p with mismoSexo := s } =
      cumpleCondicionesArt67 .corteConstitucional p := rfl

theorem art67_mencion_implica_criterio_corte (p : ParejaArt67)
    (h : cumpleCondicionesArt67 .mencionExpresa p = true) :
    cumpleCondicionesArt67 .corteConstitucional p = true := by
  simpa [cumpleCondicionesArt67] using art67_exige_ambos_consentimientos _ p h

theorem art67_lecturas_difieren_iff (p : ParejaArt67) :
    cumpleCondicionesArt67 .mencionExpresa p ≠ cumpleCondicionesArt67 .corteConstitucional p ↔
      p.mismoSexo = true ∧ p.consentimientoLibreA = true ∧ p.consentimientoLibreB = true := by
  rcases p with ⟨s, a, b⟩
  cases s <;> cases a <;> cases b <;> decide

/-- Lectura que adopta el proyecto para el Art. 67: el criterio de la Corte
Constitucional (I-254, decidida). -/
def lecturaAdoptadaArt67 : LecturaArt67 := .corteConstitucional

/-- Art. 67 según la lectura adoptada (I-254). -/
def matrimonioArt67 (p : ParejaArt67) : Bool :=
  cumpleCondicionesArt67 lecturaAdoptadaArt67 p

/-- Con la lectura adoptada, el matrimonio depende solo del libre consentimiento
de las dos personas, no del sexo de la pareja. -/
theorem matrimonioArt67_iff (p : ParejaArt67) :
    matrimonioArt67 p = true ↔
      p.consentimientoLibreA = true ∧ p.consentimientoLibreB = true := by
  rcases p with ⟨s, a, b⟩
  cases a <;> cases b <;> simp [matrimonioArt67, lecturaAdoptadaArt67, cumpleCondicionesArt67]

theorem matrimonioArt67_sin_distincion_de_sexo (p : ParejaArt67) (s : Bool) :
    matrimonioArt67 { p with mismoSexo := s } = matrimonioArt67 p := rfl

example : matrimonioArt67 ⟨true, true, true⟩ = true := by decide
example : matrimonioArt67 ⟨false, true, false⟩ = false := by decide

example : cumpleCondicionesArt67 .mencionExpresa ⟨true, true, true⟩ = false := by decide
example : cumpleCondicionesArt67 .corteConstitucional ⟨true, true, true⟩ = true := by decide
example : cumpleCondicionesArt67 .mencionExpresa ⟨false, true, true⟩ = true := by decide
example : cumpleCondicionesArt67 .corteConstitucional ⟨false, true, true⟩ = true := by decide
example : cumpleCondicionesArt67 .corteConstitucional ⟨true, false, true⟩ = false := by decide
example : cumpleCondicionesArt67 .corteConstitucional ⟨false, true, false⟩ = false := by decide

end LeyesEcuador.Constitucion
