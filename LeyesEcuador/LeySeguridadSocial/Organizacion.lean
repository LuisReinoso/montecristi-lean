import LeyesEcuador.Basico

/-!
# Consejo Directivo, directores y comisiones del IESS (Ley de Seguridad Social, Arts. 28, 28.3, 29, 32, 37, 42 y 44)

Autor: Daniel Sánchez

Quórum del Consejo Directivo, períodos y reelección, y años de experiencia que
se exigen a sus miembros, a los directores y a los comisionados.

Las edades mínimas de los Arts. 29 ("mayor de cuarenta") y 37 ("mayor de
treinta") fueron declaradas inconstitucionales por la Corte Constitucional
(Res. 11, R.O.-S. 504, 20-V-2015) y no se formalizan. Los Arts. 32 y 37 siguen el texto que les dio
la ley del R.O.-5S. 136 (1-X-2025), que quitó el período fijo de los directores. El modelo aplica el quórum del Art. 28
(I-820 en `docs/interpretaciones.md`).
-/

namespace LeyesEcuador.LeySeguridadSocial

/-! ## Arts. 28 y 28.3: quórum del Consejo Directivo -/

/-- Art. 28: "El Consejo Directivo del IESS estará integrado por tres
miembros principales". -/
def miembrosDelConsejoDirectivo : Nat := 3

/-- Art. 28, último inciso: "deberá instalar sus sesiones con la presencia de
al menos dos de sus tres vocales miembros". -/
def instalaSegunArt28 (presentes : Nat) : Bool := 2 ≤ presentes

/-- Art. 28.3: "El quorum para la instalación de cada sesión estará
conformado con mínimo 3 de sus miembros." -/
def instalaSegunArt28_3 (presentes : Nat) : Bool := 3 ≤ presentes

/-- Los dos artículos, agregados por la misma ley de 2024, no dicen lo mismo:
con dos vocales presentes el Art. 28 permite instalar la sesión y el
Art. 28.3 no (I-820). -/
theorem quorum_contradictorio : instalaSegunArt28 2 = true ∧ instalaSegunArt28_3 2 = false :=
  ⟨rfl, rfl⟩

/-- Con el Art. 28.3, el quórum es la totalidad del Consejo: basta una
ausencia para que no haya sesión. -/
theorem art_28_3_exige_a_todos (p : Nat) (h : p ≤ miembrosDelConsejoDirectivo) :
    instalaSegunArt28_3 p = decide (p = miembrosDelConsejoDirectivo) := by
  simp only [instalaSegunArt28_3, miembrosDelConsejoDirectivo] at *
  by_cases hp : p = 3 <;> simp [hp] <;> omega

/-- Lo que exige el Art. 28.3 cumple también el Art. 28. -/
theorem art_28_3_mas_estricto {p : Nat} (h : instalaSegunArt28_3 p = true) :
    instalaSegunArt28 p = true := by
  simp only [instalaSegunArt28_3, instalaSegunArt28, decide_eq_true_eq] at *
  omega

/-- La regla que se aplica es la del Art. 28: dos de los tres vocales. Leído
solo, el Art. 28.3 dejaría al Consejo sin sesión con una ausencia (I-820). -/
def instalaSesionDelConsejo (presentes : Nat) : Bool := instalaSegunArt28 presentes

theorem sesion_con_una_ausencia : instalaSesionDelConsejo 2 = true := rfl

/-! ## Períodos y reelección -/

/-- Art. 28: "El periodo de duración será de cuatro años y podrán reelegirse
por una sola vez, de forma consecutiva o no." Si un miembro del Consejo
Directivo que ya ejerció `periodosEjercidos` períodos puede ser elegido otra vez. -/
def puedeSerElegidoOtraVez (periodosEjercidos : Nat) : Bool := periodosEjercidos < 2

/-- Años máximos de un miembro del Consejo Directivo con una sola reelección. -/
def aniosMaximosEnElCargo : Nat := 4 * 2

example : puedeSerElegidoOtraVez 1 = true := by decide
example : puedeSerElegidoOtraVez 2 = false := by decide
example : aniosMaximosEnElCargo = 8 := by decide

/-! ## Arts. 29, 37, 42 y 44: experiencia exigida -/

/-- Los cargos con experiencia mínima. -/
inductive CargoDelIess where
  | miembroDelConsejoDirectivo
  | directorProvincial
  | comisionadoNacionalDeApelaciones
  | comisionadoProvincial
  deriving Repr, DecidableEq

/-- Art. 29: "acreditar experiencia en el desempeño de ellas por un período no
menor de diez (10) años". Art. 37: el Director Provincial acreditará ejercicio
profesional o directivo "en los cinco (5) años anteriores a su nominación".
Art. 42: comisionados nacionales "de reconocida solvencia y quince (15) años de
experiencia profesional". Art. 44: comisionados provinciales "de reconocida
solvencia y diez (10) años de experiencia profesional". -/
def aniosDeExperienciaExigidos : CargoDelIess → Nat
  | .miembroDelConsejoDirectivo => 10
  | .directorProvincial => 5
  | .comisionadoNacionalDeApelaciones => 15
  | .comisionadoProvincial => 10

def cumpleExperiencia (c : CargoDelIess) (anios : Nat) : Bool :=
  aniosDeExperienciaExigidos c ≤ anios

/-- Quien puede ser comisionado nacional puede ser comisionado provincial: la
segunda instancia exige más experiencia que la primera. -/
theorem nacional_exige_mas {a : Nat} (h : cumpleExperiencia .comisionadoNacionalDeApelaciones a = true) :
    cumpleExperiencia .comisionadoProvincial a = true := by
  simp only [cumpleExperiencia, aniosDeExperienciaExigidos] at h ⊢
  have := of_decide_eq_true h
  exact decide_eq_true (by omega)

/-! ## Arts. 28, 32 y 37: quién tiene período fijo -/

/-- Autoridades del IESS que nombran los Arts. 28, 32 y 37. -/
inductive AutoridadDelIess where
  | miembroDelConsejoDirectivo
  | directorGeneral
  | directorProvincial
  deriving Repr, DecidableEq

/-- Años del período de cada cargo. Art. 28: "El periodo de duración será de cuatro años" para los
miembros del Consejo Directivo. Art. 32: "El Director General es funcionario de libre nombramiento y
remoción, designado por el Consejo Directivo". Art. 37: "El Director Provincial es funcionario de
libre nombramiento y remoción en cualquier momento, nombrado por el Director General." Los dos
directores no tienen período. -/
def periodoEnAnios : AutoridadDelIess → Option Nat
  | .miembroDelConsejoDirectivo => some 4
  | .directorGeneral => none
  | .directorProvincial => none

/-- Solo los miembros del Consejo Directivo tienen período fijo. -/
theorem solo_el_consejo_tiene_periodo (a : AutoridadDelIess) :
    (periodoEnAnios a).isSome = true ↔ a = .miembroDelConsejoDirectivo := by
  cases a <;> simp [periodoEnAnios]

end LeyesEcuador.LeySeguridadSocial
