import LeyesEcuador.Basico

/-!
# Competencias exclusivas por nivel de gobierno (Constitución, Arts. 261 a 264 y 267)

Autor: Daniel Sánchez

Qué competencias son exclusivas de cada nivel, y las reglas que cruzan dos niveles: el tránsito
cantonal que ejerce la región cede ante el municipal, la vialidad urbana es municipal y no provincial, y la
cooperación internacional aparece en todos los gobiernos descentralizados. Se codifican solo
las competencias que el modelo usa; el resto de cada lista queda citado.
-/

namespace LeyesEcuador.Constitucion

inductive NivelGobierno where
  | central
  | regional
  | provincial
  | municipal
  | parroquial
  deriving Repr, DecidableEq

/-- Art. 261, numeral 1: el Estado central tiene competencias exclusivas sobre "La defensa
nacional, protección interna y orden público". -/
def tieneDefensaNacional : NivelGobierno → Bool
  | .central => true
  | _ => false

/-- Ningún nivel distinto del Estado central tiene la defensa nacional. -/
theorem solo_central_defiende (n : NivelGobierno) (h : tieneDefensaNacional n = true) :
    n = .central := by
  cases n <;> simp_all [tieneDefensaNacional]

/-- Art. 261, numeral 5: las "políticas económica, tributaria, aduanera, arancelaria; fiscal y
monetaria" son del Estado central. -/
def tienePoliticaTributaria : NivelGobierno → Bool
  | .central => true
  | _ => false

/-- Art. 262, numeral 9, Art. 263, numeral 8, Art. 264, numeral 14 y Art. 267, numeral 7: "Gestionar la
cooperación internacional para el cumplimiento de sus competencias" aparece en cada gobierno
descentralizado. El Estado central tiene relaciones internacionales, no esa competencia. -/
def gestionaCooperacion : NivelGobierno → Bool
  | .central => false
  | _ => true

theorem cooperacion_en_todos_los_descentralizados :
    gestionaCooperacion .regional = true ∧ gestionaCooperacion .provincial = true ∧
      gestionaCooperacion .municipal = true ∧ gestionaCooperacion .parroquial = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 262, numeral 3: "Planificar, regular y controlar el tránsito y el transporte regional
y el cantonal en tanto no lo asuman las municipalidades". Solo el tránsito cantonal pasa a la
municipalidad; el regional es siempre de la región. -/
def regionEjerceTransito (cantonal municipalidadLoAsume : Bool) : Bool :=
  !cantonal || !municipalidadLoAsume

theorem transito_cantonal_cede_al_municipal : regionEjerceTransito true true = false := rfl

theorem transito_regional_no_cede (m : Bool) : regionEjerceTransito false m = true := rfl

/-- Art. 263, numeral 2: la vialidad provincial es la que "no incluya las zonas urbanas".
Art. 264, numeral 3: "Planificar, construir y mantener la vialidad urbana" es municipal. -/
def vialProvincial (zonaUrbana : Bool) : Bool := !zonaUrbana

def vialMunicipalUrbana (zonaUrbana : Bool) : Bool := zonaUrbana

/-- Ninguna vía es a la vez provincial y municipal urbana. -/
theorem sin_doble_competencia_vial (u : Bool) :
    (vialProvincial u && vialMunicipalUrbana u) = false := by
  cases u <;> rfl

example : vialProvincial false = true := by decide
example : vialMunicipalUrbana true = true := by decide


/-! ## Arts. 266 y 274 -/

/-- Art. 266: los gobiernos de los distritos metropolitanos autónomos "ejercerán las competencias
que corresponden a los gobiernos cantonales y todas las que sean aplicables de los gobiernos
provinciales y regionales". El Estado central y la parroquia rural quedan fuera (I-250). -/
def distritoEjerceCompetenciasDe : NivelGobierno → Bool
  | .municipal => true
  | .provincial => true
  | .regional => true
  | _ => false

theorem distrito_asume_cantonal_provincial_y_regional :
    distritoEjerceCompetenciasDe .municipal = true ∧ distritoEjerceCompetenciasDe .provincial = true ∧
      distritoEjerceCompetenciasDe .regional = true := ⟨rfl, rfl, rfl⟩

theorem distrito_no_asume_las_del_central (n : NivelGobierno)
    (h : distritoEjerceCompetenciasDe n = true) : n ≠ .central ∧ n ≠ .parroquial := by
  cases n <;> simp_all [distritoEjerceCompetenciasDe]

/-- Art. 274: "Los gobiernos autónomos descentralizados en cuyo territorio se exploten o
industrialicen recursos naturales no renovables tendrán derecho a participar de las rentas que
perciba el Estado por esta actividad". La cuantía la fija la ley y el modelo no la calcula (I-251). -/
def participaEnRentasNoRenovables (seExplotaOIndustrializaEnSuTerritorio : Bool) : Bool :=
  seExplotaOIndustrializaEnSuTerritorio

example : participaEnRentasNoRenovables true = true := by decide
example : participaEnRentasNoRenovables false = false := by decide
end LeyesEcuador.Constitucion
