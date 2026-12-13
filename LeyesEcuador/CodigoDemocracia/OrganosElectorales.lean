import LeyesEcuador.Constitucion.Elecciones

/-!
# Consejo Nacional Electoral, Tribunal Contencioso Electoral y juntas electorales (Código de la Democracia, Arts. 24, 29, 30, 33, 36, 63, 65, 66, 74 y 88)

Autor: Daniel Sánchez

Cuántos miembros tienen los órganos electorales, cuánto duran y con cuántos
votos deciden. La integración repite los Arts. 218 y 220 de la Constitución; el
quórum y las mayorías son propios del Código.
-/

namespace LeyesEcuador.CodigoDemocracia

open Constitucion

/-! ## Integración -/

/-- Art. 24: el Consejo Nacional Electoral "se integrará por cinco consejeras o
consejeros principales, que ejercerán sus funciones por seis años, y se renovará
parcialmente cada tres años, dos miembros en la primera ocasión, tres en la
segunda, y así sucesivamente". "Existirán cinco consejeras o consejeros
suplentes que se renovarán de igual forma que las y los principales." -/
def consejerosArt24 : Nat := 5

def aniosConsejeroArt24 : Nat := 6

def suplentesCNE : Nat := 5

/-- Los números son los del Art. 218 de la Constitución. -/
theorem art24_es_art218 :
    consejerosArt24 = consejerosCNE ∧ aniosConsejeroArt24 = aniosCNE := ⟨rfl, rfl⟩

/-- Art. 24: "Para ser miembro del Consejo Nacional Electoral se requiere ser
ecuatoriana o ecuatoriano y estar en goce de los derechos políticos." -/
theorem art24_requisitos_art218 (e d : Bool) :
    (e && d) = puedeSerConsejeroCNE e d := rfl

/-- Art. 63: el Tribunal "se conformará con cinco miembros principales que
ejercerán sus funciones por un período de seis años". "Se renovará parcialmente
cada tres años, dos jueces o juezas en la primera ocasión, tres en la segunda, y
así sucesivamente." Art. 74: "existirán cinco juezas o jueces Suplentes". -/
def juecesArt63 : Nat := 5

def suplentesTCE : Nat := 5

theorem art63_es_art220 : juecesArt63 = miembrosTCE := rfl

/-- Cada órgano tiene tantos suplentes como principales. -/
theorem un_suplente_por_principal :
    suplentesCNE = consejerosArt24 ∧ suplentesTCE = juecesArt63 := ⟨rfl, rfl⟩

/-- Art. 24: la presidencia del Consejo dura tres años y sus titulares "podrán
ser reelectos por una sola vez". Art. 65: en el Tribunal "ejercerán sus cargos
por tres años y podrán ser reelectos", sin límite. `veces` cuenta las reelecciones
que ya tuvo. -/
def puedeReelegirsePresidenciaCNE (veces : Nat) : Bool := veces < 1

def puedeReelegirsePresidenciaTCE (_veces : Nat) : Bool := true

/-- Una tercera presidencia seguida cabe en el Tribunal y no en el Consejo. -/
theorem tercer_periodo_solo_en_tce :
    puedeReelegirsePresidenciaCNE 1 = false ∧ puedeReelegirsePresidenciaTCE 1 = true :=
  ⟨rfl, rfl⟩

/-! ## Quórum y votaciones del Consejo y de las juntas -/

/-- Art. 29: "Tanto para instalar las sesiones como para adoptar resoluciones
será necesaria la presencia de un mínimo de tres consejeras o consejeros." Las
resoluciones "se adoptarán con el voto conforme de la mayoría". "En caso de
empate se repetirá por una sola vez la votación y de persistir la igualdad,
decidirá el voto de quien presida la sesión." La mayoría se cuenta sobre los
presentes, que votan todos, y `aFavor` son los votos de la votación repetida
(I-1018). -/
def apruebaCNE (presentes aFavor : Nat) (presideAFavor : Bool) : Bool :=
  3 ≤ presentes && aFavor ≤ presentes
    && (mayoriaAbsoluta aFavor presentes || (aFavor * 2 == presentes && presideAFavor))

/-- Art. 36: en las juntas electorales "El quórum mínimo para sesionar y adoptar
resoluciones será de tres vocales", y "En caso de empate se repetirá la votación
y, de persistir la igualdad, decide el voto de quien preside la sesión". -/
def apruebaJuntaElectoral (presentes aFavor : Nat) (presideAFavor : Bool) : Bool :=
  apruebaCNE presentes aFavor presideAFavor

/-- Con tres presentes, dos consejeros de cinco adoptan una resolución. Con
cuatro, también dos, si uno de ellos preside. -/
example : apruebaCNE 3 2 false = true := by decide
example : apruebaCNE 4 2 true = true := by decide
example : apruebaCNE 4 2 false = false := by decide

/-- Nunca bastan menos de dos votos. -/
theorem cne_al_menos_dos (p a : Nat) (s : Bool) (h : apruebaCNE p a s = true) : 2 ≤ a := by
  simp only [apruebaCNE, mayoriaAbsoluta, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  omega

/-- Art. 30: "Las reconsideraciones necesitan del voto favorable de tres
consejeras y consejeros". "Se prohíbe la reconsideración de lo reconsiderado,
salvo que sea por unanimidad, con la presencia de los cinco consejeros." -/
def apruebaReconsideracion (aFavor : Nat) (yaReconsiderado : Bool) : Bool :=
  if yaReconsiderado then aFavor == 5 else 3 ≤ aFavor

/-- Reconsiderar pide más votos que adoptar la resolución que se reconsidera. -/
example : apruebaCNE 3 2 false = true ∧ apruebaReconsideracion 2 false = false := by decide

/-- Art. 33: cada consejero puede pedir que un tema entre en el orden del día
"con el apoyo de al menos dos consejeros o consejeras". -/
def incluyeEnOrdenDelDia (apoyos : Nat) : Bool := 2 ≤ apoyos

/-! ## Votaciones del Tribunal -/

/-- Art. 66: "El quórum necesario para las sesiones del Pleno es de tres jueces
o juezas. Para la adopción de decisiones o resoluciones de gestión, se requiere
al menos el voto positivo de tres de sus miembros." -/
def apruebaGestionTCE (presentes aFavor : Nat) : Bool := 3 ≤ presentes && 3 ≤ aFavor

/-- Art. 66: el quórum de las decisiones jurisdiccionales "será siempre de cinco
juezas o jueces", y se adoptan "con el voto positivo de al menos tres de las
cinco juezas o jueces que conforman el pleno". -/
def apruebaSentenciaTCE (presentes aFavor : Nat) : Bool := presentes == 5 && 3 ≤ aFavor

/-- El Art. 66 también dice que en empate "decide el voto de quien preside".
Con cinco jueces o menos, un empate deja a lo más dos votos a favor, que no
llegan a los tres exigidos: el voto de quien preside nunca aprueba una
resolución de gestión (I-1019). -/
theorem empate_tce_no_alcanza (p a : Nat) (hp : p ≤ juecesArt63) (he : a * 2 = p) :
    apruebaGestionTCE p a = false := by
  simp only [juecesArt63] at hp
  simp only [apruebaGestionTCE, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Lo que aprueba el Tribunal en gestión lo aprobaría también el Consejo con
los mismos presentes, pero no al revés. -/
theorem tce_mas_exigente_que_cne (p a : Nat) (hp : p ≤ 5) (ha : a ≤ p) (s : Bool)
    (h : apruebaGestionTCE p a = true) : apruebaCNE p a s = true := by
  simp only [apruebaGestionTCE, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [apruebaCNE, mayoriaAbsoluta, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

example : apruebaCNE 3 2 false = true ∧ apruebaGestionTCE 3 2 = false := by decide

/-- Una sentencia aprobada cumple también la regla de gestión. -/
theorem sentencia_cumple_gestion (p a : Nat) (h : apruebaSentenciaTCE p a = true) :
    apruebaGestionTCE p a = true := by
  simp only [apruebaSentenciaTCE, apruebaGestionTCE, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h ⊢
  omega

/-! ## Convocatoria omitida -/

/-- Art. 88: si el Consejo no convoca, la Corte Constitucional se lo requiere;
"Si no se realizare la convocatoria dentro del término de cuarenta y ocho horas
después del requerimiento, la Corte Constitucional hará la convocatoria". -/
def corteConvoca (horasDesdeRequerimiento : Nat) (cneConvoco : Bool) : Bool :=
  !cneConvoco && 48 < horasDesdeRequerimiento

end LeyesEcuador.CodigoDemocracia
