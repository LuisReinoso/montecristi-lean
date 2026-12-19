import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.Territorio

/-!
# Autoridades de los GAD: subrogación, licencias, remoción y representación (COOTAD, Arts. 6, 34 a 94)

Autor: Daniel Sánchez

Cuándo un segundo de a bordo subroga al ejecutivo, cuántos días de licencia
puede conceder el órgano legislativo, con qué votos se remueve a una
autoridad, cuántos presidentes de juntas parroquiales integran el consejo
provincial y con qué votación se adopta una circunscripción territorial
indígena. Los Arts. 39, 62, 71 y 92 tienen artículos agregados por la ley del
9-XII-2026 (R.O.-3S. 425), que no está en la copia de Lexis; aquí se formaliza
solo el texto de esa copia.
-/

namespace LeyesEcuador.COOTAD

open Constitucion

/-! ## Art. 6: recaudación por convenio -/

/-- Art. 6, literal i): "En los casos en que por convenio deba recaudarlos,
los gobiernos autónomos tendrán derecho a beneficiarse hasta con un diez por
ciento de lo recaudado". Si lo que retiene el GAD está dentro del tope. -/
def beneficioPorRecaudacionValido (beneficio recaudado : Centavos) : Bool :=
  beneficio ≤ porcentaje 10 recaudado

example : beneficioPorRecaudacionValido (usd 1000) (usd 10000) = true := by decide
example : beneficioPorRecaudacionValido (usd 1001) (usd 10000) = false := by decide

/-! ## Arts. 34, 47 y 67: remoción y licencias -/

/-- Art. 34, literal f): "Remover, con el voto conforme de las dos terceras
partes de sus integrantes, al gobernador o gobernadora regional y consejeros o
consejeras regionales". Art. 47, literal m): "Remover, con el voto conforme de
las dos terceras partes de sus integrantes, al prefecto o prefecta o al
viceprefecto o viceprefecta provincial". -/
def remocionRegionalOProvincial (votos integrantes : Nat) : Bool := alMenos 2 3 votos integrantes

example : remocionRegionalOProvincial 6 9 = true := by decide
example : remocionRegionalOProvincial 5 9 = false := by decide

/-- Art. 67, literal l): "Remover al presidente o presidenta o vocales del
gobierno autónomo descentralizado parroquial rural que hubiere incurrido en las
causales previstas en la ley con el voto conforme de cuatro de cinco miembros".
-/
def remocionParroquial (votos : Nat) : Bool := 4 ≤ votos

/-- Cuatro de cinco son más de las dos terceras partes de la junta. -/
theorem cuatro_de_cinco_es_mas_que_dos_tercios (v : Nat) (h : remocionParroquial v = true) :
    alMenos 2 3 v 5 = true := by
  simp only [remocionParroquial, alMenos, decide_eq_true_eq] at *
  omega

/-- Art. 34, literal r): "Conceder licencias a los miembros del gobierno
regional, que acumulados, no sobrepasen sesenta días. En el caso de
enfermedades catastróficas o calamidad doméstica debidamente justificada, podrá
prorrogar este plazo". Art. 47, literal s): "Conceder licencias a los miembros
del gobierno provincial, que acumulados, no sobrepasen sesenta días". Art. 67,
literal o): "Conceder licencias a los miembros del gobierno parroquial rural,
que acumulados, no sobrepasen sesenta días". Si una licencia nueva cabe en el
tope, dados los días ya concedidos. -/
def licenciaConcedible (diasYaConcedidos diasSolicitados : Nat)
    (enfermedadCatastroficaOCalamidad : Bool) : Bool :=
  enfermedadCatastroficaOCalamidad || diasYaConcedidos + diasSolicitados ≤ 60

example : licenciaConcedible 45 15 false = true := by decide
example : licenciaConcedible 45 16 false = false := by decide
example : licenciaConcedible 45 16 true = true := by decide

/-! ## Arts. 39, 62, 71 y 92: subrogación del ejecutivo -/

/-- Art. 39, literal a): "Subrogar al gobernador o gobernadora en caso de
ausencia temporal mayor a tres días, durante el tiempo que dure la misma."
Art. 62, literal a): "Subrogar al alcalde o alcaldesa, en caso de ausencia
temporal mayor a tres días y durante el tiempo que dure la misma." Art. 92,
literal a): "Subrogar al alcalde o alcaldesa metropolitano, en caso de
ausencia temporal mayor tres días". Art. 71: "En caso de ausencia temporal
mayor a tres días o definitiva de la presidenta o del presidente de la junta
parroquial rural, será reemplazado por la vicepresidenta o vicepresidente". -/
def haySubrogacion (diasDeAusencia : Nat) (definitiva : Bool) : Bool :=
  definitiva || 3 < diasDeAusencia

example : haySubrogacion 3 false = false := by decide
example : haySubrogacion 4 false = true := by decide

/-- Art. 39, literal a): "La autoridad reemplazante recibirá la remuneración
correspondiente a la primera autoridad del ejecutivo". Art. 62, literal a), y
Art. 92, literal a), dicen lo mismo. Remuneración del segundo mientras subroga.
-/
def remuneracionDelReemplazante (propia delEjecutivo : Nat) (subroga : Bool) : Nat :=
  if subroga then delEjecutivo else propia

/-! ## Arts. 45 y 46: presidentes de juntas en el consejo provincial -/

/-- Art. 45: "a) En las provincias que tengan hasta cien mil habitantes del
área rural, el consejo provincial contará con tres presidentes o presidentas de
las juntas parroquiales rurales; b) En las provincias que tengan de cien mil uno
hasta doscientos mil habitantes del área rural, el consejo provincial contará
con cinco presidentes o presidentas de las juntas parroquiales rurales; y, c) En
las provincias que tengan más de doscientos mil un habitantes del sector rural,
el consejo provincial contará con siete". El literal c) se lee desde 200 001
habitantes (I-732). -/
def presidentesDeJuntasEnElConsejo (habitantesRurales : Nat) : Nat :=
  if habitantesRurales ≤ 100000 then 3
  else if habitantesRurales ≤ 200000 then 5
  else 7

example : presidentesDeJuntasEnElConsejo 100000 = 3 := by decide
example : presidentesDeJuntasEnElConsejo 100001 = 5 := by decide
example : presidentesDeJuntasEnElConsejo 200001 = 7 := by decide

/-- La representación no baja cuando crece la población rural. -/
theorem representacion_monotona (a b : Nat) (h : a ≤ b) :
    presidentesDeJuntasEnElConsejo a ≤ presidentesDeJuntasEnElConsejo b := by
  simp only [presidentesDeJuntasEnElConsejo]
  repeat' split
  all_goals omega

/-- Art. 46: "El Consejo Nacional Electoral, en un plazo máximo de diez días a
partir de la posesión de los integrantes de las juntas parroquiales rurales,
convocará a un colegio electoral". -/
def convocatoriaDelColegioATiempo (diasDesdeLaPosesion : Nat) : Bool := diasDesdeLaPosesion ≤ 10

/-- Art. 46: "en ningún caso un mismo presidente o presidenta podrá integrar el
consejo por dos ocasiones consecutivas, con excepción de las provincias en
donde, por el número de parroquias, no sea posible la alternabilidad". -/
def puedeIntegrarElConsejo (integroElPeriodoAnterior alternabilidadPosible : Bool) : Bool :=
  !integroElPeriodoAnterior || !alternabilidadPosible

example : puedeIntegrarElConsejo true true = false := by decide
example : puedeIntegrarElConsejo true false = true := by decide

/-! ## Art. 61: vicealcalde -/

/-- Art. 61: el vicealcalde es "elegido por la mayoría absoluta del concejo
municipal de entre sus miembros". Es la `mayoriaAbsoluta` de `Asamblea.lean`. -/
def vicealcaldeElegido (votos concejales : Nat) : Bool := mayoriaAbsoluta votos concejales

/-- Art. 61: "El o la concejal electa, durará dos años en sus funciones y
podrá ser reelegida o reelegido." -/
def aniosDelVicealcalde : Nat := 2

example : vicealcaldeElegido 5 9 = true := by decide
example : vicealcaldeElegido 4 9 = false := by decide

/-! ## Art. 94: circunscripciones territoriales indígenas -/

/-- Art. 94: el régimen especial se adopta "luego de una consulta aprobada por
al menos las dos terceras partes de los votos válidos emitidos". -/
def regimenEspecialAprobado (votosSi votosValidos : Nat) : Bool := alMenos 2 3 votosSi votosValidos

/-- El Art. 94 repite la regla del Art. 257 de la Constitución. -/
theorem regimen_especial_es_el_constitucional (s v : Nat) :
    regimenEspecialAprobado s v = aprobaRegimenIndigena s v := rfl

end LeyesEcuador.COOTAD
