import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.PropiedadHorizontal.HorizontalExpensas

/-!
# Obras, reglamento y mayorías (Ley de Propiedad Horizontal, Arts. 6, 7, 11 y 12)

Autor: Daniel Sánchez

Art. 7:

> Para realizar esta clase de obras se necesita la aprobación del 75% de los copropietarios.

La ley fija cuatro mayorías: 75 % para obras estructurales y aumentos, 60 % para la fachada, dos
tercios de los copropietarios para el reglamento interno y dos tercios de los asistentes para
gravámenes extraordinarios y mejoras voluntarias. El Art. 18 pide además unanimidad para no usar el
seguro en reconstruir (`HorizontalBienes.lean`). La ley no fija quórum. Lo ponen los Arts. 39 y 42 de
su Reglamento General (Decreto 1229, R.O. 270, 6-IX-1999): más de la mitad de las alícuotas en
primera convocatoria, los presentes en la segunda, y decisiones por más de la mitad de los votos
de los concurrentes. No se formalizan aquí por ser de rango reglamentario.

Lean prueba cómo se ordenan las cuatro mayorías y cuántos votos hacen falta en cada edificio.
-/

namespace LeyesEcuador.PropiedadHorizontal

open Constitucion (alMenos)

/-! ## Contar por personas o por alícuotas -/

/-- Un copropietario y su voto. -/
structure Voto where
  aFavor : Bool
  avaluoMunicipal : Nat
  deriving Repr, DecidableEq

/-- Votos a favor contados por personas. -/
def personasAFavor (votos : List Voto) : Nat := (votos.filter (·.aFavor)).length

/-- Votos a favor contados por el valor de cada unidad. -/
def valorAFavor (votos : List Voto) : Nat :=
  ((votos.filter (·.aFavor)).map (·.avaluoMunicipal)).sum

/-- Reúne la fracción `num / den` contando una persona, un voto. -/
def reunePorPersonas (num den : Nat) (votos : List Voto) : Bool :=
  alMenos num den (personasAFavor votos) votos.length

/-- Reúne la fracción `num / den` contando por alícuotas. -/
def reunePorAlicuotas (num den : Nat) (votos : List Voto) : Bool :=
  alMenos num den (valorAFavor votos) (votos.map (·.avaluoMunicipal)).sum

/-- La ley habla de porcentajes "de los copropietarios" y se cuenta por personas. El Reglamento
General da a cada uno votos según su alícuota (I-3404). El conteo decide: aquí tres dueños de
cuatro aprueban una obra que el dueño del local grande rechaza; por alícuotas, no alcanzan. -/
theorem el_conteo_decide :
    let votos : List Voto := [⟨true, usd 50000⟩, ⟨true, usd 50000⟩, ⟨true, usd 50000⟩,
      ⟨false, usd 150000⟩]
    reunePorPersonas 3 4 votos = true ∧ reunePorAlicuotas 3 4 votos = false := by decide

/-! ## Arts. 6 y 7: uso y obras -/

/-- Art. 6: cada propietario se sirve de los bienes comunes "siempre que los utilice según su
destino ordinario y no perturbe el uso legítimo de los demás". -/
def usoComunPermitido (segunSuDestino perturbaADemas : Bool) : Bool :=
  segunSuDestino && !perturbaADemas

/-- Art. 7: el piso no puede "servir a otros objetos que los establecidos en dicho Reglamento, o a
falta de éste a los que el edificio esté destinado o que deban presumirse de su naturaleza".
`reglamento` dice si el reglamento de copropiedad admite ese uso; `none` es que no hay reglamento.
Además, "No podrá ejecutar acto alguno que comprometa la seguridad, solidez y salubridad del
edificio". Rige también "respecto del arrendatario". -/
def usoDelPisoPermitido (reglamento : Option Bool) (conformeAlDestinoDelEdificio : Bool)
    (comprometeAlEdificio : Bool) : Bool :=
  reglamento.getD conformeAlDestinoDelEdificio && !comprometeAlEdificio

/-- Lo que el reglamento prohíbe no se salva porque el edificio admita ese uso, y lo que permite no
salva un acto que comprometa al edificio. -/
theorem el_reglamento_manda_salvo_seguridad (d c : Bool) (r : Option Bool) :
    usoDelPisoPermitido (some false) d c = false ∧ usoDelPisoPermitido r d true = false := by
  simp [usoDelPisoPermitido]

/-- Clase de obra. -/
inductive Obra where
  | estructuraOAumento
  | fachada (afectaLaEstructura : Bool)
  deriving Repr, DecidableEq

/-- Art. 7: para cambiar la estructura resistente o aumentar la edificación, "la aprobación del
75% de los copropietarios". "Para realizar modificaciones en la fachada, siempre que no implique
cambios o afectación a la estructura, se requerirá de la aprobación del 60% de los
copropietarios." Porcentaje mínimo de cada obra (I-3405). -/
def porcentajeRequerido : Obra → Nat
  | .estructuraOAumento => 75
  | .fachada afecta => if afecta then 75 else 60

/-- Art. 7: "la asamblea de copropietarios deberá conocer un informe técnico de la propuesta de
modificación o aumento antes de pronunciarse". -/
def obraAprobada (o : Obra) (aFavor copropietarios : Nat) (informeTecnico : Bool) : Bool :=
  informeTecnico && alMenos (porcentajeRequerido o) 100 aFavor copropietarios

/-- Art. 7: "para la realización de las obras deberá obtenerse la autorización de la respectiva
Municipalidad". -/
def obraPuedeHacerse (o : Obra) (aFavor copropietarios : Nat)
    (informeTecnico autorizacionMunicipal : Bool) : Bool :=
  obraAprobada o aFavor copropietarios informeTecnico && autorizacionMunicipal

/-- Sin informe o sin autorización municipal, ni la unanimidad basta. -/
theorem unanimidad_no_reemplaza_los_permisos (o : Obra) (n : Nat) (i m : Bool)
    (h : i = false ∨ m = false) : obraPuedeHacerse o n n i m = false := by
  rcases h with rfl | rfl <;> simp [obraPuedeHacerse, obraAprobada]

/-- Quién responde por una obra hecha. -/
inductive Responsable where
  | nadie
  | quienesAutorizaron
  deriving Repr, DecidableEq

/-- Art. 7: "Si se procede sin esa autorización, la responsabilidad recaerá en los condóminos que
hubieren autorizado la reforma." Quien votó en contra no responde. -/
def respondePorLaObra (autorizacionMunicipal votoAFavor : Bool) : Responsable :=
  if !autorizacionMunicipal && votoAFavor then .quienesAutorizaron else .nadie

theorem quien_voto_en_contra_no_responde (m : Bool) : respondePorLaObra m false = .nadie := by
  cases m <;> rfl

/-- Art. 7: el juez puede aplicar al infractor una multa "de dos 85/100 (2,85) dólares de los
Estados Unidos de América a dos cientos ochenta y cinco 06/100 (285,06) dólares de los Estados
Unidos de América, sin perjuicio de las indemnizaciones a que diere lugar". En centavos. -/
def multaAdmisible (multa : Nat) : Bool := decide (285 ≤ multa) && decide (multa ≤ 28506)

example : multaAdmisible 285 = true ∧ multaAdmisible 28506 = true ∧
    multaAdmisible (usd 300) = false := by decide

/-! ## Art. 11: el reglamento interno -/

/-- Art. 11: el reglamento interno se aprueba "por el voto de por lo menos las dos terceras partes
de los copropietarios". -/
def reglamentoAprobado (aFavor copropietarios : Nat) : Bool := alMenos 2 3 aFavor copropietarios

/-- Art. 11: el reglamento debe "ser protocolizado en una notaría del cantón e inscrito en el
Registro de la Propiedad respectivo. Cumplidas estas formalidades, tendrá fuerza obligatoria aún
respecto de terceros adquirentes a cualquier título." -/
def obligaAlComprador (aFavor copropietarios : Nat) (protocolizado inscrito : Bool) : Bool :=
  reglamentoAprobado aFavor copropietarios && protocolizado && inscrito

/-- Aprobado por todos pero sin inscribir, no obliga a quien compra después. -/
example : obligaAlComprador 10 10 true false = false ∧ obligaAlComprador 7 10 true true = true ∧
    obligaAlComprador 6 10 true true = false := by decide

/-! ## Art. 12: gravámenes extraordinarios y mejoras -/

/-- Art. 12: "La imposición de gravámenes extraordinarios, la construcción de mejoras voluntarias
y cualquiera sensible alteración en el goce de los bienes comunes, requerirá el consentimiento de
los dos tercios de los copropietarios asistentes a la respectiva reunión", además de la
autorización municipal que haga falta. -/
def gravamenOMejoraAprobada (aFavor asistentes : Nat) (requiereMunicipio autorizado : Bool) :
    Bool :=
  decide (0 < asistentes) && alMenos 2 3 aFavor asistentes && (!requiereMunicipio || autorizado)

/-- Los dos tercios se cuentan sobre los asistentes: en un edificio de treinta dueños, dos de los
tres que fueron aprueban una cuota extraordinaria para todos. La ley no pide un mínimo de
asistencia. -/
example : gravamenOMejoraAprobada 2 3 false false = true ∧ reglamentoAprobado 2 30 = false := by
  decide

/-- Los votos que aprueban un reglamento también aprueban una mejora, vayan los que vayan. -/
theorem reglamento_alcanza_para_mejoras {v n a : Nat} (hv : 0 < v) (hva : v ≤ a) (han : a ≤ n)
    (h : reglamentoAprobado v n = true) : gravamenOMejoraAprobada v a false false = true := by
  simp only [reglamentoAprobado, gravamenOMejoraAprobada, alMenos, decide_eq_true_eq,
    Bool.and_eq_true, Bool.not_false, Bool.true_or, and_true] at *
  omega

/-! ## Las cuatro mayorías comparadas -/

/-- Las obras estructurales piden más que el reglamento, y el reglamento más que la fachada. -/
theorem orden_de_las_mayorias (v n : Nat) :
    (alMenos 75 100 v n = true → reglamentoAprobado v n = true) ∧
      (reglamentoAprobado v n = true → alMenos 60 100 v n = true) := by
  simp only [reglamentoAprobado, alMenos, decide_eq_true_eq]
  omega

/-- Las tres mayorías son distintas: con diez dueños hacen falta ocho votos para la estructura,
siete para el reglamento y seis para la fachada. -/
example : (alMenos 75 100 7 10 = false ∧ alMenos 75 100 8 10 = true) ∧
    (reglamentoAprobado 6 10 = false ∧ reglamentoAprobado 7 10 = true) ∧
    (alMenos 60 100 5 10 = false ∧ alMenos 60 100 6 10 = true) := by decide

/-- Menor número de votos que reúne la fracción `num / den` de `n`. -/
def votosNecesarios (num den n : Nat) : Nat := (n * num + den - 1) / den

/-- `votosNecesarios` es exacto: con esos votos se aprueba y con uno menos no. -/
theorem votosNecesarios_exacto {den : Nat} (hd : 0 < den) (num v n : Nat) :
    alMenos num den v n = true ↔ votosNecesarios num den n ≤ v := by
  simp only [alMenos, votosNecesarios, decide_eq_true_eq]
  rw [Nat.div_le_iff_le_mul_add_pred hd, Nat.mul_comm den v]
  omega

/-- Con dos dueños, cada uno puede frenar cualquiera de estas decisiones. Con tres, la obra
estructural pide a los tres y las demás a dos. -/
example : [75, 60].map (votosNecesarios · 100 2) = [2, 2] ∧ votosNecesarios 2 3 2 = 2 ∧
    [75, 60].map (votosNecesarios · 100 3) = [3, 2] ∧ votosNecesarios 2 3 3 = 2 := by decide

end LeyesEcuador.PropiedadHorizontal
