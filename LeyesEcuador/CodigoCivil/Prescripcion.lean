import LeyesEcuador.CodigoCivil.Plazos
import LeyesEcuador.CodigoTrabajo.Prescripcion

/-!
# Prescripción adquisitiva y extintiva (Código Civil, Arts. 2403, 2408, 2409, 2411, 2412, 2414, 2415, 2420, 2421, 2422 y 2423)

Autor: Daniel Sánchez

> El tiempo necesario en la prescripción ordinaria es de tres años para los
> bienes muebles, y de cinco, para los raíces.

El tiempo se cuenta en meses completos según el Art. 33 (I-1505). La
suspensión se modela como meses que no cuentan, igual que en el Código del
Trabajo (I-234). Los Arts. 2392 a 2407 definen la prescripción, la posesión y
la interrupción natural sin plazos que calcular, salvo los tres años del Art.
2403.

Lean prueba que la acción ejecutiva y la ordinaria se extinguen a los mismos
diez años (Art. 2415), que la prescripción extraordinaria no depende de la
suspensión y que los honorarios profesionales prescriben en el mismo plazo que
las acciones del Código del Trabajo.
-/

namespace LeyesEcuador.CodigoCivil

/-! ## Art. 2403: interrupción civil -/

/-- Art. 2403: "Interrupción civil es todo recurso judicial intentado por el
que se pretende verdadero dueño de la cosa, contra el poseedor." No la hay
"Si la citación de la demanda no ha sido hecha en forma legal", "Si el
recurrente desistió expresamente de la demanda o cesó en la persecución por más
de tres años" ni "Si el demandado obtuvo sentencia de absolución." -/
def interrumpeCivilmente (citacionLegal desistio : Bool) (mesesSinPersecucion : Nat)
    (absuelto : Bool) : Bool :=
  citacionLegal && !desistio && decide (mesesSinPersecucion ≤ 36) && !absuelto

example : interrumpeCivilmente true false 36 false = true := by decide
example : interrumpeCivilmente true false 37 false = false := by decide

/-! ## Arts. 2408, 2409, 2411 y 2412: prescripción adquisitiva -/

/-- Qué se quiere ganar por prescripción. -/
inductive Prescripcion where
  | ordinariaMueble
  | ordinariaRaiz
  | extraordinaria
  /-- Art. 2412, numeral 1: "El derecho de herencia se adquiere por la
  prescripción extraordinaria de quince años". -/
  | herencia
  deriving Repr, DecidableEq

/-- Art. 2408: tres años para muebles y cinco para raíces. Art. 2411: "El
tiempo necesario para adquirir por esta especie de prescripción es de quince
años, contra toda persona". Meses. -/
def mesesNecesarios : Prescripcion → Nat
  | .ordinariaMueble => 36
  | .ordinariaRaiz => 60
  | .extraordinaria => 180
  | .herencia => 180

/-- Art. 2409: "La prescripción ordinaria puede suspenderse, sin extinguirse."
Art. 2411: la extraordinaria "no se suspende a favor de las enumeradas en el
Art. 2409." -/
def admiteSuspension : Prescripcion → Bool
  | .ordinariaMueble | .ordinariaRaiz => true
  | _ => false

/-- Art. 2408: "Cada dos días se cuenta entre ausentes por uno solo, para el
cómputo de los años." Meses que cuentan: los de presencia enteros y la mitad de
los de ausencia, redondeada hacia abajo (I-1513). Los ausentes son "los que
residen en nación extranjera". -/
def mesesComputados (mesesPresente mesesAusente : Nat) : Nat :=
  mesesPresente + mesesAusente / 2

/-- Art. 2409: "cesando la causa de la suspensión, se le cuenta al poseedor el
tiempo anterior a ella, si hubo alguno." ¿Se ganó la cosa? Los meses
suspendidos solo se descuentan si la prescripción admite suspensión. La cuenta entre
ausentes del Art. 2408 es solo de la ordinaria; la extraordinaria corre "contra toda
persona" (Art. 2411). -/
def prescripcionGanada (p : Prescripcion) (mesesPresente mesesAusente suspendidos : Nat) : Bool :=
  let suspension := if admiteSuspension p then suspendidos else 0
  let corridos := if admiteSuspension p then mesesComputados mesesPresente mesesAusente
    else mesesPresente + mesesAusente
  decide (mesesNecesarios p + suspension ≤ corridos)

/-- La extraordinaria no depende de la suspensión. -/
theorem extraordinaria_sin_suspension (pr a s s' : Nat) :
    prescripcionGanada .extraordinaria pr a s = prescripcionGanada .extraordinaria pr a s' := rfl

/-- Quince años bastan para cualquier prescripción adquisitiva, si no hubo
suspensión. -/
theorem quince_anios_bastan (p : Prescripcion) {m : Nat} (h : 180 ≤ m) :
    prescripcionGanada p m 0 0 = true := by
  cases p <;> simp [prescripcionGanada, mesesNecesarios, mesesComputados, admiteSuspension] <;>
    omega

/-- Un inmueble poseído cinco años: se gana por prescripción ordinaria. Si el
dueño vivió esos cinco años en el extranjero, cuentan como dos años y medio. -/
example : prescripcionGanada .ordinariaRaiz 60 0 0 = true := by decide
example : prescripcionGanada .ordinariaRaiz 0 60 0 = false := by decide
example : prescripcionGanada .ordinariaRaiz 0 120 0 = true := by decide
example : prescripcionGanada .extraordinaria 0 180 0 = true := by decide

/-- Un año de suspensión por la minoría de edad del dueño alarga la ordinaria,
no la extraordinaria. -/
example : prescripcionGanada .ordinariaRaiz 60 0 12 = false := by decide

/-! ## Arts. 2414, 2415 y 2420: prescripción extintiva -/

/-- En qué estado está una acción según el Art. 2415. -/
inductive EstadoDeLaAccion where
  | ejecutiva
  | ordinaria
  | prescrita
  deriving Repr, DecidableEq

/-- Art. 2415: "Este tiempo es, en general, de cinco años para las acciones
ejecutivas y de diez para las ordinarias." "La acción ejecutiva se convierte en
ordinaria por el lapso de cinco años; y convertida en ordinaria, durará
solamente otros cinco." Art. 2414: "Se cuenta este tiempo desde que la
obligación se haya hecho exigible." -/
def estadoDeLaAccion (ejecutiva : Bool) (mesesDesdeExigible : Nat) : EstadoDeLaAccion :=
  if 120 ≤ mesesDesdeExigible then .prescrita
  else if ejecutiva && mesesDesdeExigible < 60 then .ejecutiva
  else .ordinaria

/-- La acción ejecutiva y la ordinaria se extinguen a los mismos diez años. -/
theorem ejecutiva_y_ordinaria_prescriben_juntas (m : Nat) :
    (estadoDeLaAccion true m == .prescrita) = (estadoDeLaAccion false m == .prescrita) := by
  simp only [estadoDeLaAccion]
  by_cases h : 120 ≤ m
  · simp [h]
  · simp only [h, ↓reduceIte]
    split <;> rfl

example : estadoDeLaAccion true 59 = .ejecutiva ∧ estadoDeLaAccion true 60 = .ordinaria ∧
    estadoDeLaAccion true 120 = .prescrita := by decide

/-- Art. 2420: "La prescripción que extingue las obligaciones se suspende en
favor de las personas designadas en el numeral 1o. del Art. 2409."
"Transcurridos quince años, no se tomarán en cuenta las suspensiones a que se
refiere el inciso precedente." -/
def obligacionPrescrita (plazo transcurridos suspendidos : Nat) : Bool :=
  decide (180 ≤ transcurridos) || decide (plazo ≤ transcurridos - suspendidos)

/-- La suspensión nunca alarga la prescripción más allá de quince años. -/
theorem quince_anios_tope (plazo s : Nat) {t : Nat} (h : 180 ≤ t) :
    obligacionPrescrita plazo t s = true := by
  simp [obligacionPrescrita, h]

/-- El Código del Trabajo pone el tope de la suspensión en cinco años (Art. 637);
el Código Civil, en quince. -/
theorem tope_laboral_menor_que_civil : CodigoTrabajo.mesesTopeDeSuspension < 180 := by decide

/-! ## Arts. 2421, 2422 y 2423: prescripciones de corto tiempo -/

/-- Las acciones de corto tiempo. -/
inductive CortoTiempo where
  /-- Art. 2421: "Prescriben en tres años los honorarios de abogados,
  procuradores; los de médicos y cirujanos". -/
  | honorarios
  /-- Art. 2422: "Prescriben en dos años: la acción de los mercaderes,
  proveedores y artesanos, por el precio de los artículos que despachan al
  menudeo." -/
  | menudeo
  /-- Art. 2422: "La de toda clase de personas, por el precio de servicios que
  se prestan periódica o accidentalmente". -/
  | servicios
  deriving Repr, DecidableEq

/-- Meses de cada prescripción de corto tiempo. -/
def mesesCortoTiempo : CortoTiempo → Nat
  | .honorarios => 36
  | .menudeo | .servicios => 24

/-- Art. 2423: estas prescripciones "corren contra toda clase de personas, y no
admiten suspensión alguna." Se interrumpen "Desde que hay pagaré u obligación
escrita o concesión de plazo por el acreedor" o "Desde que hay requerimiento."
"En ambos casos sucede a la prescripción de corto tiempo la del Art. 2415."
Con interrupción, los meses se cuentan desde ella (I-1514). -/
def cortoTiempoPrescrita (c : CortoTiempo) (meses : Nat) (interrumpida ejecutiva : Bool) : Bool :=
  if interrumpida then estadoDeLaAccion ejecutiva meses == .prescrita
  else decide (mesesCortoTiempo c ≤ meses)

/-- La interrupción nunca acorta el plazo: después de ella se aplican los
diez años del Art. 2415. -/
theorem interrupcion_alarga (c : CortoTiempo) (m : Nat) (e : Bool)
    (h : cortoTiempoPrescrita c m true e = true) : cortoTiempoPrescrita c m false e = true := by
  simp only [cortoTiempoPrescrita, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at h ⊢
  have : 120 ≤ m := by
    simp only [estadoDeLaAccion] at h
    by_cases h' : 120 ≤ m
    · exact h'
    · simp only [h', ↓reduceIte] at h
      split at h <;> simp at h
  cases c <;> simp [mesesCortoTiempo] <;> omega

/-- Los honorarios de una profesión liberal prescriben en el mismo plazo que
las acciones del Código del Trabajo (Art. 635), al que el Art. 2421 remite
cuando el servicio es laboral. -/
theorem honorarios_como_laborales :
    mesesCortoTiempo .honorarios = CodigoTrabajo.mesesPrescripcionGeneral := rfl

/-- Un servicio laboral no prescribe a los dos años del Art. 2422, que lo
excluye: le rigen los tres años del Código del Trabajo. -/
theorem servicio_laboral_mas_largo :
    mesesCortoTiempo .servicios < CodigoTrabajo.mesesPrescripcionGeneral := by decide

end LeyesEcuador.CodigoCivil
