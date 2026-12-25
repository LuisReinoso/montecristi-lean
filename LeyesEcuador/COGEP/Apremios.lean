import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.Constitucion.Garantias

/-!
# Providencias preventivas y apremios (COGEP, Arts. 127, 130, 133, 135, 137 a 139)

Autor: Daniel Sánchez

Los plazos de las providencias preventivas (audiencia, impugnación de la retención y caducidad) y
el apremio personal por pensiones alimenticias: cuándo procede, cuánto dura el total y el parcial
y cuándo cesa. El apremio personal por falta de pago solo cabe por alimentos, como manda el Art.
66, numeral 29, letra c, de la Constitución; aquí se prueba que el COGEP no va más allá.
-/

namespace LeyesEcuador.COGEP

open Constitucion

/-! ## Arts. 127, 130 y 133: providencias preventivas -/

/-- Art. 127: presentada la solicitud de providencias preventivas, "la o el juzgador en el término
de cuarenta y ocho horas convocará audiencia en la que resolverá dicha solicitud." -/
def horasParaConvocarAudienciaPreventiva : Nat := 48

/-- Art. 130: la orden de retención "podrá impugnarse en el término de tres días." -/
def terminoImpugnacionRetencion : Nat := 3

/-- Art. 133: "Las providencias preventivas, si no se propone la demanda en lo principal,
caducarán en el término de quince días de ordenadas o de que se hizo exigible la obligación. En
este caso, la o el solicitante pagará los daños y perjuicios ocasionados." `diaDeLaOrden` es el
día en que empieza a correr el término: el de la orden o, si la obligación se hizo exigible
después, el de la exigibilidad (`inicioDeLaCaducidad`, I-613). El mismo día de la orden, o antes de
que la deuda sea exigible, no hay caducidad. -/
def providenciaCaduca (cal : Calendario) (diaDeLaOrden : Nat) (demandaPropuesta : Option Nat)
    (hoy : Nat) : Bool :=
  decide (diaDeLaOrden < hoy) && !enTermino cal 15 diaDeLaOrden hoy &&
    match demandaPropuesta with
    | some d => decide (diaDeLaOrden < d) && !enTermino cal 15 diaDeLaOrden d
    | none => true

/-- Con la deuda exigible el día 7, el día 3 nada ha caducado; ni si se demandó el mismo día 7. -/
example : providenciaCaduca (semanaHabil []) 7 none 3 = false ∧
    providenciaCaduca (semanaHabil []) 7 (some 7) 60 = false := by decide

/-- Art. 133: el término corre "de ordenadas o de que se hizo exigible la obligación". Si la
obligación se hace exigible después de la orden, corre desde la exigibilidad (I-613). -/
def inicioDeLaCaducidad (orden exigible : Nat) : Nat := max orden exigible

/-- El término nunca empieza antes de la orden ni antes de la exigibilidad. -/
theorem inicio_no_antes (o e : Nat) :
    o ≤ inicioDeLaCaducidad o e ∧ e ≤ inicioDeLaCaducidad o e := by
  simp only [inicioDeLaCaducidad]
  omega

/-- Medida ordenada el lunes 0 por una deuda que vence el lunes 7: sin demanda, el término de
quince días corre desde el día 7, y el día 22, que caduca contado desde la orden, sigue
vigente. -/
example : providenciaCaduca (semanaHabil []) (inicioDeLaCaducidad 0 7) none 22 = false := by
  decide

/-- Si la demanda se propone dentro de los quince días, la providencia no caduca. -/
theorem demanda_a_tiempo_no_caduca (cal : Calendario) {o d h : Nat}
    (hd : enTermino cal 15 o d = true) : providenciaCaduca cal o (some d) h = false := by
  simp [providenciaCaduca, hd]

/-- Providencia ordenada un lunes (día 0): sin demanda, el lunes de la cuarta semana (día 21) es el
decimoquinto día hábil y sigue vigente; el martes siguiente (día 22) ya caducó. -/
example : providenciaCaduca (semanaHabil []) 0 none 21 = false ∧
    providenciaCaduca (semanaHabil []) 0 none 22 = true := by decide

/-! ## Arts. 135 y 137: apremio personal -/

/-- Art. 135: "La o el juzgador, puede ordenar la aplicación de un apremio personal cuando la ley
expresamente lo autorice." Por falta de pago, el COGEP lo autoriza solo por pensiones
alimenticias (Art. 137). -/
def apremioPersonalPorFaltaDePago : Obligacion → Bool
  | .pensionAlimenticia => true
  | _ => false

/-- El apremio personal del COGEP por falta de pago coincide con la única excepción a la prisión
por deudas del Art. 66, numeral 29, letra c, de la Constitución. -/
theorem apremio_conforme_art66 (o : Obligacion) :
    apremioPersonalPorFaltaDePago o = prisionPorIncumplimiento o := by
  cases o <;> rfl

/-- Art. 137: "En caso de que el alimentante incumpla el pago de dos o más pensiones alimenticias
sean o no sucesivas, la o el juzgador a petición de parte, previa constatación del incumplimiento
del pago pecuniario o no pecuniario, dispondrá la prohibición de salida del país y convocará a
audiencia que deberá realizarse en un término de diez días conforme a este artículo." -/
def procedeAudienciaDeApremio (pensionesImpagas : Nat) (peticionDeParte : Bool) : Bool :=
  peticionDeParte && decide (2 ≤ pensionesImpagas)

/-- Art. 137: término para realizar la audiencia. -/
def terminoAudienciaDeApremio : Nat := 10

example : procedeAudienciaDeApremio 1 true = false ∧ procedeAudienciaDeApremio 2 true = true := by
  decide

/-- Art. 137: "No cabe apremio personal en contra de las o los obligados subsidiarios ni garantes;
o, en contra de personas discapacitadas o que padezcan una enfermedad catastrófica o de alta
complejidad que le impidan el ejercicio de actividades laborales." -/
def apremioPersonalAdmisible (obligadoSubsidiarioOGarante discapacidadOEnfermedadCatastrofica :
    Bool) : Bool :=
  !(obligadoSubsidiarioOGarante || discapacidadOEnfermedadCatastrofica)

/-- Art. 137: "la o el juzgador dispondrá el apremio total hasta por treinta días". Y: "En caso de
reincidencia el apremio personal total se extenderá por sesenta días más y hasta un máximo de
ciento ochenta días." Días máximos de la `vez`-ésima orden de apremio total (I-612). -/
def diasMaximosApremioTotal (vez : Nat) : Nat :=
  if vez ≤ 1 then 30 else min 180 (30 + 60 * (vez - 1))

/-- Nunca más de ciento ochenta días. -/
theorem apremio_total_tope (v : Nat) : diasMaximosApremioTotal v ≤ 180 := by
  simp only [diasMaximosApremioTotal]
  split <;> omega

/-- Reincidir nunca acorta el apremio. -/
theorem apremio_total_mono {v w : Nat} (h : v ≤ w) :
    diasMaximosApremioTotal v ≤ diasMaximosApremioTotal w := by
  simp only [diasMaximosApremioTotal]
  split <;> split <;> omega

example : diasMaximosApremioTotal 1 = 30 ∧ diasMaximosApremioTotal 2 = 90 ∧
    diasMaximosApremioTotal 3 = 150 ∧ diasMaximosApremioTotal 4 = 180 := by decide

/-- Art. 137: "El apremio personal parcial consistirá en la privación de la libertad entre las
veintidós horas de cada día hasta las seis horas del día siguiente por treinta días, salvo que el
alimentante demostrare que realiza actividades económicas o laborales en el horario señalado, en
cuyo caso el juzgador determinará el horario aplicable que deberá ser de ocho horas." Horas de
privación de libertad por día. -/
def horasDiariasApremioParcial (trabajaEnEseHorario : Bool) : Nat :=
  if trabajaEnEseHorario then 8 else (24 - 22) + 6

/-- El parcial priva de la libertad ocho horas diarias en cualquier caso. -/
theorem parcial_ocho_horas (t : Bool) : horasDiariasApremioParcial t = 8 := by
  cases t <;> rfl

/-- Art. 137: horas totales del apremio parcial de treinta días. -/
def horasTotalesApremioParcial : Nat := 30 * horasDiariasApremioParcial false

theorem parcial_240_horas : horasTotalesApremioParcial = 240 := rfl

/-- Qué hace el alimentante frente a la audiencia de apremio (Art. 137). -/
inductive ConductaDelAlimentante where
  /-- No comparece a la audiencia. -/
  | noComparece
  /-- Comparece y no justifica su incapacidad de pagar. -/
  | noJustifica
  /-- Justifica su incapacidad y cumple el compromiso de pago aprobado. -/
  | cumpleElCompromiso
  /-- Justifica su incapacidad e incumple el compromiso de pago. -/
  | incumpleElCompromiso
  /-- Reincide en el apremio parcial o lo incumple. -/
  | reincideEnElParcial
  deriving Repr, DecidableEq

/-- Medida que se ordena. -/
inductive Apremio where
  | ninguno
  | parcial
  | total
  deriving Repr, DecidableEq

/-- Art. 137: "Si el alimentante no compareciere a la audiencia, la o el juzgador aplicará el
régimen de apremio personal total." "En caso de incumplimiento del compromiso de pago, el juzgador
dispondrá el apremio parcial". "En los casos de reincidencia en el incumplimiento del pago o
incumplimiento del apremio personal parcial la o el juzgador ordenará el apremio total." -/
def apremioQueCorresponde (admisible : Bool) : ConductaDelAlimentante → Apremio
  | .cumpleElCompromiso => .ninguno
  | .incumpleElCompromiso => if admisible then .parcial else .ninguno
  | _ => if admisible then .total else .ninguno

/-- Contra un obligado subsidiario o garante de la pensión no hay apremio personal (Art. 137). Es
distinto quien garantiza para que cese el apremio del deudor. Art. 138: "podrá ser sometido a los
mismos apremios que la o el deudor principal". El modelo no lo trata como garante del Art. 137. -/
theorem garante_sin_apremio (d : Bool) (c : ConductaDelAlimentante) :
    apremioQueCorresponde (apremioPersonalAdmisible true d) c = .ninguno := by
  cases c <;> rfl

/-! ## Arts. 138 y 139: cesación -/

/-- Art. 139: la orden de apremio personal cesa cuando "Transcurra el término de treinta días desde
la fecha en que se emitió la providencia y no se haya hecho efectiva, dejando a salvo que la o el
juzgador emita nuevamente la orden." También cesa si se conduce a la persona ante el juez o se
cumple la obligación. La orden vale desde el mismo día en que se emite. -/
def ordenDeApremioVigente (cal : Calendario) (emision hoy : Nat)
    (conducidaAnteElJuez obligacionCumplida : Bool) : Bool :=
  !conducidaAnteElJuez && !obligacionCumplida && (hoy == emision || enTermino cal 30 emision hoy)

example : ordenDeApremioVigente (semanaHabil []) 0 0 false false = true := by decide

/-- Art. 138: la prohibición de salida y el apremio personal "podrán cesar si la o el obligado
rinde garantía real o personal estimada suficiente por la o el juzgador." "Los demás apremios e
inhabilidades sólo cesarán con la totalidad del pago adeudado y sus respectivos intereses". -/
def apremioCesa (esPersonalOProhibicionDeSalida garantiaSuficiente : Bool)
    (pagado adeudadoConIntereses : Centavos) : Bool :=
  (esPersonalOProhibicionDeSalida && garantiaSuficiente) || decide (adeudadoConIntereses ≤ pagado)

/-- Un apremio real no cesa con garantía: hace falta pagar todo. -/
theorem apremio_real_exige_pago {p a : Nat} (h : p < a) :
    apremioCesa false true p a = false := by
  simp only [apremioCesa, Bool.false_and, Bool.false_or]
  exact decide_eq_false (Nat.not_le.mpr h)

end LeyesEcuador.COGEP
