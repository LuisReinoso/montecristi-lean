import LeyesEcuador.Constitucion.SeguridadSocial
import LeyesEcuador.CodigoTrabajo.ObligacionesEmpleador
import LeyesEcuador.CodigoTrabajo.Maternidad

/-!
# Seguro General de Salud: enfermedad y maternidad (Ley de Seguridad Social, Arts. 102, 104 a 107 y 117)

Autor: Daniel Sánchez

Qué contingencias cubre el seguro de salud, a qué tiene derecho el afiliado en
caso de enfermedad o maternidad, cuántas imposiciones hacen falta, cuánto
tiempo se conserva el derecho y qué paga el empleador cuando el seguro no
paga.

El Art. 106 remite a los Arts. 42, numeral 19, y 153 del Código del Trabajo,
que ya están formalizados (`ObligacionesEmpleador.lean` y `Maternidad.lean`).
Aquí se prueba cómo encajan con el tiempo de espera del Art. 107, y que el
Art. 102 cubre las mismas contingencias que el Art. 369 de la Constitución
atiende por la red pública de salud.

Una imposición es un mes de aportes (I-801). Los porcentajes se redondean
hacia abajo (I-01). Las lecturas que el texto no fija son I-814 e I-815 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LeySeguridadSocial

open Constitucion

/-! ## Art. 102: contingencias del seguro de salud -/

/-- Art. 102: "El Seguro General de Salud Individual y Familiar protegerá al
asegurado contra las contingencias de enfermedad y maternidad". -/
def cubiertaPorSeguroDeSalud : Contingencia → Bool
  | .enfermedad => true
  | .maternidad => true
  | _ => false

/-- Son las mismas contingencias cuyas prestaciones de salud el Art. 369 de la
Constitución manda brindar por la red pública integral de salud. -/
theorem salud_igual_red_publica (c : Contingencia) :
    cubiertaPorSeguroDeSalud c = saludPorRedPublica c := by
  cases c <;> rfl

/-! ## Art. 107: tiempo de espera y conservación de derechos -/

/-- Lo que pide el afiliado al seguro de salud. -/
inductive PrestacionDeSalud where
  | asistenciaPorEnfermedad
  | asistenciaPorMaternidad
  | subsidioPorEnfermedad
  deriving Repr, DecidableEq

/-- Art. 107: "Seis (6) imposiciones mensuales ininterrumpidas, para
contingencia de enfermedad"; "Doce (12) imposiciones mensuales ininterrumpidas,
anteriores al parto, para contingencia de maternidad"; y "Seis (6)
imposiciones mensuales ininterrumpidas, para el subsidio monetario de
enfermedad". Para la atención médica por enfermedad rigen los tres meses de la Disposición
General Tercera (R.O.-S. 323, 18-XI-2010), que es posterior y que el IESS aplica (I-826). -/
def imposicionesRequeridas : PrestacionDeSalud → Nat
  | .asistenciaPorEnfermedad => 3
  | .asistenciaPorMaternidad => 12
  | .subsidioPorEnfermedad => 6

/-- Art. 107: "El afiliado o la afiliada que dejaren de aportar, conservarán
su derecho a las prestaciones de enfermedad o maternidad hasta dos (2) meses
posteriores al cese de sus aportaciones." Y "Se exceptúa del tiempo de espera
para contingencia de enfermedad al jubilado y al derechohabiente de orfandad
en goce de pensiones." `mesesDesdeElCese` es cero mientras aporta. En un accidente o
emergencia el afiliado que aporta tiene atención médica desde el primer día de
afiliación (Disposición General Tercera, R.O.-S. 323, 18-XI-2010; I-826). -/
def derechoAPrestacionDeSalud (p : PrestacionDeSalud) (imposicionesIninterrumpidas : Nat)
    (mesesDesdeElCese : Nat) (jubiladoUOrfandad accidenteOEmergencia : Bool) : Bool :=
  (p == .asistenciaPorEnfermedad && jubiladoUOrfandad) ||
    (p == .asistenciaPorEnfermedad && accidenteOEmergencia && mesesDesdeElCese == 0) ||
    (imposicionesRequeridas p ≤ imposicionesIninterrumpidas && mesesDesdeElCese ≤ 2)

/-- El subsidio pide el doble de espera que la atención médica, y la maternidad, el doble que el
subsidio. -/
theorem esperas_se_duplican :
    imposicionesRequeridas .subsidioPorEnfermedad =
        2 * imposicionesRequeridas .asistenciaPorEnfermedad ∧
      imposicionesRequeridas .asistenciaPorMaternidad =
        2 * imposicionesRequeridas .subsidioPorEnfermedad := ⟨rfl, rfl⟩

/-- Con tres imposiciones hay atención médica por enfermedad, pero no subsidio. -/
example : derechoAPrestacionDeSalud .asistenciaPorEnfermedad 3 0 false false = true ∧
    derechoAPrestacionDeSalud .asistenciaPorEnfermedad 2 0 false false = false ∧
    derechoAPrestacionDeSalud .subsidioPorEnfermedad 3 0 false false = false := by decide

/-- Con seis imposiciones todavía no hay asistencia por maternidad. -/
example : derechoAPrestacionDeSalud .asistenciaPorMaternidad 6 0 false false = false := by decide

/-- Recién afiliado, solo un accidente o una emergencia da derecho a atención. -/
example : derechoAPrestacionDeSalud .asistenciaPorEnfermedad 0 0 false true = true ∧
    derechoAPrestacionDeSalud .asistenciaPorEnfermedad 0 0 false false = false := by decide

/-- Dos meses después del cese se conserva el derecho; al tercero, no. -/
example : derechoAPrestacionDeSalud .asistenciaPorMaternidad 24 2 false false = true := by decide
example : derechoAPrestacionDeSalud .asistenciaPorMaternidad 24 3 false false = false := by decide

/-- El jubilado tiene asistencia por enfermedad sin tiempo de espera. -/
theorem jubilado_sin_espera (i : Nat) :
    derechoAPrestacionDeSalud .asistenciaPorEnfermedad i 0 true false = true := by
  simp [derechoAPrestacionDeSalud]

/-! ## Arts. 104 y 105: qué recibe el afiliado -/

/-- Art. 104, literal b: "Un subsidio monetario de duración transitoria,
cuando la enfermedad produzca incapacidad en el trabajo. Los familiares del
afiliado no tendrán derecho al subsidio." -/
def recibeSubsidioPorEnfermedad (esElAfiliado incapacidadEnElTrabajo : Bool)
    (imposicionesIninterrumpidas mesesDesdeElCese : Nat) : Bool :=
  esElAfiliado && incapacidadEnElTrabajo &&
    derechoAPrestacionDeSalud .subsidioPorEnfermedad imposicionesIninterrumpidas
      mesesDesdeElCese false false

/-- Un familiar nunca recibe el subsidio. -/
theorem familiar_sin_subsidio (b : Bool) (i m : Nat) :
    recibeSubsidioPorEnfermedad false b i m = false := rfl

/-- Art. 105, literal c: "La asistencia médica preventiva y curativa del hijo,
con inclusión de la prestación farmacológica y quirúrgica, durante el primer
año de vida, sin perjuicio de la prestación de salud hasta los dieciocho (18)
años de edad." Edad del hijo en años cumplidos. -/
def hijoConAsistenciaPorMaternidad (edadDelHijo : Nat) : Bool := edadDelHijo < 1

/-- Art. 117: el seguro cubre al afiliado, "su cónyuge o conviviente con
derecho, e hijos hasta dieciocho (18) años de edad". El modelo lee "hasta
dieciocho" como antes de cumplirlos (I-814). -/
def hijoCubierto (edadDelHijo : Nat) : Bool := edadDelHijo < 18

/-- La asistencia por maternidad del hijo está dentro de la cobertura general
de los hijos. -/
theorem maternidad_dentro_de_cobertura {e : Nat} (h : hijoConAsistenciaPorMaternidad e = true) :
    hijoCubierto e = true := by
  simp only [hijoConAsistenciaPorMaternidad, hijoCubierto, decide_eq_true_eq] at *
  omega

/-- Art. 117: "El Seguro General de Salud Individual y Familiar se financiará
con una aportación obligatoria de hasta el diez por ciento (10%) sobre la
materia gravada del afiliado". Si un porcentaje de aportación cabe en el
límite. -/
def aportacionDeSaludValida (porcentajeDeAportacion : Nat) : Bool := porcentajeDeAportacion ≤ 10

/-! ## Art. 106: lo que paga el empleador -/

/-- Art. 106: "Será de cargo del empleador la prestación señalada en los
artículos 42, numeral 19, y 153 del Código del Trabajo, cuando el trabajador no
reuniere los requisitos mínimos señalados en esta Ley para causar derecho a la
prestación del Seguro General de Salud Individual y Familiar." Lo que paga el
empleador por enfermedad no profesional (Art. 42, numeral 19, del Código):
nada si el seguro paga el subsidio; la mitad de la remuneración, hasta dos
meses, si no. -/
def pagoDelEmpleadorPorEnfermedad (remuneracionMensual : Centavos) (mesesDeBaja : Nat)
    (imposicionesIninterrumpidas mesesDesdeElCese : Nat) : Centavos :=
  CodigoTrabajo.pagoPorEnfermedad remuneracionMensual mesesDeBaja
    (derechoAPrestacionDeSalud .subsidioPorEnfermedad imposicionesIninterrumpidas
      mesesDesdeElCese false false)

/-- Con seis imposiciones paga el seguro y el empleador no paga nada. -/
theorem con_seis_imposiciones_paga_el_seguro (r : Centavos) (m : Nat) {i : Nat} (h : 6 ≤ i) :
    pagoDelEmpleadorPorEnfermedad r m i 0 = 0 := by
  simp [pagoDelEmpleadorPorEnfermedad, derechoAPrestacionDeSalud, imposicionesRequeridas,
    CodigoTrabajo.pagoPorEnfermedad, h]

/-- Con cinco imposiciones y un mes de baja, el empleador paga la mitad de la
remuneración. -/
example : pagoDelEmpleadorPorEnfermedad (usd 600) 1 5 0 = usd 300 := by decide

/-- Art. 106: "será de cargo del empleador el pago del cincuenta por ciento
(50%) del sueldo o salario del trabajador durante los tres (3) primeros días de
enfermedad no profesional." Sobre la remuneración diaria (I-815). -/
def pagoPorLosTresPrimerosDias (remuneracionDiaria : Centavos) (diasDeEnfermedad : Nat) :
    Centavos :=
  porcentaje 50 (remuneracionDiaria * min diasDeEnfermedad 3)

/-- El pago de los primeros días nunca pasa de día y medio de remuneración. -/
theorem tres_dias_le (d n : Nat) : 2 * pagoPorLosTresPrimerosDias d n ≤ 3 * d := by
  simp only [pagoPorLosTresPrimerosDias, porcentaje, Centavos]
  have : d * min n 3 ≤ d * 3 := Nat.mul_le_mul_left d (Nat.min_le_right n 3)
  omega

example : pagoPorLosTresPrimerosDias (usd 20) 5 = usd 30 := by decide

/-- Subsidio de maternidad que paga el seguro: el que fije el seguro si la
afiliada tiene las doce imposiciones del Art. 107; si no, nada. -/
def subsidioDeMaternidadDelSeguro (subsidio : Centavos) (imposicionesIninterrumpidas : Nat) :
    Centavos :=
  if derechoAPrestacionDeSalud .asistenciaPorMaternidad imposicionesIninterrumpidas 0 false false
  then subsidio else 0

/-- Sin las doce imposiciones, el empleador paga la remuneración completa
durante la licencia (Art. 153 del Código del Trabajo). -/
theorem sin_doce_imposiciones_paga_el_empleador (r s : Centavos) {i : Nat} (h : i < 12) :
    CodigoTrabajo.pagoDelEmpleadorEnLicencia r (subsidioDeMaternidadDelSeguro s i) = r := by
  have : ¬ 12 ≤ i := by omega
  simp [subsidioDeMaternidadDelSeguro, derechoAPrestacionDeSalud, imposicionesRequeridas, this,
    CodigoTrabajo.pagoDelEmpleadorEnLicencia]

/-- En todo caso la trabajadora recibe al menos su remuneración completa. -/
theorem licencia_siempre_completa (r s : Centavos) (i : Nat) :
    r ≤ CodigoTrabajo.pagoDelEmpleadorEnLicencia r (subsidioDeMaternidadDelSeguro s i) +
      subsidioDeMaternidadDelSeguro s i :=
  CodigoTrabajo.licencia_remuneracion_completa r _

end LeyesEcuador.LeySeguridadSocial
