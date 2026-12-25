import LeyesEcuador.CodigoTrabajo.FondoReserva
import LeyesEcuador.Constitucion.Asamblea

/-!
# Depósito y disponibilidad del fondo de reserva (Código del Trabajo, Arts. 201 a 213)

Autor: Daniel Sánchez

Dónde se deposita el fondo de reserva, qué recibe el trabajador no afiliado,
cómo se liquida cuando no hay prueba plena y en qué condiciones el empleador
puede prestar con cargo al fondo para vivienda. Completa `FondoReserva.lean`
(Arts. 196 a 200).

Un año tiene 365 días (I-02), los porcentajes se redondean hacia abajo (I-01).
Las lecturas que el texto no fija son I-130 a I-135 en
`docs/interpretaciones.md`.

Sin regla que se pueda calcular: el Art. 203 (los deudos remiten a los Arts. 371
a 397), los Arts. 209 y 210 (actuación del seguro de desgravamen), el
Art. 214 (reglamento que dicta el Presidente) y el Art. 215 (remite a las
normas del IESS).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 201: depósito en el IESS -/

/-- Art. 201: las cantidades del fondo "serán depositadas mensualmente en el
Instituto Ecuatoriano de Seguridad Social", y la ley lo exige "siempre que el
trabajador se hallare afiliado a dicho Instituto" y "en el caso de que el
trabajador haya decidido no recibirla de manera mensual y directa por parte
del empleador". El depósito mensual procede solo con las dos condiciones
(I-130). -/
def fondoSeDepositaEnIess (afiliado decidioNoRecibirMensual : Bool) : Bool :=
  afiliado && decidioNoRecibirMensual

/-- Según la regla general del Art. 201, sin afiliación no hay depósito en el IESS. La
excepción de los trabajadores agrícolas (Art. 202, inciso segundo) está en
`empleadorAgricolaDeposita`. -/
theorem sin_afiliacion_no_se_deposita (d : Bool) : fondoSeDepositaEnIess false d = false := by
  simp [fondoSeDepositaEnIess]

/-- Si el trabajador recibe el fondo de manera mensual y directa, tampoco se
deposita. -/
theorem pago_mensual_directo_no_se_deposita (a : Bool) :
    fondoSeDepositaEnIess a false = false := by
  simp [fondoSeDepositaEnIess]

/-! ## Art. 202: pago directo al trabajador no afiliado -/

/-- Art. 202: "Al trabajador que no se hallare afiliado al Instituto
Ecuatoriano de Seguridad Social ni en los casos previstos en el artículo 200,
el empleador le entregará directamente al separarse del servicio el
trabajador reclamante" el fondo. Procede la entrega directa si no está
afiliado y no hay retención ni compensación del Art. 200. Al trabajador agrícola
sin sistema obligatorio no se le entrega: el empleador sigue depositando (Art. 202,
inciso segundo). -/
def entregaDirectaDelFondo
    (afiliado retencionOCompensacionArt200 agricolaSinSistemaObligatorio : Bool) : Bool :=
  !afiliado && !retencionOCompensacionArt200 && !agricolaSinSistemaObligatorio

/-- Interés del seis por ciento anual sobre un fondo devengado, contado desde
que se causó. Art. 202: "además de los intereses del seis por ciento anual
sobre cada uno de los fondos devengados a partir de la fecha en que fueron
causados". Interés simple, con el año de 365 días (I-131). -/
def interesDelFondo (monto : Centavos) (diasDesdeLaCausacion : Nat) : Centavos :=
  monto * 6 * diasDesdeLaCausacion / (100 * 365)

/-- Cada fondo con los días transcurridos desde que se causó. -/
def interesTotalDeLosFondos (fondos : List (Centavos × Nat)) : Centavos :=
  (fondos.map (fun f => interesDelFondo f.1 f.2)).sum

/-- Un año de interés sobre US$ 1.000 son US$ 60. -/
example : interesDelFondo (usd 1000) 365 = usd 60 := by decide

/-- Sin tiempo transcurrido no hay interés. -/
theorem interes_cero_dias (m : Centavos) : interesDelFondo m 0 = 0 := by
  simp [interesDelFondo]

/-- Más días nunca dan menos interés. -/
theorem interes_monotono (m : Centavos) {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    interesDelFondo m d₁ ≤ interesDelFondo m d₂ := by
  unfold interesDelFondo
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

/-- Un año completo de interés nunca pasa del seis por ciento del fondo. -/
theorem interes_anual_le_seis_por_ciento (m : Nat) :
    interesDelFondo m 365 ≤ porcentaje 6 m := by
  simp only [interesDelFondo, porcentaje, Centavos]
  omega

/-- Art. 202: el trabajador recibe "el valor total de su fondo de reserva,
además de los intereses", "siempre que el trabajador no hubiere hecho uso
anticipado de ellos en la forma que la ley lo permite". `fondosNoUsados` trae cada
fondo anual que no se usó por anticipado, con los días desde que se causó. -/
def valorDeLaEntregaDirecta (fondosNoUsados : List (Centavos × Nat)) : Centavos :=
  (fondosNoUsados.map (·.1)).sum + interesTotalDeLosFondos fondosNoUsados

/-- Quien usó todo el fondo por anticipado no recibe nada. -/
theorem entrega_sin_saldo : valorDeLaEntregaDirecta [] = 0 := rfl

/-- Cuatro fondos de US$ 482 causados tres, dos, uno y cero años antes de la salida:
US$ 1.928 más US$ 173,52 de intereses. -/
example : valorDeLaEntregaDirecta
    [(usd 482, 3 * 365), (usd 482, 2 * 365), (usd 482, 365), (usd 482, 0)] = 210152 := by decide

/-- Art. 202: "mientras se establezca el sistema obligatorio de seguridad
social para los trabajadores agrícolas, los empleadores continuarán
depositando en el Instituto Ecuatoriano de Seguridad Social el fondo de
reserva". El empleador agrícola deposita mientras el sistema obligatorio no
exista. -/
def empleadorAgricolaDeposita (sistemaObligatorioEstablecido : Bool) : Bool :=
  !sistemaObligatorioEstablecido

/-- Art. 202: si el trabajador debe demandar y "la sentencia la aceptare en
todo o en parte, el empleador pagará el monto correspondiente, más el
cincuenta por ciento de recargo en beneficio del trabajador". El recargo es el
cincuenta por ciento del monto que la sentencia reconoce (I-132). -/
def montoConRecargoJudicial (montoReconocido : Centavos) : Centavos :=
  montoReconocido + porcentaje 50 montoReconocido

/-- El recargo es la mitad del monto (redondeada hacia abajo). -/
theorem recargo_judicial_mitad (m : Nat) :
    montoConRecargoJudicial m = m + m / 2 := by
  simp only [montoConRecargoJudicial, porcentaje, Centavos]
  omega

/-- Con recargo, el monto sube al uno y medio. -/
example : montoConRecargoJudicial (usd 1000) = usd 1500 := by decide

/-- El recargo nunca baja el monto. -/
theorem recargo_judicial_ge (m : Nat) : m ≤ montoConRecargoJudicial m := by
  simp only [montoConRecargoJudicial]
  omega

/-! ## Art. 204: liquidación sin prueba plena -/

/-- Art. 204: "Cuando no pudiere fijarse por medio de prueba plena el monto de
lo adeudado al trabajador, se tomará como base para la liquidación el promedio
de los tres últimos años de servicio." Se promedia lo devengado en cada uno de
los tres últimos años (I-133). -/
def basePorPromedioDeTresAnios (anioMenosDos anioMenosUno ultimoAnio : Centavos) : Centavos :=
  (anioMenosDos + anioMenosUno + ultimoAnio) / 3

/-- El promedio queda entre el menor y el mayor de los tres años. -/
theorem promedio_tres_anios_acotado (a b c : Nat) :
    min a (min b c) ≤ basePorPromedioDeTresAnios a b c ∧
      basePorPromedioDeTresAnios a b c ≤ max a (max b c) := by
  simp only [basePorPromedioDeTresAnios, Centavos]
  omega

example : basePorPromedioDeTresAnios 300 600 900 = 600 := by decide

/-! ## Arts. 205 y 206: préstamos hipotecarios con cargo al fondo -/

/-- Art. 205: "Los empleadores que no tuvieren la obligación de depositar en el
Instituto Ecuatoriano de Seguridad Social el fondo de reserva, están
facultados para conceder, a pedido de la mayoría de los trabajadores de la
empresa o institución" los préstamos hipotecarios. Se requieren las dos cosas:
no estar obligado a depositar y el pedido de más de la mitad de los
trabajadores. -/
def puedeConcederPrestamosHipotecarios (obligadoADepositarEnIess : Bool)
    (pedidos trabajadores : Nat) : Bool :=
  !obligadoADepositarEnIess && mayoriaAbsoluta pedidos trabajadores

/-- El empleador obligado a depositar en el IESS no puede conceder
préstamos. -/
theorem obligado_a_depositar_no_presta (p t : Nat) :
    puedeConcederPrestamosHipotecarios true p t = false := by
  simp [puedeConcederPrestamosHipotecarios]

/-- Quien tiene la mitad de los pedidos, y no más, no basta: es mayoría la que
supera la mitad. -/
example : puedeConcederPrestamosHipotecarios false 5 10 = false := by decide

example : puedeConcederPrestamosHipotecarios false 6 10 = true := by decide

/-- Parientes cuya casa puede repararse con el préstamo. -/
inductive DuenoDeLaCasa where
  | trabajador
  | conyugeOConviviente
  | ascendiente
  | descendiente
  | otraPersona
  deriving Repr, DecidableEq

/-- Art. 206: los fines de los préstamos. -/
inductive FinDelPrestamo where
  /-- Art. 206, literal a): "Adquisición o construcción de casa de habitación para el
  trabajador que no la tuviere". -/
  | casaDeHabitacion
  /-- Art. 206, literal b): "Adquisición de finca agrícola para el trabajador que no la
  tuviere". -/
  | fincaAgricola
  /-- Art. 206, literal c): "Reparación, ampliación o mejora de la casa de habitación del
  trabajador, de la de su cónyuge o conviviente en unión de hecho, o de la de
  sus ascendientes o descendientes". -/
  | mejoraDeCasa (dueno : DuenoDeLaCasa)
  deriving Repr, DecidableEq

/-- Art. 206: los préstamos "no podrán ser concedidos sino para uno de los
siguientes fines". Los dos primeros exigen que el trabajador no tenga ya casa
o finca. -/
def prestamoPermitido (fin : FinDelPrestamo) (tieneCasa tieneFinca : Bool) : Bool :=
  match fin with
  | .casaDeHabitacion => !tieneCasa
  | .fincaAgricola => !tieneFinca
  | .mejoraDeCasa d => d != .otraPersona

example : prestamoPermitido .casaDeHabitacion true false = false := by decide

example : prestamoPermitido (.mejoraDeCasa .ascendiente) true true = true := by decide

example : prestamoPermitido (.mejoraDeCasa .otraPersona) false false = false := by decide

/-! ## Arts. 207 y 208: tasa y seguro de desgravamen -/

/-- Art. 207: "Los intereses que se estipulen no podrán ser mayores del seis
por ciento anual." La tasa se cuenta en puntos básicos (centésimas de punto)
para admitir fracciones (I-134): seis por ciento son 600. -/
def tasaDePrestamoValida (puntosBasicosAnuales : Nat) : Bool := puntosBasicosAnuales ≤ 600

/-- El tope de los préstamos es el mismo seis por ciento que paga el empleador
por el fondo no depositado (Art. 202). -/
theorem tasa_tope_igual_al_interes_del_fondo (m : Nat) :
    porcentaje 6 m = m * 600 / 10000 := by
  simp only [porcentaje, Centavos]
  omega

/-- Art. 208: "La falta de pago de tres dividendos dará lugar para que el
Departamento del Seguro de Desgravamen Hipotecario declare caducado el
seguro y terminado el contrato." Con tres dividendos impagos, consecutivos o
no, procede la caducidad (I-135). -/
def seguroPuedeCaducar (dividendosImpagos : Nat) : Bool := 3 ≤ dividendosImpagos

example : seguroPuedeCaducar 2 = false := by decide

example : seguroPuedeCaducar 3 = true := by decide

/-! ## Art. 211: reservas del empleador -/

/-- Art. 211: "El empleador mantendrá las reservas necesarias para atender el
pago del fondo de reserva de los trabajadores que dejaren de estar a su
servicio." Las reservas bastan si cubren lo adeudado a quienes salieron. -/
def reservasSuficientes (reservas adeudadoASalientes : Centavos) : Bool :=
  adeudadoASalientes ≤ reservas

/-! ## Arts. 212 y 213: fondo del trabajador que se separa con deuda -/

/-- Art. 212: el fondo "se dividirá en dos partes: la una, equivalente al
diez por ciento, se destinará a reducir su deuda hipotecaria o pago de
dividendos". Art. 213: el diez por ciento es "sin perjuicio de que el
trabajador pueda estipular contractualmente, de estimarlo conveniente a sus
intereses, un porcentaje mayor". Porcentaje del fondo que reduce la deuda,
sin pasar del cien por ciento. Si la deuda es menor que esa parte, el sobrante se
entrega al trabajador (I-135). -/
def porcentajeQueReduceLaDeuda (pactado : Option Nat) : Nat :=
  match pactado with
  | none => 10
  | some p => min 100 (max 10 p)

/-- Parte del fondo que se destina a reducir la deuda. -/
def parteParaLaDeuda (deuda fondo : Centavos) (pactado : Option Nat) : Centavos :=
  min deuda (porcentaje (porcentajeQueReduceLaDeuda pactado) fondo)

/-- Art. 212: "la otra, equivalente al noventa por ciento, se entregará al
trabajador, según lo prescribe este Código." Lo que queda tras la parte de la
deuda. -/
def parteEntregadaAlTrabajador (deuda fondo : Centavos) (pactado : Option Nat) : Centavos :=
  fondo - parteParaLaDeuda deuda fondo pactado

/-- Sin pacto, US$ 1.000 de fondo dan US$ 100 para la deuda y US$ 900 para el
trabajador. -/
example : parteParaLaDeuda (usd 50000) (usd 1000) none = usd 100 := by decide

example : parteEntregadaAlTrabajador (usd 50000) (usd 1000) none = usd 900 := by decide

/-- Con una deuda de US$ 50, solo eso va a la deuda. -/
example : parteParaLaDeuda (usd 50) (usd 1000) none = usd 50 ∧
    parteEntregadaAlTrabajador (usd 50) (usd 1000) none = usd 950 := by decide

/-- Las dos partes suman el fondo. -/
theorem partes_suman_el_fondo (d f : Nat) (p : Option Nat) :
    parteParaLaDeuda d f p + parteEntregadaAlTrabajador d f p = f := by
  have h : (parteParaLaDeuda d f p : Nat) ≤ f := by
    refine Nat.le_trans (Nat.min_le_right _ _) ?_
    unfold porcentaje
    apply Nat.div_le_of_le_mul
    have : porcentajeQueReduceLaDeuda p ≤ 100 := by
      unfold porcentajeQueReduceLaDeuda
      cases p <;> simp <;> omega
    calc f * porcentajeQueReduceLaDeuda p ≤ f * 100 := Nat.mul_le_mul_left f this
      _ = 100 * f := Nat.mul_comm f 100
  unfold parteEntregadaAlTrabajador
  exact Nat.add_sub_cancel' h

/-- El pacto solo puede aumentar la parte de la deuda: nunca baja del diez por
ciento. -/
theorem pacto_no_baja_del_diez (p : Nat) : 10 ≤ porcentajeQueReduceLaDeuda (some p) := by
  unfold porcentajeQueReduceLaDeuda
  simp only
  omega

/-- Con un pacto, la parte de la deuda es al menos la que da el diez por
ciento. -/
theorem parte_con_pacto_ge_sin_pacto (d f : Nat) (p : Nat) :
    parteParaLaDeuda d f none ≤ parteParaLaDeuda d f (some p) := by
  refine Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) ?_⟩
  unfold porcentaje
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  have := pacto_no_baja_del_diez p
  simpa [porcentajeQueReduceLaDeuda] using this

end LeyesEcuador.CodigoTrabajo
