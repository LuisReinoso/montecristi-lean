import LeyesEcuador.CodigoTrabajo.IndemnizacionAccidente
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Servicios públicos domiciliarios y facturación (Ley Orgánica de Defensa del Consumidor, Arts. 33, 34, 37 a 40, 78, 91 y 93)

Autor: Daniel Sánchez

Agua, luz y teléfono: el seguro de vida accesorio, la reciprocidad entre
reintegros y recargos, la entrega de la factura, el reintegro por
interrupción, la planilla con facturación excesiva, los rubros permitidos en
la planilla, el cobro durante la suspensión, la facturación telefónica sin
redondeo y el interés por mora.

El seguro de vida del Art. 33 no puede ser menor que la indemnización por
muerte del Código del Trabajo; el modelo la toma del Art. 369 del Código
(`IndemnizacionAccidente.lean`) y prueba que es la misma cifra (I-1308).

Los promedios se redondean hacia abajo al centavo (I-01).
-/

namespace LeyesEcuador.DefensaConsumidor

/-! ## Art. 33: seguro de vida accesorio -/

/-- Art. 33: "En caso de seguros de vida, su monto nunca podrá ser menor al
establecido en el Código del Trabajo." La cifra del Código es la del Art. 369,
inciso primero: el sueldo o salario de cuatro años. Sobre qué remuneración se
calcula lo recibe el modelo como dato (I-1308). -/
def seguroDeVidaSuficiente (montoAsegurado remuneracionAnualDeReferencia : Centavos) : Bool :=
  decide (CodigoTrabajo.sueldoDeCuatroAnios remuneracionAnualDeReferencia ≤ montoAsegurado)

/-- El mínimo del seguro es la indemnización que el Código del Trabajo paga
por una muerte dentro de los ciento ochenta días del accidente. -/
theorem seguro_minimo_es_indemnizacion_por_muerte (m r : Centavos) :
    seguroDeVidaSuficiente m r =
      decide (CodigoTrabajo.indemnizacionPorMuerte r 0 false ≤ m) := by
  rw [CodigoTrabajo.muerte_pronta_paga_todo r 0 (Nat.zero_le _) false]
  rfl

/-- Con el salario básico de 2026 (US$ 482 al mes) como referencia, el seguro
no puede bajar de US$ 23.136. -/
example : Acuerdos.salarioBasico 2026 = some (usd 482) ∧
    seguroDeVidaSuficiente (usd 23136) (12 * usd 482) = true ∧
    seguroDeVidaSuficiente (usd 23135) (12 * usd 482) = false := by decide

/-! ## Art. 34: reciprocidad -/

/-- El criterio con que la empresa cobra la mora: un porcentaje por mes de
atraso. -/
structure CriterioDeMora where
  porcentajeMensual : Nat
  deriving DecidableEq, Repr

/-- El recargo por mora de un monto atrasado tantos meses. -/
def recargoPorMora (c : CriterioDeMora) (monto : Centavos) (meses : Nat) : Centavos :=
  monto * c.porcentajeMensual * meses / 100

/-- Art. 34: las empresas deben aplicar "en lo referente a reintegros y
devoluciones, los mismos criterios que se utilicen para los recargos por mora
en el pago del servicio." Lo que la empresa paga por un reintegro atrasado. -/
def reintegroConRecargo (c : CriterioDeMora) (monto : Centavos) (meses : Nat) : Centavos :=
  monto + recargoPorMora c monto meses

/-- La empresa paga por demorar un reintegro lo mismo que cobraría al
consumidor por demorar el pago del mismo monto. -/
theorem reciprocidad (c : CriterioDeMora) (m : Centavos) (t : Nat) :
    reintegroConRecargo c m t - m = recargoPorMora c m t := by
  simp only [reintegroConRecargo, Centavos] at *; omega

/-- Con un recargo del 1 % mensual, un reintegro de US$ 50 atrasado tres meses
se paga con US$ 1,50 más. -/
example : reintegroConRecargo ⟨1⟩ (usd 50) 3 = 5150 := by decide

/-! ## Arts. 37, 38 y 78: factura, reintegro y cobro durante la suspensión -/

/-- Art. 37: "Las facturas deberán ser entregadas al usuario con no menos de
diez días de anticipación a su vencimiento." -/
def facturaEntregadaATiempo (diasAntesDelVencimiento : Nat) : Bool :=
  decide (10 ≤ diasAntesDelVencimiento)

/-- Art. 38: si el servicio se interrumpe por causas imputables al proveedor,
"éste deberá reintegrar los valores cobrados por servicios no prestados,
dentro del plazo de 30 días, contados desde la fecha en que se realice el
reclamo." -/
def reintegroATiempo (diasDesdeElReclamo : Nat) : Bool := decide (diasDesdeElReclamo ≤ 30)

/-- Art. 78: el proveedor "no podrá efectuar cobro alguno por el mismo,
durante el tiempo en que se encuentre interrumpido y, en todo caso, estará
obligado a descontar o reembolsar al consumidor el valor del servicio pagado
y no devengado." Lo no devengado es la parte del período sin servicio, en
proporción a los días (I-1309). -/
def valorNoDevengado (pagado : Centavos) (diasDelPeriodo diasSinServicio : Nat) : Centavos :=
  pagado * min diasSinServicio diasDelPeriodo / diasDelPeriodo

/-- Nunca se devuelve más de lo pagado. -/
theorem noDevengado_le_pagado (p : Centavos) (n d : Nat) : valorNoDevengado p n d ≤ p := by
  unfold valorNoDevengado
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm n p]
      exact Nat.mul_le_mul_left p (Nat.min_le_right d n))

/-- Sin interrupción no hay nada que devolver. -/
theorem sin_interrupcion_nada (p : Centavos) (n : Nat) : valorNoDevengado p n 0 = 0 := by
  simp [valorNoDevengado]

/-- Un mes entero sin servicio se devuelve completo. -/
theorem mes_sin_servicio (p : Centavos) {n : Nat} (hn : 0 < n) : valorNoDevengado p n n = p := by
  simp [valorNoDevengado, Nat.mul_div_cancel p hn]

/-- Diez días sin agua en un mes de treinta, pagado en US$ 15: se devuelven
US$ 5. -/
example : valorNoDevengado (usd 15) 30 10 = usd 5 := by decide

/-! ## Art. 39: facturación de consumo excesivo -/

/-- El promedio mensual de seis planillas, redondeado hacia abajo (I-01). -/
def promedioDeSeisMeses (seisPlanillas : List Centavos) : Centavos := seisPlanillas.sum / 6

/-- Art. 39: si el consumidor considera excesiva una planilla, "podrá
cancelar únicamente un valor equivalente al promedio del consumo mensual de
los 6 meses inmediatamente anteriores." -/
def pagoConObjecion (seisAnteriores : List Centavos) : Centavos := promedioDeSeisMeses seisAnteriores

/-- Si las seis planillas anteriores son iguales, se paga esa misma cifra. -/
theorem promedio_constante (x : Centavos) : promedioDeSeisMeses (List.replicate 6 x) = x := by
  simp only [promedioDeSeisMeses, List.replicate, List.sum_cons, List.sum_nil, Centavos] at *
  omega

/-- Art. 39: el consumidor "debe presentar hasta dentro de los 10 días
posteriores al vencimiento de la factura o planilla, las correspondientes al
período de 6 meses inmediatos anteriores a la objetada." Si pide copias,
"el plazo anotado comenzará a correr desde la fecha en que se entreguen las
copias." Las fechas son números de día. -/
def objecionATiempo (diaDeVencimiento : Nat) (diaDeEntregaDeCopias : Option Nat)
    (diaDePresentacion : Nat) : Bool :=
  decide (diaDePresentacion ≤ diaDeEntregaDeCopias.getD diaDeVencimiento + 10)

/-- Pedir copias que llegan después del vencimiento nunca acorta el plazo. -/
theorem copias_no_acortan {v c p : Nat} (hc : v ≤ c) (h : objecionATiempo v none p = true) :
    objecionATiempo v (some c) p = true := by
  simp only [objecionATiempo, Option.getD, decide_eq_true_eq] at h ⊢
  omega

/-- Art. 39: "La empresa proveedora del servicio dispondrá de un plazo de
treinta días a partir del reclamo del usuario para acreditar que el consumo
facturado fue efectivamente realizado, en cuyo caso tendrá derecho a reclamar
el pago de la diferencia más los intereses legales correspondientes." Sin esa
prueba en plazo, no hay diferencia que cobrar. -/
def diferenciaACobrar (acreditadoEnTreintaDias : Bool) (pagado consumoFacturado
    interesesLegales : Centavos) : Centavos :=
  if acreditadoEnTreintaDias then consumoFacturado - pagado + interesesLegales else 0

/-- Art. 39: si lo pagado "excede del valor real de consumo, la empresa
otorgará un crédito idéntico a dicho exceso a favor del consumidor, el mismo
que deberá hacerse efectivo en la planilla inmediata posterior." -/
def creditoAFavor (pagado consumoReal : Centavos) : Centavos := pagado - consumoReal

/-- Con el crédito, el consumidor termina pagando exactamente el consumo
real. -/
theorem credito_cuadra {p r : Centavos} (h : r ≤ p) : p - creditoAFavor p r = r := by
  simp only [creditoAFavor, Centavos] at *; omega

/-- Seis planillas de US$ 28 a US$ 32 promedian US$ 30: eso se paga frente a
una planilla de US$ 90. -/
example : pagoConObjecion [usd 30, usd 32, usd 28, usd 31, usd 29, usd 30] = usd 30 := by decide

/-! ## Art. 40: rubros y base de la planilla -/

/-- Los rubros que pueden aparecer en una planilla. -/
inductive Rubro where
  | consumo
  | recargoLegal
  | cobroEstablecidoPorLey
  | perdidasDeLaEmpresa
  | otro
  deriving DecidableEq, Repr

/-- Art. 40: en la planilla "deberá constar exclusivamente el valor del
consumo respectivo, más los recargos legales pertinentes y cobros adicionales
establecidos expresamente por leyes." Las pérdidas imputables a la empresa no
se trasladan: "quedando prohibido el traslado de dichas pérdidas a las
planillas de los consumidores." -/
def rubroPermitido : Rubro → Bool
  | .consumo | .recargoLegal | .cobroEstablecidoPorLey => true
  | .perdidasDeLaEmpresa | .otro => false

/-- Art. 40: "Queda prohibido incluir en dichas planillas rubros adicionales
a los señalados." -/
def planillaValida (rubros : List Rubro) : Bool := rubros.all rubroPermitido

/-- Una planilla que traslada pérdidas de la empresa no es válida. -/
theorem perdidas_invalidan {rubros : List Rubro} (h : Rubro.perdidasDeLaEmpresa ∈ rubros) :
    planillaValida rubros = false := by
  simp only [planillaValida, List.all_eq_false]
  exact ⟨_, h, by decide⟩

/-- Cómo se calcula el consumo facturado. -/
inductive BaseDePlanilla where
  | medicionDirecta
  /-- Promedio por pérdida, daño o imposibilidad de acceder al medidor. -/
  | promedioPorFallaDelMedidor
  | estimacion
  deriving DecidableEq, Repr

/-- Art. 40: "queda prohibido el planillaje en base de sistemas diferentes a
la medición directa, tales como valores presuntivos o estimativos, con
excepción del sector rural que no disponga de instrumentos de medición." -/
def baseValida (base : BaseDePlanilla) (sectorRuralSinMedidor : Bool) : Bool :=
  match base with
  | .medicionDirecta | .promedioPorFallaDelMedidor => true
  | .estimacion => sectorRuralSinMedidor

/-- Art. 40: tras el daño del medidor, la planilla "podrá ser emitida por un
valor equivalente al promedio mensual de los 6 períodos inmediatamente
anteriores." Es el mismo promedio del Art. 39. -/
def planillaPorFallaDelMedidor (seisAnteriores : List Centavos) : Centavos :=
  promedioDeSeisMeses seisAnteriores

/-- Los Arts. 39 y 40 usan la misma cifra. -/
theorem arts_39_y_40_mismo_promedio (l : List Centavos) :
    planillaPorFallaDelMedidor l = pagoConObjecion l := rfl

/-- En la ciudad no se puede estimar. -/
example : baseValida .estimacion false = false := by decide

/-! ## Art. 91: telefonía sin redondeo -/

/-- Art. 91: las empresas de telefonía "bajo ningún concepto podrán aplicar
mecanismos de redondeo de tarifas; la facturación se hará por el tiempo real
de uso, expresado en minutos y segundos, según corresponda." -/
def facturaPorTiempoReal (segundos : Nat) (tarifaPorMinuto : Centavos) : Centavos :=
  segundos * tarifaPorMinuto / 60

/-- Lo que se cobraría redondeando cada llamada al minuto siguiente. -/
def facturaRedondeadaAlMinuto (segundos : Nat) (tarifaPorMinuto : Centavos) : Centavos :=
  (segundos + 59) / 60 * tarifaPorMinuto

/-- El redondeo nunca favorece al consumidor: por eso se prohíbe. -/
theorem redondeo_cobra_mas (s : Nat) (t : Centavos) :
    facturaPorTiempoReal s t ≤ facturaRedondeadaAlMinuto s t := by
  unfold facturaPorTiempoReal facturaRedondeadaAlMinuto
  apply Nat.div_le_of_le_mul
  have h : s ≤ 60 * ((s + 59) / 60) := by omega
  calc s * t ≤ 60 * ((s + 59) / 60) * t := Nat.mul_le_mul_right t h
    _ = 60 * ((s + 59) / 60 * t) := Nat.mul_assoc _ _ _

/-- Una llamada de 61 segundos a 10 centavos el minuto cuesta 10 centavos;
redondeada, costaría 20. -/
example : facturaPorTiempoReal 61 10 = 10 ∧ facturaRedondeadaAlMinuto 61 10 = 20 := by decide

/-! ## Art. 93: interés por mora -/

/-- Art. 93: "Cuando fuere procedente el cobro de intereses por mora en el
pago atrasado de facturas y planillas de servicios, el consumidor pagará el
interés legal por el tiempo efectivo de mora." Interés simple por los días de
atraso, con la tasa anual en puntos básicos y años de 365 días (I-1310). -/
def interesPorMora (monto : Centavos) (tasaAnualPuntosBasicos diasDeMora : Nat) : Centavos :=
  monto * tasaAnualPuntosBasicos * diasDeMora / (10000 * 365)

/-- Sin atraso no hay interés. -/
theorem sin_mora_sin_interes (m : Centavos) (t : Nat) : interesPorMora m t 0 = 0 := by
  simp [interesPorMora]

/-- Más días de atraso nunca dan menos interés. -/
theorem interes_monotono (m : Centavos) (t : Nat) {d e : Nat} (h : d ≤ e) :
    interesPorMora m t d ≤ interesPorMora m t e :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

/-- US$ 100 atrasados 73 días al 10 % anual: US$ 2 de interés. -/
example : interesPorMora (usd 100) 1000 73 = usd 2 := by decide

end LeyesEcuador.DefensaConsumidor
