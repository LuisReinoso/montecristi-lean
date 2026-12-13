import LeyesEcuador.CodigoTrabajo.Decimos
import LeyesEcuador.CodigoTrabajo.FondoReserva
import LeyesEcuador.Constitucion.Trabajo

/-!
# Remuneración unificada, décimos, fondos de reserva y pensiones (LOSEP, Arts. 96 a 99, 107, 108, 110, 118, 124, 126, 135 y 136)

Autor: Daniel Sánchez

La remuneración mensual unificada, los décimos tercero y cuarto, el fondo de
reserva, el pago proporcional de un mes, la inembargabilidad, el viático por
residencia, la subrogación y las pensiones vitalicias de los ex presidentes.
Un mes tiene treinta días (I-09).

Las fórmulas del décimo tercero y del fondo de reserva son las del Código del
Trabajo y se prueban iguales; las fechas de pago acumulado son otras. La
inembargabilidad del Art. 118 es la regla del Art. 328 de la Constitución, y
la aplicación favorable del artículo innumerado tras el Art. 4.1 es la del
Art. 326.3.
-/

namespace LeyesEcuador.LOSEP

open Constitucion

/-! ## Artículo innumerado después del Art. 4.1: aplicación favorable -/

/-- `innumerado-tras-4.1-2` Art. 4.1, segundo artículo innumerado siguiente: "En caso de duda
sobre el alcance de las disposiciones de esta Ley, las y los funcionarios
judiciales y administrativos las aplicarán en el sentido más favorable a las
y los servidores públicos." Cada lectura posible se representa por lo que
pagaría al servidor. -/
def aplicacionFavorable (lecturas : List Centavos) : Centavos := masFavorable lecturas

/-- Es el principio del Art. 326.3 de la Constitución. -/
theorem favorable_conforme_art326 (ls : List Centavos) :
    aplicacionFavorable ls = masFavorable ls := rfl

/-- Las dos lecturas del Art. 129 (I-909) dan, con la regla favorable, la del
modelo: veinte salarios básicos más con 25 años de servicio. -/
example : aplicacionFavorable [usd 354 * 105, usd 354 * 125] = usd 354 * 125 := by decide

/-! ## Art. 96: remuneración mensual unificada -/

/-- Conceptos de ingreso de una servidora o servidor. -/
inductive Concepto where
  | sueldo
  | decimoTercero
  | decimoCuarto
  /-- Viáticos, subsistencias, dietas, horas suplementarias y extraordinarias. -/
  | viaticosDietasYHorasExtra
  | fondoDeReserva
  | subrogacionOEncargo
  | honorariosPorCapacitacion
  | remuneracionVariable
  | gastosDeResidencia
  | bonificacionGeografica
  /-- Otro ingreso anual presupuestado. -/
  | otroPresupuestado
  deriving Repr, DecidableEq

/-- Art. 96: "En esta remuneración mensual unificada no se sumarán aquellos
ingresos que correspondan a los siguientes conceptos". -/
def seSumaALaRemuneracion : Concepto → Bool
  | .sueldo => true
  | .otroPresupuestado => true
  | _ => false

/-- Art. 96: la remuneración mensual unificada "resulta de dividir para doce
la suma de todos los ingresos anuales" a que se tenga derecho y que estén
presupuestados. Ingresos del año con su concepto. -/
def remuneracionMensualUnificada (ingresosAnuales : List (Concepto × Centavos)) : Centavos :=
  ((ingresosAnuales.filter (seSumaALaRemuneracion ·.1)).map (·.2)).sum / 12

/-- Las horas extra no cambian la remuneración mensual unificada. -/
theorem horas_extra_no_cuentan (is : List (Concepto × Centavos)) (x : Centavos) :
    remuneracionMensualUnificada ((.viaticosDietasYHorasExtra, x) :: is) =
      remuneracionMensualUnificada is := by
  simp [remuneracionMensualUnificada, seSumaALaRemuneracion]

example : remuneracionMensualUnificada
    [(.sueldo, usd 14400), (.decimoTercero, usd 1200), (.fondoDeReserva, usd 1200)] =
    usd 1200 := by decide

/-! ## Art. 97: décima tercera remuneración -/

/-- Art. 97: los servidores "tienen derecho a percibir la doceava parte del
valor de su remuneración, adicional a la que recibe mensualmente." -/
def decimoTerceroMensual (remuneracionMes : Centavos) : Centavos := remuneracionMes / 12

/-- Es la fórmula del Art. 111 del Código del Trabajo. -/
theorem decimo_tercero_igual_codigo (r : Centavos) :
    decimoTerceroMensual r = CodigoTrabajo.decimoTerceroMensual r := rfl

/-- Art. 97: "A pedido escrito de la servidora o el servidor público, este
valor podrá recibirse de forma acumulada, hasta el 20 de diciembre de cada
año." -/
def decimoTerceroAcumuladoEnPlazo (mes dia : Nat) : Bool :=
  CodigoTrabajo.fechaNoPosterior mes dia 12 20

/-- La fecha del servicio público es anterior a la del Código (24 de
diciembre): un pago a tiempo según la LOSEP lo es también según el Código. -/
theorem decimo_tercero_antes_que_codigo (m d : Nat) (h : decimoTerceroAcumuladoEnPlazo m d = true) :
    CodigoTrabajo.decimoTerceroAcumuladoEnPlazo m d = true := by
  simp only [decimoTerceroAcumuladoEnPlazo, CodigoTrabajo.decimoTerceroAcumuladoEnPlazo,
    CodigoTrabajo.fechaNoPosterior, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h ⊢
  omega

example : decimoTerceroAcumuladoEnPlazo 12 22 = false ∧
    CodigoTrabajo.decimoTerceroAcumuladoEnPlazo 12 22 = true := ⟨rfl, rfl⟩

/-! ## Art. 98: décima cuarta remuneración -/

/-- Art. 98: "una bonificación adicional anual equivalente a una
remuneración básica unificada vigente a la fecha de pago, que será cancelada
proporcionalmente de forma mensual." Lo acumulado por los días trabajados en
un año de 360 días, como en el Código (I-14). -/
def decimoCuarto (salarioBasico : Centavos) (diasTrabajados : Nat) : Centavos :=
  salarioBasico * diasTrabajados / 360

/-- Es la fórmula del Art. 113 del Código del Trabajo. -/
theorem decimo_cuarto_igual_codigo (s : Centavos) (d : Nat) :
    decimoCuarto s d = CodigoTrabajo.decimoCuarto s d := rfl

/-- Art. 98: "Para el caso de las servidoras y servidores públicos del Régimen
Especial de Galápagos se pagará una remuneración básica unificada
multiplicada por la diferencia del índice de precios al consumidor con
respecto a los precios del Ecuador continental." El índice se recibe en
puntos porcentuales sobre el continente (100 = mismo nivel de precios). -/
def decimoCuartoGalapagos (salarioBasico : Centavos) (indiceRespectoDelContinente : Nat) :
    Centavos :=
  salarioBasico * indiceRespectoDelContinente / 100

/-- Art. 98: el décimo cuarto acumulado se paga "hasta el 15 de abril de cada
año en las regiones de la costa e insular; y, hasta el 15 de agosto en las
regiones de la Sierra y Amazonía." -/
def fechaLimiteDecimoCuarto : CodigoTrabajo.Region → Nat × Nat
  | .costa => (4, 15)
  | .insular => (4, 15)
  | .sierra => (8, 15)
  | .amazonica => (8, 15)

/-- En la Sierra y la Amazonía la fecha es la del Código; en la Costa y
Galápagos, el servicio público paga un mes después (el Código dice 15 de
marzo). -/
theorem fecha_decimo_cuarto_vs_codigo :
    fechaLimiteDecimoCuarto .sierra = CodigoTrabajo.fechaLimiteDecimoCuarto .sierra ∧
      fechaLimiteDecimoCuarto .amazonica = CodigoTrabajo.fechaLimiteDecimoCuarto .amazonica ∧
      (fechaLimiteDecimoCuarto .costa).1 = (CodigoTrabajo.fechaLimiteDecimoCuarto .costa).1 + 1 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Art. 99: fondos de reserva -/

/-- Art. 99: los servidores "tienen derecho a recibir anualmente y a partir
del segundo año por concepto de fondos de reserva una remuneración mensual
unificada del servidor equivalente a la que perciba". Se lee como el Art. 196
del Código: un mes por cada año completo después del primero (I-122). -/
def fondoDeReserva (remuneracion : Centavos) (diasDeServicio : Nat) : Centavos :=
  (diasDeServicio / 365 - 1) * remuneracion

theorem fondo_igual_codigo (r : Centavos) (d : Nat) :
    fondoDeReserva r d = CodigoTrabajo.fondoDeReserva r d := rfl

/-! ## Arts. 107, 108 y 110: pago proporcional -/

/-- Art. 107: "La remuneración se pagará desde el primer día del mes siguiente
al de la fecha de registro del nombramiento o contrato, salvo el caso en que
éste se haya llevado a cabo el primer día hábil del mes." Y para el nivel
jerárquico superior, "desde el día en que inicie el ejercicio efectivo de sus
funciones." `true` si el primer mes se paga por la remuneración. -/
def primerMesConRemuneracion (registroElPrimerDiaHabil jerarquicoSuperior : Bool) : Bool :=
  registroElPrimerDiaHabil || jerarquicoSuperior

/-- Art. 110: las remuneraciones "serán fraccionables dentro de un mismo mes
entre dos personas, por lo que el servidor cesante percibirá la remuneración
íntegra por los días efectivamente laborados del mes en que se produzca la
separación." Art. 108: el pago a quien entra después del primer día hábil
"será proporcional al tiempo efectivamente trabajado". Mes de treinta días
(I-09). -/
def pagoProporcional (remuneracion : Centavos) (diasLaborados : Nat) : Centavos :=
  remuneracion * diasLaborados / 30

/-- Si dos personas se reparten un mes, entre las dos no cobran más de una
remuneración. -/
theorem mes_fraccionado_no_excede (r : Centavos) (a b : Nat) (h : a + b ≤ 30) :
    pagoProporcional r a + pagoProporcional r b ≤ r := by
  simp only [pagoProporcional]
  have h1 := div_add_div_le (r * a) (r * b) 30
  have h2 : r * a + r * b ≤ r * 30 := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left r h
  have h3 : (r * a + r * b) / 30 ≤ r * 30 / 30 := Nat.div_le_div_right h2
  rw [Nat.mul_div_cancel r (by decide)] at h3
  exact Nat.le_trans h1 h3

example : pagoProporcional (usd 1200) 10 = usd 400 := by decide

/-! ## Art. 118: inembargabilidad -/

/-- Art. 118: "Los valores de remuneraciones y pensiones de las servidoras y
servidores sujetos a esta Ley, son intransferibles e inembargables, excepto
para el pago de alimentos debidos por ley." -/
def remuneracionEmbargablePorLOSEP : Acreedor → Bool
  | .pensionAlimenticia => true
  | .otro => false

/-- Es la regla del Art. 328 de la Constitución. -/
theorem art118_conforme_art328 (a : Acreedor) :
    remuneracionEmbargablePorLOSEP a = remuneracionEmbargable a := by
  cases a <;> rfl

/-- Art. 118: "Se prohíbe toda clase de descuentos de las remuneraciones de
la servidora o servidor público, que no sean expresamente autorizados por
éste o por la ley." -/
def descuentoPermitido (autorizadoPorElServidor autorizadoPorLaLey : Bool) : Bool :=
  autorizadoPorElServidor || autorizadoPorLaLey

/-! ## Arts. 124 y 126: viático por residencia y subrogación -/

/-- Art. 124: el viático por gastos de residencia "no podrá superar los tres
salarios básicos unificados por mes para los trabajadores en general del
sector privado". -/
def viaticoDeResidenciaValido (viatico salarioBasico : Centavos) : Bool :=
  decide (viatico ≤ 3 * salarioBasico)

/-- Con el salario básico de 2026 (US$ 482), el tope es US$ 1.446. -/
example : viaticoDeResidenciaValido (usd 1446) (usd 482) = true := by decide
example : viaticoDeResidenciaValido (usd 1447) (usd 482) = false := by decide

/-- Art. 126: quien subroga un puesto del nivel jerárquico superior "recibirá
la diferencia de la remuneración mensual unificada que corresponda al
subrogado, durante el tiempo que dure el reemplazo". Diferencia mensual. -/
def pagoPorSubrogacion (remuneracionPropia remuneracionDelSubrogado : Centavos) : Centavos :=
  remuneracionDelSubrogado - remuneracionPropia

/-- Con la subrogación, el servidor cobra lo del puesto que subroga (o lo
suyo, si era mayor). -/
theorem subrogacion_completa (p s : Centavos) :
    p + pagoPorSubrogacion p s = max p s := by
  simp only [pagoPorSubrogacion, Centavos]
  omega

/-! ## Arts. 135 y 136: pensiones vitalicias -/

/-- Art. 135: "Se fija una pensión vitalicia mensual equivalente al setenta y
cinco por ciento de la remuneración vigente, a favor de las y los señores ex
Presidentes y Vicepresidentes Constitucionales de la República". Se
exceptúa a quienes "no hubiesen concluido el período para el que fueron
electos por haber sido cesados" o hayan sido sentenciados por los delitos que
nombra (sentencias ejecutoriadas, según la Corte Constitucional). -/
def pensionVitalicia (remuneracionVigente : Centavos) (cesado sentenciado : Bool) : Centavos :=
  if cesado || sentenciado then 0 else porcentaje 75 remuneracionVigente

/-- La pensión nunca supera la remuneración del cargo. -/
theorem pension_le_remuneracion (r : Centavos) (c s : Bool) : pensionVitalicia r c s ≤ r := by
  simp only [pensionVitalicia, porcentaje, Centavos]
  split <;> omega

/-- Art. 135: el Vicepresidente que asume la Presidencia y concluye el
período "tendrá derecho a la pensión establecida en este título,
correspondiente a la del Presidente de la República." Remuneración que sirve
de base. -/
def baseDeLaPension (remuneracionPresidente remuneracionVicepresidente : Centavos)
    (fuePresidente asumioYConcluyo : Bool) : Centavos :=
  if fuePresidente || asumioYConcluyo then remuneracionPresidente
  else remuneracionVicepresidente

/-- Quién recibe la pensión al fallecer el beneficiario. -/
inductive Heredero where
  | conyugeOConviviente
  | hijoMenorODiscapacitadoSevero
  | otro
  deriving Repr, DecidableEq

/-- Art. 136: "El mismo derecho se reconocerá a favor del cónyuge o
conviviente en unión de hecho legalmente reconocido". "A falta del cónyuge o
conviviente, se harán acreedores a tal beneficio, los hijos menores de edad o
mayores de edad con discapacidades severas". -/
def heredaLaPension (h : Heredero) (hayConyugeOConviviente : Bool) : Bool :=
  match h with
  | .conyugeOConviviente => true
  | .hijoMenorODiscapacitadoSevero => !hayConyugeOConviviente
  | .otro => false

/-- Con cónyuge vivo, los hijos no heredan la pensión. -/
theorem conyuge_desplaza_hijos :
    heredaLaPension .hijoMenorODiscapacitadoSevero true = false := rfl

end LeyesEcuador.LOSEP
