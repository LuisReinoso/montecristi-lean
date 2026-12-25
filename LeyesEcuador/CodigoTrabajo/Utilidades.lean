import LeyesEcuador.CodigoTrabajo.Remuneraciones
import LeyesEcuador.CodigoTrabajo.Salarios
import LeyesEcuador.CodigoTrabajo.PoliticaSalarial

/-!
# Participación en utilidades: reglas complementarias (Código del Trabajo, Arts. 98 a 109)

Autor: Daniel Sánchez

`Remuneraciones.lean` calcula el 15 % y su reparto (Art. 97). Aquí van las
reglas que lo rodean: quién no participa, la base de las reservas, las
empresas de actividades complementarias, las empresas vinculadas, los plazos
de pago y los depósitos, las multas, los anticipos y las garantías.

Todo plazo "de N días" se cuenta hasta el día N inclusive (I-95). El Art. 97.1
(tope de veinticuatro salarios básicos) no se formaliza: ver I-96.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 98: no tendrán derecho a utilidades -/

/-- Art. 98, inciso 1: "Los trabajadores que percibieren sobresueldos o
gratificaciones cuyo monto fuere igual o excediere al porcentaje que se fija,
no tendrán derecho a participar en el reparto individual de las utilidades."
Art. 98, inciso 2: "Si fueren menores, tendrán derecho a la diferencia."

El "porcentaje que se fija" es la parte individual que le tocaría del reparto
(I-93). -/
def participacionConGratificaciones (parteIndividual gratificaciones : Centavos) :
    Centavos :=
  parteIndividual - gratificaciones

/-- Con gratificaciones iguales o mayores a su parte, no participa. -/
theorem gratificaciones_igualan_o_exceden (parte g : Nat) (h : parte ≤ g) :
    participacionConGratificaciones parte g = 0 := by
  show parte - g = 0
  omega

/-- Con gratificaciones menores, recibe la diferencia y, sumada a ellas, su
parte completa. -/
theorem gratificaciones_menores_diferencia (parte g : Nat) (h : g ≤ parte) :
    participacionConGratificaciones parte g + g = parte := by
  show parte - g + g = parte
  omega

/-- Nunca recibe más que su parte. -/
theorem participacion_no_excede_parte (parte g : Nat) :
    participacionConGratificaciones parte g ≤ parte := by
  show parte - g ≤ parte
  omega

example : participacionConGratificaciones 50000 20000 = 30000 := by decide
example : participacionConGratificaciones 50000 50000 = 0 := by decide

/-! ## Art. 99: deducción previa del quince por ciento -/

/-- Art. 99: las reservas y participaciones similares "se aplicarán luego de
deducido el quince por ciento correspondiente a participación de utilidades".
La base de esos porcentajes es la utilidad líquida menos el 15 %. -/
def baseParaReservas (utilidadLiquida : Centavos) : Centavos :=
  utilidadLiquida - participacionTotal utilidadLiquida

/-- La reserva se calcula sobre la base ya deducida. -/
def reservaSobreUtilidad (porcentajeDeReserva : Nat) (utilidadLiquida : Centavos) :
    Centavos :=
  porcentaje porcentajeDeReserva (baseParaReservas utilidadLiquida)

/-- Deducir primero el 15 % nunca aumenta la reserva. -/
theorem reserva_no_crece_con_deduccion (p : Nat) (u : Nat) :
    reservaSobreUtilidad p u ≤ porcentaje p u := by
  show (u - u * 15 / 100) * p / 100 ≤ u * p / 100
  have : u - u * 15 / 100 ≤ u := Nat.sub_le _ _
  exact Nat.div_le_div_right (Nat.mul_le_mul_right p this)

/-- Con US$ 1.000,00 de utilidad y una reserva del 10 %, la base es US$ 850,00
y la reserva US$ 85,00. -/
example : reservaSobreUtilidad 10 (usd 1000) = usd 85 := by decide

/-! ## Art. 100: empresas de actividades complementarias -/

/-- Art. 100, inciso 1: "Las personas trabajadoras de estas empresas, de
acuerdo con su tiempo anual de servicios continuos o discontinuos,
participarán del porcentaje legal de las utilidades líquidas de las empresas
usuarias, en cuyo provecho se realiza la obra o se presta el servicio."

Art. 100, inciso 2: las utilidades que correspondan a esas personas "serán
entregadas en su totalidad a esta última, a fin de que sean repartidas entre
todos sus trabajadores, y de acuerdo a su tiempo de servicio en la empresa de
actividades complementarias". `diasDeServicio` es el tiempo de cada
trabajador. -/
def repartoDeActividadesComplementarias (valorDeLaUsuaria : Centavos)
    (diasDeServicio : List Nat) : List Centavos :=
  repartir valorDeLaUsuaria diasDeServicio

/-- Art. 100, inciso 3: "No se aplicará lo prescrito en los incisos
precedentes, cuando se trate de personas trabajadoras de empresas que prestan
servicios técnicos especializados respecto de las empresas receptoras de
dichos servicios." Y: "De comprobarse vinculación con una empresa prestadora
de servicios técnicos especializados y la usuaria de estos servicios, se
procederá en la forma prescrita en los incisos anteriores." -/
def aplicaRepartoDeComplementarias (serviciosTecnicosEspecializados vinculada : Bool) :
    Bool :=
  !serviciosTecnicosEspecializados || vinculada

/-- Lo que se reparte entre las personas trabajadoras no supera el valor que
entregó la usuaria. -/
theorem complementarias_no_exceden (v : Centavos) (ds : List Nat) :
    (repartoDeActividadesComplementarias v ds).sum ≤ v :=
  repartir_sum_le v ds

/-- Un servicio técnico especializado independiente queda fuera; si hay
vinculación, vuelve a aplicarse. -/
theorem tecnico_independiente_fuera :
    aplicaRepartoDeComplementarias true false = false := by decide

theorem tecnico_vinculado_dentro :
    aplicaRepartoDeComplementarias true true = true := by decide

/-! ## Art. 101: exoneración del pago de utilidades -/

/-- Art. 101: "Quedan exonerados del pago de la participación en las utilidades
los artesanos respecto de sus operarios y aprendices." -/
def exoneradoDePagarUtilidades (esArtesano esOperarioOAprendiz : Bool) : Bool :=
  esArtesano && esOperarioOAprendiz

/-! ## Art. 102: las utilidades no se consideran remuneración -/

/-- Art. 102: "La participación en las utilidades líquidas de las empresas, que
perciban los trabajadores, no se considerarán como parte de la remuneración
para los efectos de pago de aportes al Instituto Ecuatoriano de Seguridad
Social, ni para la determinación del fondo de reserva y jubilación."

Tampoco cuentan para las indemnizaciones ni las vacaciones (Arts. 95 y 71), ni pagan
impuesto a la renta. Art. 108: "no está sujeta a gravamen tributario de ninguna
clase". -/
def utilidadesComputanPara : Efecto → Bool := fun _ => false

/-- Las utilidades no cuentan para los tres efectos del Art. 102. -/
theorem utilidades_no_computan_art102 :
    utilidadesComputanPara .aporteIess = false ∧
    utilidadesComputanPara .fondoDeReserva = false ∧
    utilidadesComputanPara .jubilacion = false := ⟨rfl, rfl, rfl⟩

/-- Para las indemnizaciones, el Art. 95 también las excluye. -/
theorem utilidades_no_cuentan_en_indemnizacion (r : Retribuciones) (x : Centavos) :
    remuneracionArt95 { r with utilidadesLegales := x } = remuneracionArt95 r :=
  rfl

/-! ## Art. 103.1: empresas vinculadas -/

/-- Art. 103.1: "Para efectos de responsabilidades laborales se considerarán
empresas vinculadas a las personas naturales, jurídicas, patrimonios
autónomos y otras modalidades de asociación previstas en la ley, domiciliadas
en el Ecuador, en las que una de ellas participe directamente en el capital de
la otra en al menos un porcentaje equivalente al 25% del mismo". Y: "El
porcentaje anteriormente señalado admitirá prueba en contrario por parte de
las correspondientes empresas." -/
def empresasVinculadas (participacionEnElCapital : Nat) (pruebaEnContrario : Bool) :
    Bool :=
  25 ≤ participacionEnElCapital && !pruebaEnContrario

/-- Art. 103.1: "Los obligados subsidiarios responderán, de forma proporcional
a su participación en el capital de la empresa en relación con las
obligaciones patronales, y no solo hasta el límite de sus aportes." -/
def responsabilidadSubsidiaria (obligacion : Centavos) (participacionEnElCapital : Nat) :
    Centavos :=
  obligacion * participacionEnElCapital / 100

/-- Una participación del 25 % o más, sin prueba en contrario, vincula. -/
theorem veinticinco_por_ciento_vincula (p : Nat) (h : 25 ≤ p) :
    empresasVinculadas p false = true := by
  simp [empresasVinculadas, h]

/-- Con participación de hasta el cien por ciento no se responde más que por
la obligación. -/
theorem subsidiaria_no_excede (o : Centavos) {p : Nat} (h : p ≤ 100) :
    responsabilidadSubsidiaria o p ≤ o := by
  show o * p / 100 ≤ o
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm 100]
  exact Nat.mul_le_mul_left o h

example : empresasVinculadas 24 false = false := by decide
example : empresasVinculadas 25 false = true := by decide
example : responsabilidadSubsidiaria (usd 10000) 30 = usd 3000 := by decide

/-! ## Art. 104: determinación de utilidades -/

/-- Art. 104, inciso 3: "la parte empleadora o quien se encuentre obligado a
cumplir con dicho pago respecto de las personas trabajadoras y de las ex
trabajadoras, en un término de treinta días contados a partir de la
notificación de la orden del Ministerio rector del trabajo pagará dichos
valores". -/
def pagoDeOrdenDelMinisterioEnPlazo (diasDesdeLaNotificacion : Nat) : Bool :=
  diasDesdeLaNotificacion ≤ 30

/-! ## Art. 105: plazo para pago de utilidades -/

/-- Días de cada mes; febrero tiene 29 en año bisiesto. -/
def diasDelMes (bisiesto : Bool) : Nat → Nat
  | 2 => if bisiesto then 29 else 28
  | 4 => 30
  | 6 => 30
  | 9 => 30
  | 11 => 30
  | _ => 31

/-- Número de día dentro del año (1 de enero es el día 1). -/
def diaDelAnio (bisiesto : Bool) (mes dia : Nat) : Nat :=
  ((List.range (mes - 1)).map (fun i => diasDelMes bisiesto (i + 1))).sum + dia

/-- Art. 105, inciso 1: "La parte que corresponde individualmente a los
trabajadores por utilidades se pagará dentro del plazo de quince días,
contados a partir de la fecha de liquidación de utilidades, que deberá
hacerse hasta el 31 de marzo de cada año." -/
def liquidacionEnPlazo (bisiesto : Bool) (diaDeLiquidacion : Nat) : Bool :=
  diaDeLiquidacion ≤ diaDelAnio bisiesto 3 31

def pagoDeUtilidadesEnPlazo (diaDeLiquidacion diaDePago : Nat) : Bool :=
  diaDePago ≤ diaDeLiquidacion + 15

/-- Con la liquidación y el pago a tiempo, el pago cae a más tardar el 15 de
abril. -/
theorem pago_a_mas_tardar_15_de_abril (b : Bool) (l p : Nat)
    (hl : liquidacionEnPlazo b l = true) (hp : pagoDeUtilidadesEnPlazo l p = true) :
    p ≤ diaDelAnio b 3 31 + 15 := by
  simp only [liquidacionEnPlazo, pagoDeUtilidadesEnPlazo, decide_eq_true_eq] at hl hp
  omega

/-- El 15 de abril es el día 105 en un año común y el 106 en uno bisiesto. -/
theorem quince_de_abril : diaDelAnio false 4 15 = 105 ∧ diaDelAnio true 4 15 = 106 := by
  decide

example : liquidacionEnPlazo false 90 = true := by decide
example : liquidacionEnPlazo false 91 = false := by decide
example : liquidacionEnPlazo true 91 = true := by decide

/-! ## Art. 105.1: utilidades en acciones -/

/-- Art. 105.1: "Previo acuerdo del trabajador y del patrono, todo o parte de
las utilidades que le corresponde al trabajador, podrán ser canceladas en
acciones de la empresa a la que presta sus servicios, siempre que tal empresa
se encuentre registrada en una Bolsa de Valores y cumpla con el protocolo para
el cumplimiento de ética empresarial definida por el Estado y los requisitos
previstos en el Reglamento al Código de la Producción, Comercio e
Inversiones." -/
def utilidadesPagablesEnAcciones (hayAcuerdo registradaEnBolsa cumpleProtocolo
    cumpleReglamento : Bool) : Bool :=
  hayAcuerdo && registradaEnBolsa && cumpleProtocolo && cumpleReglamento

/-- Sin acuerdo del trabajador no se pagan en acciones. -/
theorem sin_acuerdo_no_hay_acciones (b p r : Bool) :
    utilidadesPagablesEnAcciones false b p r = false := rfl

/-! ## Art. 106: utilidades no cobradas -/

/-- Art. 106, inciso 1: "Si hubiere utilidades no cobradas por las personas
trabajadoras o ex trabajadoras, la parte empleadora las depositará a beneficio
de estos en una cuenta del Sistema Financiero Nacional, a más tardar, dentro de
los treinta días siguientes a la fecha en que debió efectuarse el pago". -/
def depositoBancarioEnPlazo (diasDesdeQueDebioPagarse : Nat) : Bool :=
  diasDesdeQueDebioPagarse ≤ 30

/-- Art. 106, inciso 2: "Si transcurrido un año del depósito, la persona
trabajadora o ex trabajadora no hubiere efectuado el cobro, la parte
empleadora, en el plazo de quince (15) días, depositará los valores no
cobrados en la cuenta que el Instituto Ecuatoriano de Seguridad Social
establezca para el efecto". Un año tiene 365 días (I-02). -/
def debeTrasladarseAlIess (diasDesdeElDeposito : Nat) : Bool :=
  365 ≤ diasDesdeElDeposito

def trasladoAlIessEnPlazo (diasDesdeCumplirseElAnio : Nat) : Bool :=
  diasDesdeCumplirseElAnio ≤ 15

/-- Art. 106, inciso 3: "La parte empleadora será sancionada por el retardo en
los depósitos de estos valores con el duplo de la cantidad no depositada, para
lo cual la autoridad administrativa de trabajo competente hará uso de su
facultad coactiva." -/
def sancionPorRetardoEnDepositos (noDepositado : Centavos) : Centavos :=
  2 * noDepositado

/-- La sanción es el doble de lo no depositado. -/
theorem sancion_duplo (x : Nat) :
    sancionPorRetardoEnDepositos x = x + x := by
  show 2 * x = x + x
  omega

example : depositoBancarioEnPlazo 30 = true := by decide
example : depositoBancarioEnPlazo 31 = false := by decide
example : debeTrasladarseAlIess 364 = false := by decide

/-! ## Art. 107: sanción por declaración falsa de utilidades -/

/-- Art. 107, inciso 1: "El Ministro de Trabajo y Empleo, sancionará con multa
de diez a veinte salarios mínimos vitales, según la capacidad económica, a la
empresa en la que se comprobare, previa fiscalización del Servicio de Rentas
Internas, la falsedad imputable a dolo en los datos respecto a utilidades, o el
empleo de procedimientos irregulares para eludir la entrega del porcentaje o
para disminuir la cuantía del mismo."

El salario mínimo vital general es de US$ 4,00 (Art. 133). -/
def multaPorDeclaracionFalsa (salariosMinimosVitales : Nat) : Centavos :=
  salariosMinimosVitales * salarioMinimoVitalGeneral

def multaPorDeclaracionFalsaValida (salariosMinimosVitales : Nat) : Bool :=
  10 ≤ salariosMinimosVitales && salariosMinimosVitales ≤ 20

/-- La multa va de US$ 40,00 a US$ 80,00. -/
theorem multa_declaracion_falsa_entre_40_y_80 (n : Nat)
    (h : multaPorDeclaracionFalsaValida n = true) :
    usd 40 ≤ multaPorDeclaracionFalsa n ∧ multaPorDeclaracionFalsa n ≤ usd 80 := by
  simp only [multaPorDeclaracionFalsaValida, Bool.and_eq_true,
    decide_eq_true_eq] at h
  simp only [multaPorDeclaracionFalsa, salarioMinimoVitalGeneral, usd, Centavos]
  omega

/-- Art. 107, inciso 2: "El producto de esas multas se acumulará al quince por
ciento de utilidades, en la forma que se ordena en el artículo 97 de este
Código." El fondo que se reparte es el 15 % más las multas. -/
def fondoConMultas (utilidadLiquida multas : Centavos) : Centavos :=
  participacionTotal utilidadLiquida + multas

theorem fondo_con_multas_ge (u m : Nat) : participacionTotal u ≤ fondoConMultas u m := by
  exact Nat.le_add_right _ _

/-! ## Art. 108: anticipo de utilidades e impuesto a la renta -/

/-- Art. 108, inciso 1: "Las empresas pueden conceder anticipos a sus
trabajadores para imputarlos al quince por ciento de las utilidades líquidas."
Lo que falta por repartir es el 15 % menos los anticipos. -/
def utilidadPendiente (utilidadLiquida anticipos : Centavos) : Centavos :=
  participacionTotal utilidadLiquida - anticipos

/-- Art. 108, inciso 2: "La participación en las utilidades a que tienen
derecho los trabajadores no se considerará como renta particular y no está
sujeta a gravamen tributario de ninguna clase." -/
def gravamenSobreUtilidadesDelTrabajador (_utilidad : Centavos) : Centavos := 0

/-- Los anticipos y lo pendiente suman el 15 % mientras no se pase de él. -/
theorem anticipos_mas_pendiente (u a : Nat) (h : a ≤ participacionTotal u) :
    a + utilidadPendiente u a = participacionTotal u := by
  show a + (participacionTotal u - a) = participacionTotal u
  omega

/-! ## Art. 109: garantías en la participación de utilidades -/

/-- Art. 109: "La participación en las utilidades de las empresas, que perciban
los trabajadores, tendrá las mismas garantías que tiene la remuneración." Es
inembargable salvo por pensiones alimenticias, como la remuneración (Arts. 91
y 328). -/
def utilidadEmbargable (a : Acreedor) : Bool := remuneracionEmbargable a

theorem utilidad_embargable_solo_por_alimentos (a : Acreedor) :
    utilidadEmbargable a = true ↔ a = .pensionAlimenticia := by
  cases a <;> simp [utilidadEmbargable, remuneracionEmbargable]

end LeyesEcuador.CodigoTrabajo
