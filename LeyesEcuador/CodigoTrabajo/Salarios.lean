import LeyesEcuador.Constitucion.Trabajo

/-!
# Pago y garantías de la remuneración (Código del Trabajo, Arts. 79, 82 a 85, 89 a 92, 94 y 95)

Autor: Daniel Sánchez

Igualdad de remuneración, jornadas parciales, plazos y anticipos, retención,
inembargabilidad, recargos por mora y qué cuenta como remuneración para las
indemnizaciones (Art. 95). El dinero va en centavos y los plazos en días.

Todo plazo "de N días" se cuenta hasta el día N inclusive (I-95).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 79: igualdad de remuneración -/

/-- Lo que se compara entre dos puestos para saber si son de igual valor. -/
structure ComparacionDePuestos where
  /-- "la naturaleza de las funciones o tareas efectivamente encomendadas" -/
  funciones : Bool
  /-- "las condiciones profesionales o de formación exigidas para su
  ejercicio" -/
  formacion : Bool
  /-- "los factores estrictamente relacionados con su desempeño" -/
  desempeno : Bool
  /-- "las condiciones laborales en las que dichas actividades se llevan a
  cabo" -/
  condiciones : Bool
  deriving Repr

/-- Art. 79: "Un trabajo se considerará de igual valor a otro cuando la
naturaleza de las funciones o tareas efectivamente encomendadas, las
condiciones profesionales o de formación exigidas para su ejercicio, los
factores estrictamente relacionados con su desempeño y las condiciones
laborales en las que dichas actividades se llevan a cabo sean
equivalentes". -/
def esIgualValor (c : ComparacionDePuestos) : Bool :=
  c.funciones && c.formacion && c.desempeno && c.condiciones

/-- Art. 79: "A trabajo de igual valor corresponde igual remuneración." Dos
puestos de igual valor cumplen la regla si cobran lo mismo; si no son de igual
valor, la regla no dice nada. -/
def cumpleIgualdadDeRemuneracion (c : ComparacionDePuestos)
    (remuneracionA remuneracionB : Centavos) : Bool :=
  !esIgualValor c || remuneracionA == remuneracionB

/-- Dos puestos de igual valor que cobran distinto incumplen el Art. 79. -/
theorem igual_valor_distinta_remuneracion (c : ComparacionDePuestos)
    (h : esIgualValor c = true) (a b : Centavos) (hne : a ≠ b) :
    cumpleIgualdadDeRemuneracion c a b = false := by
  simp [cumpleIgualdadDeRemuneracion, h, hne]

/-- Si los puestos no son equivalentes en algún factor, el Art. 79 no obliga a
igualar. -/
theorem distinto_valor_sin_obligacion (c : ComparacionDePuestos)
    (h : esIgualValor c = false) (a b : Centavos) :
    cumpleIgualdadDeRemuneracion c a b = true := by
  simp [cumpleIgualdadDeRemuneracion, h]

/-! ## Art. 82: jornadas parciales -/

/-- Art. 82, inciso 1: "En todo contrato de trabajo se estipulará el pago de la
remuneración por horas o días, si las labores del trabajador no fueran
permanentes o se trataren de tareas periódicas o estacionales; y, por semanas
o mensualidades, si se tratare de labores estables y continuas." -/
inductive PeriodoDePago where
  | horas
  | dias
  | semanas
  | mensualidades
  deriving Repr, DecidableEq

/-- El período de pago que corresponde a la clase de labor. -/
def periodoPermitido (laborEstableYContinua : Bool) : PeriodoDePago → Bool
  | .horas => !laborEstableYContinua
  | .dias => !laborEstableYContinua
  | .semanas => laborEstableYContinua
  | .mensualidades => laborEstableYContinua

/-- Art. 82, inciso 2: "Si en el contrato de trabajo se hubiere estipulado la
prestación de servicios personales por jornadas parciales permanentes, la
remuneración se pagará tomando en consideración la proporcionalidad en
relación con la remuneración que corresponde a la jornada completa, que no
podrá ser inferior a los mínimos vitales generales o sectoriales."

Lo mínimo para la jornada parcial es la parte proporcional del mínimo de la
jornada completa (redondeada hacia abajo, I-01). -/
def minimoJornadaParcial (minimoCompleta : Centavos) (horasParciales horasCompleta : Nat) :
    Centavos :=
  minimoCompleta * horasParciales / horasCompleta

/-- Remuneración que se debe por la jornada parcial: lo pactado, pero nunca
menos que el mínimo proporcional. -/
def remuneracionJornadaParcial (pactada minimoCompleta : Centavos)
    (horasParciales horasCompleta : Nat) : Centavos :=
  valorEfectivo pactada (minimoJornadaParcial minimoCompleta horasParciales horasCompleta)

/-- La jornada parcial nunca cobra menos que el mínimo proporcional. -/
theorem parcial_ge_minimo (pactada minimoCompleta : Centavos) (p c : Nat) :
    minimoJornadaParcial minimoCompleta p c ≤
      remuneracionJornadaParcial pactada minimoCompleta p c :=
  minimo_le_valorEfectivo _ _

/-- Art. 82, inciso 3: "De igual manera se pagarán los restantes beneficios de
ley, a excepción de aquellos que por su naturaleza no pueden dividirse, que se
pagarán íntegramente." -/
def beneficioJornadaParcial (beneficio : Centavos) (divisible : Bool)
    (horasParciales horasCompleta : Nat) : Centavos :=
  if divisible then beneficio * horasParciales / horasCompleta else beneficio

/-- Un beneficio que no puede dividirse se paga entero. -/
theorem beneficio_indivisible (b : Centavos) (p c : Nat) :
    beneficioJornadaParcial b false p c = b := rfl

/-- Medio tiempo de un mínimo de US$ 482,00: US$ 241,00. -/
example : minimoJornadaParcial (usd 482) 4 8 = usd 241 := by decide

/-! ## Arts. 83 y 84: plazos de pago -/

/-- Art. 83: "El plazo para el pago de salarios no podrá ser mayor de una
semana, y el pago de sueldos, no mayor de un mes." Una semana son siete días;
el mes se cuenta como un mes calendario. -/
def salarioPagadoAtiempo (diasDesdeElInicio : Nat) : Bool := diasDesdeElInicio ≤ 7

/-- El pago de sueldos: a más tardar cuando se cumple el mes, que tiene de 28 a 31
días. -/
def sueldoPagadoAtiempo (diasDesdeElInicio diasDelMes : Nat) : Bool :=
  diasDesdeElInicio ≤ diasDelMes

/-- Art. 84: "Si el trabajo fuere por tarea, o la obra de las que pueden
entregarse por partes, tendrá derecho el trabajador a que cada semana se le
reciba el trabajo ejecutado y se le abone su valor." Lo ejecutado se abona a
los siete días a más tardar. -/
def abonoDeTareaEnPlazo (diasDesdeLaEntrega : Nat) : Bool := diasDesdeLaEntrega ≤ 7

example : salarioPagadoAtiempo 7 = true := by decide
example : salarioPagadoAtiempo 8 = false := by decide
example : sueldoPagadoAtiempo 30 30 = true := by decide
example : sueldoPagadoAtiempo 50 30 = false := by decide

/-! ## Art. 85: anticipo por obra completa -/

/-- Art. 85: "Cuando se contrate una obra que no puede entregarse sino
completa, se dará en anticipo por lo menos la tercera parte del precio total y
lo necesario para la adquisición de útiles y materiales."

El anticipo cubre los materiales y, además, al menos un tercio del precio
(I-91). -/
def anticipoSuficiente (precioTotal materiales anticipo : Centavos) : Bool :=
  materiales ≤ anticipo && precioTotal ≤ 3 * (anticipo - materiales)

/-- Un anticipo suficiente nunca baja de un tercio del precio. -/
theorem anticipo_ge_tercio (p m a : Centavos)
    (h : anticipoSuficiente p m a = true) : p ≤ 3 * a := by
  simp only [anticipoSuficiente, Bool.and_eq_true, decide_eq_true_eq, Centavos] at h ⊢
  omega

example : anticipoSuficiente 9000 500 3500 = true := by decide
example : anticipoSuficiente 9000 500 3499 = false := by decide

/-! ## Art. 89: acción por colusión -/

/-- Art. 89, inciso 4: "De rechazarse la demanda por colusión se impondrá al
actor la multa del veinte por ciento de los dineros que hubieren sido
retenidos al trabajador, en beneficio de éste". -/
def multaPorColusionRechazada (retenido : Centavos) : Centavos :=
  porcentaje 20 retenido

/-- Art. 89, incisos 2 y 3: "Si no se propusiere la acción por colusión dentro
del plazo de treinta días de decretada la retención, el juez podrá ordenar la
entrega al trabajador de los dineros retenidos." Y: "Mientras se tramite el
juicio por colusión no se entregarán al trabajador los dineros depositados por
el remate, salvo que el actor dejare de impulsar la acción por treinta días o
más." -/
def juezPuedeEntregarAlTrabajador (accionPropuesta : Bool)
    (diasDesdeLaRetencion diasSinImpulso : Nat) : Bool :=
  if accionPropuesta then 30 ≤ diasSinImpulso else 30 < diasDesdeLaRetencion

/-- La multa nunca pasa de lo retenido. -/
theorem multa_colusion_le (retenido : Centavos) :
    multaPorColusionRechazada retenido ≤ retenido := by
  simp only [multaPorColusionRechazada, porcentaje, Centavos]
  omega

example : multaPorColusionRechazada (usd 10000) = usd 2000 := by decide
example : juezPuedeEntregarAlTrabajador false 31 0 = true := by decide
example : juezPuedeEntregarAlTrabajador false 30 0 = false := by decide
example : juezPuedeEntregarAlTrabajador true 100 29 = false := by decide
example : juezPuedeEntregarAlTrabajador true 100 30 = true := by decide

/-! ## Arts. 90 a 92: retención e inembargabilidad -/

/-- Art. 90: "El empleador podrá retener el salario o sueldo por cuenta de
anticipos o por compra de artículos producidos por la empresa pero tan sólo
hasta el diez por ciento del importe de la remuneración mensual". -/
def retencionMaxima (remuneracionMensual : Centavos) : Centavos :=
  porcentaje 10 remuneracionMensual

/-- La retención por anticipos o compras es válida si no pasa del diez por
ciento. -/
def retencionValida (retencion remuneracionMensual : Centavos) : Bool :=
  retencion ≤ retencionMaxima remuneracionMensual

/-- Art. 90: se retiene "en ningún caso, por deudas contraídas por asociados,
familiares o dependientes del trabajador, a menos que se hubiere constituido
responsable en forma legal, salvo lo dispuesto en el numero 6 del artículo 42 de
este Código."

Art. 42, numeral 6, sobre lo que el almacén de la empresa provee al trabajador y a
su familia: "El valor de dichos artículos le será descontado al trabajador al
tiempo de pagársele su remuneración". Esa compra no entra en el tope del diez por
ciento. -/
def puedeRetenerPorDeudaAjena (seConstituyoResponsable compraEnElAlmacenDelArt42 : Bool) : Bool :=
  seConstituyoResponsable || compraEnElAlmacenDelArt42

/-- El empleador siempre deja al trabajador al menos el noventa por ciento. -/
theorem retencion_deja_noventa (retencion rem : Centavos)
    (h : retencionValida retencion rem = true) :
    10 * retencion ≤ rem := by
  have h' : retencion ≤ retencionMaxima rem := of_decide_eq_true h
  simp only [retencionMaxima, porcentaje, Centavos] at h' ⊢
  omega

/-- Art. 91: "La remuneración del trabajo será inembargable, salvo para el pago
de pensiones alimenticias." -/
def remuneracionEmbargablePorCodigo : Acreedor → Bool
  | .pensionAlimenticia => true
  | .otro => false

/-- El Art. 91 del Código es la misma regla que el Art. 328 de la
Constitución. -/
theorem art91_conforme_art328 (a : Acreedor) :
    remuneracionEmbargablePorCodigo a = remuneracionEmbargable a := by
  cases a <;> rfl

/-- Art. 92: "No cabe retención ni embargo de la remuneración que perciban las
mujeres durante el período de dos semanas anteriores al parto y seis semanas
posteriores al mismo."

`dia` es el día respecto del parto: negativo antes, 0 el día del parto. Una
semana son siete días (I-98). -/
def remuneracionProtegidaPorParto (dia : Int) : Bool :=
  -14 ≤ dia && dia ≤ 42

/-- La protección dura 57 días: catorce antes, el del parto y cuarenta y dos
después. -/
theorem protegidos_cincuenta_y_siete_dias :
    (((List.range 100).map (fun n : Nat => (n : Int) - 50)).filter
      remuneracionProtegidaPorParto).length = 57 := by
  decide

example : remuneracionProtegidaPorParto (-14) = true := by decide
example : remuneracionProtegidaPorParto (-15) = false := by decide
example : remuneracionProtegidaPorParto 42 = true := by decide
example : remuneracionProtegidaPorParto 43 = false := by decide

/-! ## Art. 94: condena al empleador moroso -/

/-- Art. 94, inciso 1: el empleador que no hubiere pagado las remuneraciones y
por ello se hubiere necesitado la acción judicial "será, además, condenado al
pago del triple del equivalente al monto total de las remuneraciones no
pagadas del último trimestre adeudado, en beneficio del trabajador."

`ultimoTrimestre` son las remuneraciones impagas de los tres últimos meses
adeudados (I-92). La condena es adicional a lo adeudado. -/
def condenaPorMora (seNecesitoAccionJudicial : Bool) (ultimoTrimestre : List Centavos) :
    Centavos :=
  if seNecesitoAccionJudicial then 3 * ultimoTrimestre.sum else 0

/-- Art. 94, inciso 2: "el empleador moroso será sancionado con el ciento por
ciento de recargo de la obligación determinada". Se aplica si dentro del
término de hasta cinco días no desvirtúa, paga o suscribe el convenio de
pago. -/
def recargoPorMinimosImpagos (diferenciaDeterminada : Centavos)
    (desvirtuoPagoOConvenio : Bool) : Centavos :=
  if desvirtuoPagoOConvenio then 0 else porcentaje 100 diferenciaDeterminada

/-- Plazo para desvirtuar, pagar o suscribir el convenio: hasta cinco días. -/
def respuestaEnTermino (dias : Nat) : Bool := dias ≤ 5

/-- La condena triplica lo impago del último trimestre. -/
theorem condena_triple (rs : List Centavos) :
    condenaPorMora true rs = 3 * rs.sum := rfl

/-- Pagar a tiempo el mínimo adeudado evita el recargo. -/
theorem pago_evita_recargo (d : Centavos) : recargoPorMinimosImpagos d true = 0 := rfl

/-- El recargo del cien por ciento duplica la obligación determinada: con el
recargo, el empleador debe el doble. -/
theorem recargo_cien_por_ciento (d : Centavos) :
    d + recargoPorMinimosImpagos d false = 2 * d := by
  simp only [recargoPorMinimosImpagos, porcentaje, Centavos]
  have : d * 100 / 100 = d := Nat.mul_div_cancel _ (by decide)
  simp [this]
  omega

example : condenaPorMora true [48200, 48200, 48200] = 3 * 3 * 48200 := by decide

/-! ## Art. 95: sueldo o salario y retribución accesoria -/

/-- Lo que un trabajador recibe, por concepto, en el período considerado. -/
structure Retribuciones where
  /-- Sueldo o salario, en dinero, servicios o especies. -/
  sueldoOSalario : Centavos
  /-- "trabajos extraordinarios y suplementarios" -/
  extraordinariasYSuplementarias : Centavos
  /-- "a destajo" -/
  destajo : Centavos
  /-- "comisiones" -/
  comisiones : Centavos
  /-- "participación en beneficios" -/
  participacionEnBeneficios : Centavos
  /-- "el aporte individual al Instituto Ecuatoriano de Seguridad Social
  cuando lo asume el empleador" -/
  aporteIessAsumido : Centavos
  /-- "cualquier otra retribución que tenga carácter normal en la industria o
  servicio" -/
  otraRetribucionNormal : Centavos
  /-- "el porcentaje legal de utilidades" -/
  utilidadesLegales : Centavos
  /-- "el pago mensual del fondo de reserva" -/
  fondoDeReservaMensual : Centavos
  /-- "los viáticos o subsidios ocasionales" -/
  viaticosOcasionales : Centavos
  /-- "la decimotercera y decimocuarta remuneraciones" -/
  decimoTercera : Centavos
  decimoCuarta : Centavos
  /-- "la compensación económica para el salario digno" -/
  compensacionSalarioDigno : Centavos
  /-- "componentes salariales en proceso de incorporación a las
  remuneraciones" -/
  componentesEnIncorporacion : Centavos
  /-- "el beneficio que representan los servicios de orden social" -/
  serviciosDeOrdenSocial : Centavos
  deriving Repr

/-- Art. 95, inciso 1: "Para el pago de indemnizaciones a que tiene derecho el
trabajador, se entiende como remuneración todo lo que el trabajador reciba en
dinero, en servicios o en especies, inclusive lo que percibiere por trabajos
extraordinarios y suplementarios, a destajo, comisiones, participación en
beneficios, el aporte individual al Instituto Ecuatoriano de Seguridad Social
cuando lo asume el empleador, o cualquier otra retribución que tenga carácter
normal en la industria o servicio." Y el inciso 2 exceptúa lo demás. -/
def remuneracionArt95 (r : Retribuciones) : Centavos :=
  r.sueldoOSalario + r.extraordinariasYSuplementarias + r.destajo + r.comisiones +
    r.participacionEnBeneficios + r.aporteIessAsumido + r.otraRetribucionNormal

/-- Todo lo que el trabajador recibió. -/
def totalRecibido (r : Retribuciones) : Centavos :=
  remuneracionArt95 r + r.utilidadesLegales + r.fondoDeReservaMensual +
    r.viaticosOcasionales + r.decimoTercera + r.decimoCuarta +
    r.compensacionSalarioDigno + r.componentesEnIncorporacion +
    r.serviciosDeOrdenSocial

/-- La remuneración del Art. 95 no pasa de lo recibido. -/
theorem remuneracionArt95_le_total (r : Retribuciones) :
    remuneracionArt95 r ≤ totalRecibido r := by
  simp only [totalRecibido, Centavos]
  omega

/-- Art. 95, inciso 2: "Se exceptúan el porcentaje legal de utilidades el pago
mensual del fondo de reserva, los viáticos o subsidios ocasionales, la
decimotercera y decimocuarta remuneraciones, la compensación económica para el
salario digno, componentes salariales en proceso de incorporación a las
remuneraciones, y el beneficio que representan los servicios de orden social."

Cambiar cualquiera de esos conceptos no cambia la remuneración. -/
theorem excepciones_no_cuentan (r : Retribuciones) (x : Centavos) :
    remuneracionArt95 { r with utilidadesLegales := x } = remuneracionArt95 r ∧
    remuneracionArt95 { r with fondoDeReservaMensual := x } = remuneracionArt95 r ∧
    remuneracionArt95 { r with viaticosOcasionales := x } = remuneracionArt95 r ∧
    remuneracionArt95 { r with decimoTercera := x } = remuneracionArt95 r ∧
    remuneracionArt95 { r with decimoCuarta := x } = remuneracionArt95 r ∧
    remuneracionArt95 { r with compensacionSalarioDigno := x } = remuneracionArt95 r ∧
    remuneracionArt95 { r with componentesEnIncorporacion := x } = remuneracionArt95 r ∧
    remuneracionArt95 { r with serviciosDeOrdenSocial := x } = remuneracionArt95 r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Los conceptos incluidos sí cuentan: más comisiones, más remuneración. -/
theorem comisiones_si_cuentan (r : Retribuciones) (x : Centavos) :
    remuneracionArt95 { r with comisiones := x } + r.comisiones =
      remuneracionArt95 r + x := by
  simp only [remuneracionArt95, Centavos]
  omega

/-! ## Efectos que la ley niega a ciertos pagos (Arts. 102, 112 y 114) -/

/-- Para qué se cuenta una remuneración. -/
inductive Efecto where
  | aporteIess
  | fondoDeReserva
  | jubilacion
  | indemnizaciones
  | vacaciones
  | impuestoALaRentaDelTrabajo
  deriving Repr, DecidableEq

end LeyesEcuador.CodigoTrabajo
