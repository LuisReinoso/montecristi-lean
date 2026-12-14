import LeyesEcuador.Basico

/-!
# Impuestos a los vehículos, espectáculos públicos, patentes y activos totales (COOTAD, Arts. 539, 543, 544, 548, 549, 551, 553 a 555)

Autor: Daniel Sánchez

La tabla del impuesto anual a los vehículos, la tarifa de los espectáculos
públicos, los límites de la patente y sus reducciones, el anticipo que cobra el
Servicio de Rentas Internas y el impuesto del 1,5 por mil sobre los activos
totales.

El dinero va en centavos y los impuestos se redondean hacia abajo (I-01).
-/

namespace LeyesEcuador.COOTAD

/-! ## Art. 539: impuesto a los vehículos -/

/-- Art. 539: "La base imponible de este impuesto es el avalúo de los vehículos
que consten registrados en el Servicio de Rentas Internas". "Para la
determinación del impuesto se aplicará la siguiente tabla que podrá ser
modificada por ordenanza municipal". La tabla de Lexis: "0 1.000 0 1.001 4.000
5 4.001 8.000 10 8.001 12.000 15 12.001 16.000 20 16.001 20.000 25 20.001
30.000 30". Lexis escribe el tramo siguiente como "30.00.1 40.000 50" y el
último "40.001 En adelante 70". Tarifa en dólares con el avalúo en centavos
(I-727). Los umbrales van en centavos: 100000 son US$ 1 000. -/
def tarifaVehicular (avaluo : Nat) : Nat :=
  if avaluo ≤ 100000 then 0
  else if avaluo ≤ 400000 then 5
  else if avaluo ≤ 800000 then 10
  else if avaluo ≤ 1200000 then 15
  else if avaluo ≤ 1600000 then 20
  else if avaluo ≤ 2000000 then 25
  else if avaluo ≤ 3000000 then 30
  else if avaluo ≤ 4000000 then 50
  else 70

/-- La tarifa más alta de la tabla es de US$ 70. -/
theorem tarifa_vehicular_maxima (a : Nat) : tarifaVehicular a ≤ 70 := by
  unfold tarifaVehicular
  repeat' split
  all_goals omega

/-- La tarifa nunca pasa del medio por ciento del avalúo (en centavos, la
tarifa en dólares por 20 000 no excede el avalúo). El punto más alto está al
inicio del segundo tramo: US$ 5 sobre US$ 1 000,01. -/
theorem tarifa_vehicular_medio_por_ciento (a : Nat) : tarifaVehicular a * 20000 ≤ a := by
  unfold tarifaVehicular
  repeat' split
  all_goals first | exact Nat.zero_le _ | omega

example : tarifaVehicular (usd 15000) = 20 := by decide
example : tarifaVehicular (usd 45000) = 70 := by decide

/-! ## Arts. 543 y 544: espectáculos públicos -/

/-- Art. 543: "Se establece el impuesto único del diez por ciento sobre el
valor del precio de las entradas vendidas de los espectáculos públicos
legalmente permitidos; salvo el caso de los eventos deportivos de categoría
profesional que pagarán el cinco por ciento de este valor." -/
def impuestoEspectaculo (entradasVendidas : Nat) (deportivoProfesional : Bool) : Nat :=
  porcentaje (if deportivoProfesional then 5 else 10) entradasVendidas

/-- Art. 544: "los municipios y distritos metropolitanos reconocerán
exoneraciones a los espectáculos artísticos donde se presenten única y
exclusivamente artistas ecuatorianos; además, en las presentaciones en vivo de
artistas extranjeros." "No se reconocerán otro tipo de exoneraciones aunque
consten en cualquier ley general o especial." -/
def espectaculoExonerado (artistico soloArtistasEcuatorianos enVivoDeExtranjeros : Bool) : Bool :=
  artistico && soloArtistasEcuatorianos || enVivoDeExtranjeros

/-- Un partido profesional con US$ 200 000 en entradas paga US$ 10 000; un
espectáculo no deportivo con la misma taquilla, el doble. -/
example : impuestoEspectaculo (usd 200000) true = usd 10000 ∧
    impuestoEspectaculo (usd 200000) false = usd 20000 := by decide

/-! ## Arts. 548, 549 y 551: patente municipal -/

/-- Art. 548: "Dicha patente se la deberá obtener dentro de los treinta días
siguientes al día final del mes en el que se inician esas actividades, o dentro
de los treinta días siguientes al día final del mes en que termina el año." Con
los días contados desde el último día del mes. -/
def patenteATiempo (diasDesdeElFinDelMes : Nat) : Bool := diasDesdeElFinDelMes ≤ 30

/-- Art. 548: "La tarifa mínima será de diez dólares y la máxima de veinticinco
mil dólares de los Estados Unidos de América." -/
def tarifaPatenteValida (tarifa : Nat) : Bool := usd 10 ≤ tarifa && tarifa ≤ usd 25000

/-- Art. 549: "Cuando un negocio demuestre haber sufrido pérdidas conforme a la
declaración aceptada en el Servicio de Rentas Internas" "el impuesto se
reducirá a la mitad." -/
def patenteConPerdidas (impuesto : Nat) : Nat := impuesto / 2

/-- Art. 549: "La reducción será hasta de la tercera parte, si se demostrare un
descenso en la utilidad de más del cincuenta por ciento en relación con el
promedio obtenido en los tres años inmediatos anteriores." Si la utilidad bajó
más de la mitad del promedio de los tres años anteriores. -/
def descensoDeMasDelCincuenta (utilidad u1 u2 u3 : Nat) : Bool := 6 * utilidad < u1 + u2 + u3

/-- Art. 549: patente mínima a pagar con el descenso de utilidad: la reducción
llega hasta un tercio del impuesto (I-728). -/
def patenteMinimaConDescenso (impuesto : Nat) : Nat := impuesto - impuesto / 3

/-- Una empresa con pérdidas paga menos que una con descenso de utilidad. -/
theorem perdidas_reducen_mas (i : Nat) : patenteConPerdidas i ≤ patenteMinimaConDescenso i := by
  simp only [patenteConPerdidas, patenteMinimaConDescenso]
  omega

/-- Utilidades de US$ 30 000, 36 000 y 24 000, y este año US$ 14 000: el
promedio es US$ 30 000 y el descenso pasa del cincuenta por ciento. -/
example : descensoDeMasDelCincuenta (usd 14000) (usd 30000) (usd 36000) (usd 24000) = true ∧
    descensoDeMasDelCincuenta (usd 15000) (usd 30000) (usd 36000) (usd 24000) = false := by decide

/-- Art. 551: "El valor al que se hace referencia en el primer inciso será el
uno por ciento (1%) sobre el capital social o patrimonio de las sociedades,
atendiendo su naturaleza jurídica. Este monto constituirá exclusivamente un
anticipo del impuesto a las patentes municipales". -/
def anticipoPatente (capitalOPatrimonio : Nat) : Nat := porcentaje 1 capitalOPatrimonio

/-- Art. 551: "Si se produjere un pago en exceso, este constituirá un crédito
para la sociedad que podrá utilizarse en el año o años siguientes. Si el pago
resultare inferior a lo que debería haberse cancelado, se pagará la diferencia
al municipio respectivo". Positivo: diferencia a pagar; negativo: crédito de la
sociedad. -/
def saldoDePatente (impuestoLiquidado anticipo : Nat) : Int :=
  (impuestoLiquidado : Int) - anticipo

/-- El anticipo y el saldo suman siempre el impuesto liquidado. -/
theorem anticipo_mas_saldo (i a : Nat) : (a : Int) + saldoDePatente i a = i := by
  simp only [saldoDePatente]
  omega

/-- Art. 551: el Ministerio de Finanzas "transferirá los valores
correspondientes a cada Gobierno Autónomo Descentralizado Municipal, dentro de
los primeros ocho (8) días hábiles del mes siguiente de su recaudación." -/
def transferenciaDelAnticipoATiempo (diaHabilDelMesSiguiente : Nat) : Bool :=
  1 ≤ diaHabilDelMesSiguiente && diaHabilDelMesSiguiente ≤ 8

/-- Una sociedad con US$ 800 000 de patrimonio anticipa US$ 8 000, dentro de
los límites de la tarifa del Art. 548. -/
example : anticipoPatente (usd 800000) = usd 8000 ∧ tarifaPatenteValida (usd 8000) = true := by
  decide

/-! ## Arts. 553 a 555: impuesto del 1,5 por mil sobre los activos totales -/

/-- Art. 553: "Para efectos del cálculo de la base imponible de este impuesto
los sujetos pasivos podrán deducirse las obligaciones de hasta un año plazo y
los pasivos contingentes." -/
def baseActivosTotales (activoTotal obligacionesHastaUnAnio pasivosContingentes : Nat) : Nat :=
  activoTotal - obligacionesHastaUnAnio - pasivosContingentes

/-- Art. 553: "Son sujetos pasivos del impuesto del 1.5 por mil sobre los
activos totales". -/
def impuestoActivosTotales (baseImponible : Nat) : Nat := baseImponible * 15 / 10000

/-- Art. 553: "Los sujetos pasivos que realicen actividades en más de un cantón
presentarán la declaración del impuesto en el cantón en donde tenga su domicilio
principal, especificando el porcentaje de los ingresos obtenidos en cada uno de
los cantones donde tenga sucursales, y en base a dichos porcentajes
determinarán el valor del impuesto que corresponde a cada Municipio." Parte de
cada cantón, con los ingresos obtenidos en cada uno. -/
def activosTotalesPorCanton (impuesto : Nat) (ingresosPorCanton : List Nat) : List Nat :=
  repartir impuesto ingresosPorCanton

/-- Los cantones juntos no cobran más que el impuesto. -/
theorem activos_por_canton_no_excede (i : Nat) (l : List Nat) :
    (activosTotalesPorCanton i l).sum ≤ i := repartir_sum_le i l

/-- Art. 554, literal c): están exentas "Las empresas multinacionales y las de
economía mixta, en la parte que corresponda a los aportes del sector público de
los respectivos Estados. En el caso de las empresas de economía mixta, el
porcentaje accionario determinará las partes del activo total sujeto al
tributo". Activo sujeto con el porcentaje accionario público. -/
def activoSujetoEconomiaMixta (activoTotal porcentajePublico : Nat) : Nat :=
  porcentaje (100 - porcentajePublico) activoTotal

/-- Art. 555: "Este impuesto se pagará hasta 30 días después de la fecha límite
establecida para la declaración del impuesto a la renta." Días contados desde
esa fecha límite; cero o negativo es antes. -/
def pagoActivosTotalesATiempo (diasTrasLaFechaLimiteDeRenta : Int) : Bool :=
  diasTrasLaFechaLimiteDeRenta ≤ 30

/-- Activos de US$ 2 000 000 con US$ 500 000 de obligaciones a un año: paga
US$ 2 250. Si el 40 % de los ingresos está en otro cantón, ese cantón recibe
US$ 900. -/
example : impuestoActivosTotales (baseActivosTotales (usd 2000000) (usd 500000) 0) = usd 2250 ∧
    activosTotalesPorCanton (usd 2250) [60, 40] = [usd 1350, usd 900] := by decide

example : activoSujetoEconomiaMixta (usd 1000000) 30 = usd 700000 := by decide

end LeyesEcuador.COOTAD
