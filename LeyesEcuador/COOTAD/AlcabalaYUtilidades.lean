import LeyesEcuador.Basico

/-!
# Alcabala e impuesto a las utilidades en la venta de predios urbanos (COOTAD, Arts. 530, 532 a 537, 556, 557, 559 y 560)

Autor: Daniel Sánchez

La base y la tarifa de la alcabala, las rebajas por transferencias repetidas,
el tope de los impuestos adicionales, las multas a notarios y registradores, y
el impuesto del diez por ciento sobre las utilidades en la venta de inmuebles
urbanos con su deducción anual.

El dinero va en centavos y los impuestos se redondean hacia abajo (I-01). Las
remuneraciones básicas unificadas (SBU) se reciben como dato del año.
-/

namespace LeyesEcuador.COOTAD

/-! ## Arts. 532 y 535: base y tarifa de la alcabala -/

/-- Art. 532: "La base del impuesto será el valor contractual, si éste fuere
inferior al avalúo de la propiedad que conste en el catastro, regirá este
último." -/
def baseAlcabala (valorContractual avaluoCatastral : Nat) : Nat :=
  max valorContractual avaluoCatastral

/-- Art. 535: "Sobre la base imponible se aplicará el uno por ciento (1%)." -/
def alcabala (baseImponible : Nat) : Nat := porcentaje 1 baseImponible

/-- Declarar un precio menor que el avalúo no baja la alcabala. -/
theorem subdeclarar_no_baja_la_alcabala (contrato avaluo : Nat) :
    alcabala avaluo ≤ alcabala (baseAlcabala contrato avaluo) := by
  simp only [alcabala, porcentaje, baseAlcabala]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right 1 (Nat.le_max_right _ _))

/-- Una casa vendida en US$ 80 000 con avalúo de US$ 95 000 paga US$ 950. -/
example : alcabala (baseAlcabala (usd 80000) (usd 95000)) = usd 950 := by decide

/-- Art. 532, literal a): "si el contribuyente formulare el reclamo, se
aceptará provisionalmente el pago de los impuestos teniendo como base el valor
del contrato, más el cincuenta por ciento de la diferencia entre ese valor y el
del avalúo practicado por la entidad." -/
def baseProvisionalConReclamo (valorContractual avaluoPracticado : Nat) : Nat :=
  valorContractual + (avaluoPracticado - valorContractual) / 2

/-- La base provisional queda entre el valor del contrato y el avalúo
practicado. -/
theorem base_provisional_intermedia (c a : Nat) (h : c ≤ a) :
    c ≤ baseProvisionalConReclamo c a ∧ baseProvisionalConReclamo c a ≤ a := by
  simp only [baseProvisionalConReclamo]
  omega

/-- Art. 532, literal a): "podrá pagarse provisionalmente el impuesto con base
en el avalúo existente o del valor fijado en el contrato, más un veinte por
ciento que quedará en cuenta especial y provisional, hasta que se resuelva
sobre la base definitiva". El veinte por ciento se calcula sobre el impuesto
(I-723). -/
def pagoProvisionalConVeinte (impuesto : Nat) : Nat := impuesto + porcentaje 20 impuesto

/-- Art. 532, literal g): "En las permutas, cada uno de los contratantes pagará
el impuesto sobre el valor de la propiedad que transfiera, pero habrá lugar al
descuento del treinta por ciento por cada una de las partes contratantes". -/
def alcabalaDeUnaParteEnPermuta (valorQueTransfiere : Nat) : Nat :=
  alcabala valorQueTransfiere - porcentaje 30 (alcabala valorQueTransfiere)

/-- Art. 533: "En los casos de permuta se causará únicamente el setenta y cinco
por ciento del impuesto total, a cargo de uno de los contratantes." Este
inciso está entre las rebajas del Art. 533 y se aplica a la permuta que repite,
dentro de tres años, un traspaso del mismo inmueble (I-724). -/
def alcabalaDePermutaArt533 (valorA valorB : Nat) : Nat :=
  porcentaje 75 (alcabala valorA + alcabala valorB)

/-- Alcabala total de una permuta (I-724): el Art. 532, literal g) para toda
permuta y el Art. 533 cuando la permuta repite un traspaso dentro de los tres
años. -/
def alcabalaDePermuta (valorA valorB : Nat) (repiteDentroDeTresAnios : Bool) : Nat :=
  if repiteDentroDeTresAnios then alcabalaDePermutaArt533 valorA valorB
  else alcabalaDeUnaParteEnPermuta valorA + alcabalaDeUnaParteEnPermuta valorB

/-- Las dos reglas de permuta no dan lo mismo: en una permuta de dos casas de
US$ 100 000, el Art. 532 g) cobra US$ 1 400 entre las dos partes y el Art. 533,
US$ 1 500. -/
example :
    alcabalaDeUnaParteEnPermuta (usd 100000) + alcabalaDeUnaParteEnPermuta (usd 100000)
      = usd 1400 ∧
    alcabalaDePermutaArt533 (usd 100000) (usd 100000) = usd 1500 := by decide

example : alcabalaDePermuta (usd 100000) (usd 100000) false = usd 1400 := by decide
example : alcabalaDePermuta (usd 100000) (usd 100000) true = usd 1500 := by decide

/-! ## Art. 533: rebajas por transferencias repetidas -/

/-- Art. 533: la transferencia "que se repitiese dentro de los tres años
contados desde la fecha en que se efectuó el acto o contrato anteriormente
sujeto al pago del impuesto, gozará de las siguientes rebajas: Cuarenta por
ciento, si la nueva transferencia ocurriera dentro del primer año; treinta por
ciento, si se verificare dentro del segundo; y veinte por ciento, si ocurriere
dentro del tercero." Porcentaje de rebaja, con los meses cumplidos desde el
acto anterior (I-725). -/
def rebajaPorRepeticion (mesesDesdeElAnterior : Nat) : Nat :=
  if mesesDesdeElAnterior < 12 then 40
  else if mesesDesdeElAnterior < 24 then 30
  else if mesesDesdeElAnterior < 36 then 20
  else 0

/-- Alcabala de una transferencia repetida, con la rebaja del Art. 533. -/
def alcabalaConRebaja (baseImponible mesesDesdeElAnterior : Nat) : Nat :=
  alcabala baseImponible - porcentaje (rebajaPorRepeticion mesesDesdeElAnterior)
    (alcabala baseImponible)

/-- La rebaja nunca crece con el tiempo y se acaba a los tres años. -/
theorem rebaja_decreciente (m n : Nat) (h : m ≤ n) :
    rebajaPorRepeticion n ≤ rebajaPorRepeticion m := by
  simp only [rebajaPorRepeticion]
  repeat' split
  all_goals omega

theorem sin_rebaja_tras_tres_anios (m : Nat) (h : 36 ≤ m) : rebajaPorRepeticion m = 0 := by
  simp only [rebajaPorRepeticion]
  repeat' split
  all_goals omega

/-- Revender a los ocho meses una casa de US$ 95 000: US$ 950 menos el 40 %. -/
example : alcabalaConRebaja (usd 95000) 8 = usd 570 := by decide

/-! ## Art. 534: aportes a cooperativas -/

/-- Art. 534, literal f): están exentos los aportes "que se efectuaren a las
sociedades cooperativas, cuando su capital no exceda de diez remuneraciones
mensuales mínimas unificadas del trabajador privado en general. Si el capital
excediere de esa cantidad, la exoneración será de solo el cincuenta por ciento
del tributo que habría correspondido pagar a la cooperativa". Alcabala que
queda a cargo de la cooperativa. -/
def alcabalaAporteCooperativa (capital sbu impuesto : Nat) : Nat :=
  if capital ≤ 10 * sbu then 0 else impuesto - porcentaje 50 impuesto

example : alcabalaAporteCooperativa (usd 4820) (usd 482) (usd 300) = 0 := by decide
example : alcabalaAporteCooperativa (usd 4821) (usd 482) (usd 300) = usd 150 := by decide

/-! ## Art. 536: impuestos adicionales a la alcabala -/

/-- Art. 536: "El monto del impuesto adicional no podrá exceder del cincuenta
por ciento (50%) de la tarifa básica que establece el artículo anterior". -/
def adicionalValido (adicional alcabalaBasica : Nat) : Bool := 2 * adicional ≤ alcabalaBasica

/-- Art. 536: "ni la suma de los adicionales excederá del ciento por ciento de
esa tarifa básica. En caso de que excediere, se cobrará únicamente un valor
igual al ciento por ciento, que se distribuirá entre los partícipes." -/
def adicionalesACobrar (alcabalaBasica : Nat) (adicionales : List Nat) : Nat :=
  min adicionales.sum alcabalaBasica

/-- Con los adicionales, el comprador nunca paga más del doble de la alcabala
básica. -/
theorem adicionales_no_pasan_del_doble (b : Nat) (l : List Nat) :
    b + adicionalesACobrar b l ≤ 2 * b := by
  simp only [adicionalesACobrar]
  have := Nat.min_le_right l.sum b
  omega

/-- Tres adicionales válidos del 50 % suman el 150 %: se cobra solo el 100 %. -/
example :
    [usd 475, usd 475, usd 475].all (adicionalValido · (usd 950)) = true ∧
    adicionalesACobrar (usd 950) [usd 475, usd 475, usd 475] = usd 950 := by decide

/-! ## Art. 530: impuesto de inmuebles en varios cantones -/

/-- Art. 530: "Cuando un inmueble estuviere ubicado en la jurisdicción de dos o
más municipios, éstos cobrarán el impuesto en proporción al valor del avalúo de
la propiedad que corresponda a la parte del inmueble que esté situado en la
respectiva jurisdicción municipal o metropolitana." Parte de cada municipio,
con el avalúo de la parte que está en cada uno. -/
def alcabalaPorCanton (impuesto : Nat) (avaluosPorCanton : List Nat) : List Nat :=
  repartir impuesto avaluosPorCanton

/-- El reparto entre cantones no cobra más que el impuesto. -/
theorem reparto_por_canton_no_excede (i : Nat) (l : List Nat) :
    (alcabalaPorCanton i l).sum ≤ i := repartir_sum_le i l

/-- Art. 530: "El tesorero remitirá el impuesto total o su parte proporcional,
según el caso, dentro de cuarenta y ocho horas". -/
def remisionDeAlcabalaATiempo (horas : Nat) : Bool := horas ≤ 48

/-- Art. 530: "En caso de no hacerlo incurrirá en la multa del tres por ciento
mensual del impuesto que deba remitir". Multa con los meses de atraso. -/
def multaPorNoRemitir (impuesto mesesDeAtraso : Nat) : Nat :=
  porcentaje (3 * mesesDeAtraso) impuesto

example : multaPorNoRemitir (usd 1000) 2 = usd 60 := by decide

/-! ## Arts. 537 y 560: multas a notarios y registradores -/

/-- Art. 537: los notarios y registradores que contravinieren "serán
sancionados con una multa igual al ciento por ciento del monto del tributo que
se hubiere dejado de cobrar." El Art. 560 fija la misma multa para el impuesto
a las utilidades: "una multa igual al cien por ciento del monto del tributo que
se hubiere dejado de cobrar." -/
def multaPorTributoNoCobrado (tributoNoCobrado : Nat) : Nat := porcentaje 100 tributoNoCobrado

/-- Art. 537: "Aún cuando se efectúe la cabal recaudación del impuesto, serán
sancionados con una multa que fluctuará entre el 25% y el 125% de la
remuneración mensual mínima unificada del trabajador privado en general, según
su gravedad." Art. 560: "multa que fluctúe entre el veinticinco por ciento
(25%) y el ciento veinticinco por ciento (125%) de la remuneración mensual
mínima unificada". -/
def multaAunConRecaudacionValida (multa sbu : Nat) : Bool :=
  sbu * 25 ≤ multa * 100 && multa * 100 ≤ sbu * 125

/-- Con el SBU de 2026 (US$ 482), la multa va de US$ 120,50 a US$ 602,50. -/
example : multaAunConRecaudacionValida 12050 (usd 482) = true ∧
    multaAunConRecaudacionValida 60250 (usd 482) = true ∧
    multaAunConRecaudacionValida 60251 (usd 482) = false := by decide

example : multaPorTributoNoCobrado (usd 950) = usd 950 := by decide

/-! ## Arts. 556, 557 y 559: utilidades en la venta de inmuebles urbanos -/

/-- Art. 557: "las municipalidades deducirán de las utilidades los valores
pagados por concepto de contribuciones especiales de mejoras y concesión
onerosa de derechos". Art. 559: "Además de las deducciones que hayan de
efectuarse por mejoras y costo de adquisición". Utilidad antes de la deducción
por años del Art. 559. -/
def utilidadEnLaVenta (precioDeVenta costoDeAdquisicion mejoras contribucionesYConcesion : Nat) :
    Nat :=
  precioDeVenta - costoDeAdquisicion - mejoras - contribucionesYConcesion

/-- Art. 559, literal a): se deducirá "El cinco por ciento (5%) de las
utilidades líquidas por cada año que haya transcurrido a partir del momento de
la adquisición hasta la venta, sin que en ningún caso, el impuesto al que se
refiere esta sección pueda cobrarse una vez transcurridos veinte años a partir
de la adquisición". Literal b): "La desvalorización de la moneda, según informe
al respecto del Banco Central." Años completos (I-726). -/
def utilidadImponible (utilidadLiquida aniosDesdeLaAdquisicion desvalorizacion : Nat) : Nat :=
  if 20 ≤ aniosDesdeLaAdquisicion then 0
  else utilidadLiquida - porcentaje (5 * aniosDesdeLaAdquisicion) utilidadLiquida - desvalorizacion

/-- Art. 556: "Se establece el impuesto del diez por ciento (10%) sobre las
utilidades y plusvalía que provengan de la transferencia de inmuebles urbanos,
porcentaje que se podrá modificar mediante ordenanza." La tarifa va en por
ciento; la de la ley es 10. -/
def impuestoUtilidades (tarifa utilidadImponible : Nat) : Nat :=
  porcentaje tarifa utilidadImponible

/-- Los dos límites del Art. 559 coinciden: a los veinte años la deducción del
cinco por ciento anual ya alcanza toda la utilidad. -/
theorem deduccion_agota_la_utilidad_a_los_veinte (u : Nat) :
    u - porcentaje (5 * 20) u = 0 := by
  simp only [porcentaje]
  omega

/-- Cuanto más tiempo se tuvo el inmueble, menor la utilidad imponible. -/
theorem utilidad_imponible_decrece (u a b d : Nat) (h : a ≤ b) :
    utilidadImponible u b d ≤ utilidadImponible u a d := by
  simp only [utilidadImponible, porcentaje]
  have : u * (5 * a) / 100 ≤ u * (5 * b) / 100 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left u (by omega))
  repeat' split
  all_goals omega

/-- Comprar en US$ 60 000, vender en US$ 100 000 a los seis años: la utilidad
de US$ 40 000 baja 30 % y paga US$ 2 800. -/
example :
    impuestoUtilidades 10 (utilidadImponible (utilidadEnLaVenta (usd 100000) (usd 60000) 0 0) 6 0)
      = usd 2800 := by decide

end LeyesEcuador.COOTAD
