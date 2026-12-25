import LeyesEcuador.Basico

/-!
# Capital, reservas y solvencia (Código Orgánico Monetario y Financiero, Arts. 165, 168, 190, 190.1, 193, 303, 392, 399, 404, 405, 423 y 447)

Autor: Daniel Sánchez

El capital pagado frente al autorizado, la reserva legal, la relación mínima
de patrimonio técnico (9 %) y de apalancamiento (4 %), los colchones que pueden
exigir las superintendencias, el tope del patrimonio técnico secundario, la
garantía del 140 % por deficiencias, las causales de liquidación forzosa que
tienen número, el capital mínimo de un banco y el umbral del segmento 1.

Los montos van en centavos de dólar como `Nat` y las relaciones se comparan sin
dividir, multiplicando en cruz. Los puntos porcentuales se expresan en puntos
básicos (1 % = 100). Los Arts. 190 y 190.1 son los que dio la ley del
R.O.-S. 142, 13-X-2025.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Art. 165: capital -/

/-- Art. 165: "El capital suscrito y pagado será al menos el 50% del monto del
capital autorizado." -/
def capitalPagadoSuficiente (autorizado pagado : Nat) : Bool := decide (autorizado ≤ 2 * pagado)

example : capitalPagadoSuficiente 1000 500 = true := by decide
example : capitalPagadoSuficiente 1000 499 = false := by decide

/-! ## Arts. 168 y 404: reserva legal -/

/-- Art. 168: las entidades deben "constituir un fondo de reserva legal que
ascenderá al menos al 50% de su capital suscrito y pagado". -/
def reservaLegalCompleta (reserva capitalPagado : Nat) : Bool := decide (capitalPagado ≤ 2 * reserva)

/-- Art. 168: "Para formar esta reserva legal, las entidades financieras
destinarán, por lo menos el 10% de sus utilidades anuales." Mínimo que debe ir
a la reserva este año: el 10 % de la utilidad, sin pasar de lo que falta para
el 50 % del capital (I-1410). -/
def aporteMinimoReservaLegal (utilidad reserva capitalPagado : Nat) : Nat :=
  if capitalPagado ≤ 2 * reserva then 0
  else min (porcentaje 10 utilidad) ((capitalPagado + 1) / 2 - reserva)

/-- Art. 404: "Las entidades financieras privadas, deberán mantener el fondo de
reserva legal en los términos del artículo 168." -/
def aporteMinimoReservaLegalPrivada : Nat → Nat → Nat → Nat := aporteMinimoReservaLegal

/-- El Art. 404 no agrega nada: es el Art. 168. -/
theorem reserva_privada_es_168 (u r c : Nat) :
    aporteMinimoReservaLegalPrivada u r c = aporteMinimoReservaLegal u r c := rfl

/-- Con la reserva completa no hay aporte mínimo. -/
theorem sin_aporte_con_reserva_completa {r c : Nat} (h : reservaLegalCompleta r c = true)
    (u : Nat) : aporteMinimoReservaLegal u r c = 0 := by
  have h' : c ≤ 2 * r := of_decide_eq_true h
  simp [aporteMinimoReservaLegal, h']

/-- El aporte mínimo nunca pasa del 10 % de la utilidad. -/
theorem aporte_reserva_le_diez (u r c : Nat) :
    aporteMinimoReservaLegal u r c ≤ porcentaje 10 u := by
  unfold aporteMinimoReservaLegal
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

/-- Utilidad de US$ 1 millón, capital de US$ 20 millones y reserva de US$ 2
millones: van al menos US$ 100.000. -/
example : aporteMinimoReservaLegal (usd 1000000) (usd 2000000) (usd 20000000) = usd 100000 := by
  decide

/-- Si a la reserva le faltan US$ 30.000 para el 50 %, basta con eso. -/
example : aporteMinimoReservaLegal (usd 1000000) (usd 9970000) (usd 20000000) = usd 30000 := by
  decide

/-! ## Art. 190: solvencia -/

/-- Art. 190: las entidades están obligadas "a mantener en todo tiempo, una
relación entre su patrimonio técnico y la suma ponderada por riesgo de sus
activos y contingentes, no inferior al nueve por ciento (9%)". -/
def solvenciaSuficiente (patrimonioTecnico activosPonderados : Nat) : Bool :=
  decide (activosPonderados * 9 ≤ patrimonioTecnico * 100)

/-- Art. 190: "La relación entre el patrimonio técnico y los activos totales y
contingentes de las entidades de los sectores financieros público, privado y
las de los segmentos 1 y 2 del sector financiero popular y solidario no podrá
ser inferior al cuatro por ciento (4%)." -/
def apalancamientoSuficiente (patrimonioTecnico activosYContingentes : Nat) : Bool :=
  decide (activosYContingentes * 4 ≤ patrimonioTecnico * 100)

/-- Art. 190: el colchón contracíclico es "un incremento entre 0,5 y 2,5
puntos porcentuales, por efecto contra cíclico". En puntos básicos; cero si la
superintendencia no lo exige. -/
def colchonContraciclicoValido (pb : Nat) : Bool :=
  pb == 0 || (decide (50 ≤ pb) && decide (pb ≤ 250))

/-- Art. 190: el colchón sistémico es "un incremento entre el 1,0 a 3,5 puntos
porcentuales, si la institución financiera o el grupo financiero es calificado
en situación de causal de riesgo sistémico". En puntos básicos. -/
def colchonSistemicoValido (pb : Nat) : Bool :=
  pb == 0 || (decide (100 ≤ pb) && decide (pb ≤ 350))

/-- Los dos colchones juntos no pasan de seis puntos porcentuales sobre la
exigencia de patrimonio técnico primario. -/
theorem colchones_hasta_seis_puntos {c s : Nat} (hc : colchonContraciclicoValido c = true)
    (hs : colchonSistemicoValido s = true) : c + s ≤ 600 := by
  simp only [colchonContraciclicoValido, colchonSistemicoValido, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc hs
  omega

/-- Medio punto es el colchón contracíclico mínimo; menos no es válido. -/
example : colchonContraciclicoValido 50 = true ∧ colchonContraciclicoValido 40 = false := by
  decide

/-! ## Art. 190.1: patrimonio técnico -/

/-- Art. 190.1: "El total del patrimonio técnico secundario estará limitado en
su monto a un máximo del 100% del total del patrimonio técnico primario."
Patrimonio técnico que computa. -/
def patrimonioTecnicoTotal (primario secundario : Nat) : Nat := primario + min secundario primario

/-- El patrimonio técnico nunca pasa del doble del primario. -/
theorem total_le_doble_primario (p s : Nat) : patrimonioTecnicoTotal p s ≤ 2 * p := by
  simp only [patrimonioTecnicoTotal]
  omega

/-- Más patrimonio secundario nunca baja el total. -/
theorem total_monotono_secundario (p : Nat) {s s' : Nat} (h : s ≤ s') :
    patrimonioTecnicoTotal p s ≤ patrimonioTecnicoTotal p s' := by
  simp only [patrimonioTecnicoTotal]
  omega

/-- Art. 190.1: "Las deficiencias de patrimonio técnico requerido tendrán que
ser cubiertas en un plazo máximo de tres meses". -/
def deficienciaCubiertaATiempo (mesesDesdeLaDeficiencia : Nat) : Bool :=
  decide (mesesDesdeLaDeficiencia ≤ 3)

/-- Art. 190.1: los accionistas mayoritarios constituyen una garantía
"equivalente a por lo menos el 140% de la deficiencia detectada, por un plazo de
seis meses a favor de la Superintendencia de Bancos". -/
def garantiaPorDeficienciaSuficiente (deficiencia garantia mesesDeVigencia : Nat) : Bool :=
  decide (deficiencia * 140 ≤ garantia * 100) && decide (6 ≤ mesesDeVigencia)

/-- Una deficiencia de US$ 1 millón pide una garantía de US$ 1,4 millones. -/
example : garantiaPorDeficienciaSuficiente (usd 1000000) (usd 1400000) 6 = true := by decide
example : garantiaPorDeficienciaSuficiente (usd 1000000) (usd 1399999) 6 = false := by decide

/-! ## Art. 193: entidades en el extranjero -/

/-- Art. 193: la solvencia de una entidad extranjera con "participación
accionarial de una entidad financiera ecuatoriana por más del 20% del capital"
no puede ser inferior "al 9% de la relación entre el patrimonio técnico y los
activos ponderados por riesgo". Con el mínimo de la Junta en puntos básicos,
rige "el mayor de los dos". -/
def solvenciaExteriorSuficiente (participacionPb minimoJuntaPb patrimonioTecnico
    activosPonderados : Nat) : Bool :=
  !decide (2000 < participacionPb) ||
    decide (activosPonderados * max 900 minimoJuntaPb ≤ patrimonioTecnico * 10000)

/-- Con más del 20 % de participación, la entidad del exterior nunca puede tener
menos solvencia que la que el Art. 190 exige en el Ecuador. -/
theorem exterior_al_menos_190 {q j pt a : Nat} (hq : 2000 < q)
    (h : solvenciaExteriorSuficiente q j pt a = true) : solvenciaSuficiente pt a = true := by
  simp only [solvenciaExteriorSuficiente, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h
  apply decide_eq_true
  rcases h with h | h
  · exact absurd hq h
  · have hm : a * 900 ≤ a * max 900 j := Nat.mul_le_mul_left a (Nat.le_max_left 900 j)
    omega

/-! ## Art. 303: causales de liquidación forzosa con número -/

/-- Art. 303, numeral 5: "Por pérdidas del 50% o más del capital social o el
capital suscrito y pagado, que no pudieran ser cubiertas con las reservas de la
entidad". Pérdidas netas de reservas (I-1411). -/
def causalPerdidas (perdidas reservas capitalPagado : Nat) : Bool :=
  decide (capitalPagado ≤ 2 * (perdidas - reservas))

/-- Art. 303, numeral 7: "Cuando cualquiera de los indicadores de solvencia sea
inferior al cincuenta por ciento (50%) del nivel mínimo requerido". Indicador
y mínimo en la misma unidad. -/
def causalSolvencia (indicador minimo : Nat) : Bool := decide (2 * indicador < minimo)

/-- Con el mínimo del Art. 190 (9 %, 900 puntos básicos), la causal se activa
por debajo de 4,5 %. -/
example : causalSolvencia 449 900 = true ∧ causalSolvencia 450 900 = false := by decide

/-- Quien cumple el mínimo nunca está en la causal del numeral 7. -/
theorem sin_causal_si_cumple {i m : Nat} (h : m ≤ i) : causalSolvencia i m = false := by
  simp only [causalSolvencia, decide_eq_false_iff_not]
  omega

/-- Art. 303, numeral 8: "Por acumular dos meses de incumplimiento en el pago de
aportes y contribuciones al Seguro de Depósitos y/o Fondo de Liquidez". -/
def causalAportesImpagos (mesesImpagos : Nat) : Bool := decide (2 ≤ mesesImpagos)

/-- Art. 303, numeral 6: para las entidades populares y solidarias fuera del
segmento 1 en zonas de difícil acceso, la causal "se configura si dentro de
setenta y dos horas de requerido el pago de obligaciones, estas no fueran
satisfechas". -/
def causalImpagoZonaDificil (horasDesdeElRequerimiento : Nat) (pagado : Bool) : Bool :=
  !pagado && decide (72 < horasDesdeElRequerimiento)

/-- Art. 303, numeral 12: "Cuando los administradores de la entidad abandonen
sus cargos y no sea posible designar sus reemplazos en un plazo no mayor de
treinta días". -/
def causalAbandono (diasSinReemplazo : Nat) : Bool := decide (30 < diasSinReemplazo)

/-- Art. 303, último inciso: ante riesgo sistémico, el organismo de control "en
el término de veinte (20) días elaborará un plan que permita una ejecución
progresiva de los procesos de liquidación". Días hábiles. -/
def planProgresivoATiempo (diasHabiles : Nat) : Bool := decide (diasHabiles ≤ 20)

/-! ## Art. 392: capital mínimo de un banco -/

/-- Art. 392, numeral 1: el capital suscrito y pagado mínimo para constituir un
banco es "USD 11000.000.00 (once millones de dólares de los Estados Unidos de
América)". Es el valor de la ley; la Junta lo actualiza cada año con el índice
de precios al consumidor, y el valor actualizado es un dato. -/
def capitalMinimoBanco : Nat := usd 11000000

/-- Art. 392: "Los aportes de capital de los bancos deberán pagarse totalmente
en dinero, salvo que la Superintendencia de Bancos autorice que se capitalicen
obligaciones por compensación de créditos." Puede constituirse si la suma alcanza el
mínimo vigente. -/
def capitalConstitucionSuficiente (minimoVigente pagadoEnDinero capitalizadoPorCompensacion : Nat)
    (autorizadoPorLaSuperintendencia : Bool) : Bool :=
  decide (minimoVigente ≤ pagadoEnDinero +
    (if autorizadoPorLaSuperintendencia then capitalizadoPorCompensacion else 0))

example : capitalConstitucionSuficiente capitalMinimoBanco (usd 10000000) (usd 1000000) true = true ∧
    capitalConstitucionSuficiente capitalMinimoBanco (usd 10000000) (usd 1000000) false = false := by
  decide

/-! ## Art. 399: accionistas -/

/-- Art. 399: "Las entidades financieras privadas deberán contar en todo tiempo
al menos con dos accionistas." -/
def accionistasSuficientes (n : Nat) : Bool := decide (2 ≤ n)

/-- Art. 399: el organismo de control califica a los accionistas "cuando su
participación en el capital de la entidad financiera sea del 6% o más".
Participación en puntos básicos. -/
def requiereCalificacion (participacionPb : Nat) : Bool := decide (600 ≤ participacionPb)

/-! ## Art. 405: reparto de utilidades de las entidades privadas -/

/-- Art. 405: las utilidades se reparten "siempre que se cumplan las siguientes
condiciones": numeral 1, "Estén constituidas todas las provisiones, ajustes y
reservas exigidas"; numeral 2, "El cumplimiento de los límites establecidos en
las disposiciones relativas a solvencia, liquidez, patrimonio técnico,
vinculación, activos, contingentes y límites de crédito." -/
def puedeRepartirUtilidades (provisionesYReservasConstituidas cumpleLimites : Bool) : Bool :=
  provisionesYReservasConstituidas && cumpleLimites

/-- Una entidad bajo el 9 % de solvencia no puede repartir utilidades. -/
theorem sin_reparto_bajo_el_minimo {pt a : Nat} (h : solvenciaSuficiente pt a = false)
    (p : Bool) : puedeRepartirUtilidades p (solvenciaSuficiente pt a) = false := by
  simp [puedeRepartirUtilidades, h]

/-! ## Art. 423: solvencia de los grupos financieros -/

/-- Art. 423: "se deducirá del patrimonio técnico total de la cabeza de grupo el
capital invertido en sus subsidiarias y afiliadas". Las demás deducciones las
fija la Junta. -/
def patrimonioTecnicoCabezaDeGrupo (patrimonioTecnicoTotal capitalInvertido : Nat) : Nat :=
  patrimonioTecnicoTotal - capitalInvertido

/-- La deducción nunca aumenta el patrimonio técnico de la cabeza de grupo. -/
theorem deduccion_no_aumenta (p c : Nat) : patrimonioTecnicoCabezaDeGrupo p c ≤ p :=
  Nat.sub_le p c

/-! ## Art. 447: segmento 1 -/

/-- Art. 447: el segmento 1 "incluirá a las entidades con un nivel de activos
superior a USD 80000.000,00". Es el umbral de la ley; la Junta lo actualiza
cada año con el índice de precios al consumidor. -/
def umbralSegmento1 : Nat := usd 80000000

/-- Una cooperativa está en el segmento 1 con activos sobre el umbral
vigente. -/
def enSegmento1 (umbralVigente activos : Nat) : Bool := decide (umbralVigente < activos)

example : enSegmento1 umbralSegmento1 (usd 80000000) = false := by decide
example : enSegmento1 umbralSegmento1 (usd 80000000 + 1) = true := by decide

end LeyesEcuador.CodigoMonetario
