import LeyesEcuador.CodigoTrabajo.CausasTerminacion

/-!
# Desahucio, despido e indemnizaciones (Código del Trabajo, Arts. 184, 185, 188 y 190 a 195)

Autor: Daniel Sánchez

Completa `Terminacion.lean`, que ya calcula la bonificación por desahucio
(Art. 185, inciso primero) y la indemnización por despido intempestivo
(Art. 188, incisos 1 a 4). Aquí quedan los plazos del desahucio, el cálculo del
trabajo a destajo, el depósito en 48 horas, la mejora por acuerdo, la
indemnización al empleador por falta de desahucio, el cambio de ocupación, la
liquidación del negocio y el incumplimiento del contrato por obra.

Un mes de remuneración tiene 30 días (I-09), un año tiene 365 días (I-02) y
las divisiones se redondean hacia abajo (I-01).

Quedan sin regla que se pueda calcular el Art. 186 y el Art. 189 (derogados
en 2015) y el resto del Art. 184 (la forma de notificar el desahucio remite
al capítulo de procedimiento). La nota de la Corte Nacional de Justicia que
Lexis pone bajo el Art. 188 (la "última mejor remuneración") no es ley y no
se modela.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 184: aviso del desahucio -/

/-- Art. 184: "Dicha notificación se realizará con al menos quince días del
cese definitivo de las labores, dicho plazo puede reducirse por la aceptación
expresa del empleador al momento del aviso." -/
def desahucioConAvisoValido (diasDeAnticipacion : Nat) (empleadorAceptaReducir : Bool) :
    Bool :=
  decide (15 ≤ diasDeAnticipacion) || empleadorAceptaReducir

/-- Quince días bastan; catorce, solo con aceptación del empleador. -/
example : desahucioConAvisoValido 15 false = true := by decide

example : desahucioConAvisoValido 14 false = false := by decide

example : desahucioConAvisoValido 14 true = true := by decide

/-! ## Art. 185: liquidación en quince días -/

/-- Art. 185, inciso tercero: "El empleador, en el plazo de quince días
posteriores al aviso del desahucio, procederá a liquidar el valor que
representan las bonificaciones correspondientes y demás derechos que le
correspondan a la persona trabajadora". Día límite para liquidar, contado
desde el día del aviso. -/
def diaLimiteDeLiquidacion (diaDelAviso : Nat) : Nat := diaDelAviso + 15

/-- Art. 184: el primer día en que puede cesar el trabajo sin aceptación
expresa del empleador. -/
def primerDiaDeCeseSinAceptacion (diaDelAviso : Nat) : Nat := diaDelAviso + 15

/-- Con el aviso mínimo, el empleador debe liquidar el mismo día en que
termina el trabajo: los Arts. 184 y 185 coinciden. -/
theorem liquidar_el_ultimo_dia (d : Nat) :
    diaLimiteDeLiquidacion d = primerDiaDeCeseSinAceptacion d := rfl

/-! ## Art. 188: destajo, depósito, mejora y jubilación -/

/-- Art. 188: "Si el trabajo fuere a destajo, se fijará la remuneración mensual
a base del promedio percibido por el trabajador en el año anterior al despido,
o durante el tiempo que haya servido si no llegare a un año." Lo percibido
cada mes, del más antiguo al más reciente; cuentan los últimos doce. -/
def remuneracionMensualADestajo (percibidoPorMes : List Centavos) : Centavos :=
  let ultimoAnio := percibidoPorMes.reverse.take 12
  ultimoAnio.sum / ultimoAnio.length

/-- Quien cobró lo mismo cada mes tiene esa remuneración mensual. -/
theorem destajo_constante (x : Centavos) {n : Nat} (hn : 0 < n) (h : n ≤ 12) :
    remuneracionMensualADestajo (List.replicate n x) = x := by
  simp only [remuneracionMensualADestajo, List.reverse_replicate,
    List.take_replicate, List.sum_replicate_nat, List.length_replicate]
  have : min 12 n = n := by omega
  rw [this]
  exact Nat.mul_div_cancel_left x hn

/-- Tres meses de destajo, de US$ 300, US$ 450 y US$ 600, dan US$ 450 al
mes. -/
example : remuneracionMensualADestajo [usd 300, usd 450, usd 600] = usd 450 := by decide

/-- Art. 188: "En el caso del trabajador que hubiere cumplido veinte años, y
menos de veinticinco años de trabajo, continuada o interrumpidamente,
adicionalmente tendrá derecho a la parte proporcional de la jubilación
patronal, de acuerdo con las normas de este Código." Solo se decide si hay
derecho; el monto lo fija el Art. 216 (`JubilacionPatronal.lean`). -/
def derechoAParteProporcionalDeJubilacion (diasDeServicio : Nat) : Bool :=
  decide (20 * 365 ≤ diasDeServicio) && decide (diasDeServicio < 25 * 365)

/-- Con veinticinco años o más, el derecho es a la jubilación completa, no a
la parte proporcional. -/
theorem sin_parte_proporcional_desde_25_anios {d : Nat} (h : 25 * 365 ≤ d) :
    derechoAParteProporcionalDeJubilacion d = false := by
  simp [derechoAParteProporcionalDeJubilacion]
  omega

/-- Art. 188: "Las indemnizaciones por despido, previstas en este artículo,
podrán ser mejoradas por mutuo acuerdo entre las partes, mas no por los
Tribunales de Conciliación y Arbitraje." Lo que se paga: lo acordado, si
mejora la ley, y nunca menos que la indemnización legal (Art. 326.2 de la
Constitución). Un tribunal de conciliación solo puede conceder la legal. -/
def indemnizacionFinal (legal acordado : Centavos) (porTribunalDeConciliacion : Bool) :
    Centavos :=
  if porTribunalDeConciliacion then legal else valorEfectivo acordado legal

/-- Ningún acuerdo ni sentencia baja de la indemnización legal. -/
theorem final_ge_legal (l a : Centavos) (t : Bool) : l ≤ indemnizacionFinal l a t := by
  simp only [indemnizacionFinal]
  split
  · exact Nat.le_refl _
  · exact minimo_le_valorEfectivo a l

/-- Un tribunal de conciliación no puede mejorar la indemnización. -/
theorem tribunal_no_mejora (l a : Centavos) : indemnizacionFinal l a true = l := by
  simp [indemnizacionFinal]

/-- Un acuerdo que mejora la indemnización legal se respeta. -/
theorem acuerdo_mejor_se_respeta {l a : Centavos} (h : l ≤ a) :
    indemnizacionFinal l a false = a := by
  simp [indemnizacionFinal, valorEfectivo_de_mejora h]

/-- Art. 188: "en las siguientes cuarenta y ocho horas deberá depositar el
valor total que le corresponda percibir al trabajador despedido por concepto
de indemnizaciones." Plazo contado desde que el empleador se ratifica en el
despido. -/
def depositoEnPlazo (horasDesdeLaRatificacion : Nat) : Bool :=
  decide (horasDesdeLaRatificacion ≤ 48)

/-- Qué ordena la autoridad cuando el empleador dejó constancia escrita de
despedir. -/
inductive OrdenDeLaAutoridad where
  /-- Depositar las indemnizaciones en 48 horas. -/
  | depositar
  /-- Reintegrar al trabajador de inmediato. -/
  | reintegrar
  deriving Repr, DecidableEq

/-- Art. 188: "Si el empleador en la indicada comparecencia no se ratifica en
el despido constante en el escrito pertinente, alegando para el efecto que el
escrito donde consta el despido no es de su autoría o de representantes de la
empresa con capacidad para dar por terminadas las relaciones laborales, se
dispondrá el reintegro inmediato del trabajador a sus labores." Si se
ratifica, debe depositar. -/
def ordenTrasLaComparecencia (seRatifica : Bool) : OrdenDeLaAutoridad :=
  if seRatifica then .depositar else .reintegrar

/-! ## Art. 190: falta de desahucio del trabajador -/

/-- Art. 190: "El trabajador que sin causa justificada y sin dejar reemplazo
aceptado por el empleador, abandonare intempestivamente el trabajo, es decir
sin previo desahucio, pagará al empleador una suma equivalente a quince días
de la remuneración." Quince días son medio mes (I-09). -/
def indemnizacionAlEmpleadorPorFaltaDeDesahucio (sinCausaJustificada sinReemplazo : Bool)
    (remuneracionMensual : Centavos) : Centavos :=
  if sinCausaJustificada && sinReemplazo then remuneracionMensual * 15 / 30 else 0

/-- Es la mitad de la remuneración mensual. -/
theorem falta_de_desahucio_es_medio_mes (r : Centavos) :
    indemnizacionAlEmpleadorPorFaltaDeDesahucio true true r = r / 2 := by
  simp only [indemnizacionAlEmpleadorPorFaltaDeDesahucio, Bool.true_and, ↓reduceIte,
    Centavos]
  omega

/-- Con causa justificada o dejando reemplazo, no se paga. -/
theorem con_causa_no_se_paga (s : Bool) (r : Centavos) :
    indemnizacionAlEmpleadorPorFaltaDeDesahucio false s r = 0 := by
  simp [indemnizacionAlEmpleadorPorFaltaDeDesahucio]

/-- Con el salario básico de US$ 482, quince días son US$ 241. -/
example : indemnizacionAlEmpleadorPorFaltaDeDesahucio true true (usd 482) = usd 241 := by
  decide

/-! ## Art. 192: cambio de ocupación -/

/-- Art. 192: "Si por orden del empleador un trabajador fuere cambiado de
ocupación actual sin su consentimiento, se tendrá esta orden como despido
intempestivo, aun cuando el cambio no implique mengua de remuneración o
categoría, siempre que lo reclamare el trabajador dentro de los sesenta días
siguientes a la orden del empleador." El segundo inciso, sobre los obreros de
los cuerpos de bomberos, no cambia la ocupación sino la dependencia y no se
modela. -/
def cambioDeOcupacionEsDespido (consintio : Bool) (diasDesdeLaOrden : Nat) (reclamo : Bool) :
    Bool :=
  !consintio && reclamo && decide (diasDesdeLaOrden ≤ 60)

/-- Aunque el sueldo no baje, el cambio sin consentimiento reclamado a tiempo
es despido. -/
example : cambioDeOcupacionEsDespido false 60 true = true := by decide

example : cambioDeOcupacionEsDespido false 61 true = false := by decide

example : cambioDeOcupacionEsDespido true 10 true = false := by decide

/-! ## Art. 193: liquidación del negocio -/

/-- Art. 193: "Los empleadores que fueren a liquidar definitivamente sus
negocios darán aviso a los trabajadores con anticipación de un mes, y este
anuncio surtirá los mismos efectos que el desahucio." Meses completos de
anticipación (I-114). -/
def avisoDeLiquidacionSuficiente (mesesDeAnticipacion : Nat) : Bool :=
  decide (1 ≤ mesesDeAnticipacion)

/-- Art. 193: "deberá pagar a los trabajadores cesantes la bonificación e
indemnización previstas en los artículos 185 y 188 de este Código,
respectivamente". Es la liquidación del despido, sin perjuicio de lo
pactado en negociación colectiva. -/
def pagoPorLiquidacionDelNegocio (remuneracion : Centavos) (diasDeServicio : Nat) :
    Centavos :=
  liquidacionDespido remuneracion diasDeServicio

/-- Art. 193: "Si el empleador reabriere la misma empresa o negocio dentro del
plazo de un año, sea directamente o por interpuesta persona, está obligado a
admitir a los trabajadores que le servían, en las mismas condiciones que
antes o en otras mejores." Días desde el cierre. -/
def debeReadmitir (diasDesdeElCierre : Nat) : Bool :=
  decide (diasDesdeElCierre ≤ 365)

/-! ## Art. 194: incumplimiento del empleador en el trabajo por obra -/

/-- Art. 194: "si el empleador no cumpliere el contrato o lo interrumpiere,
pagará al trabajador el valor de la parte ejecutada con más un tanto por
ciento que, discrecionalmente, fijará la autoridad que conozca del asunto".
El porcentaje lo fija la autoridad y el texto no lo limita (I-120). -/
def pagoPorIncumplimientoDelEmpleador (parteEjecutada porcentajeFijado : Nat) : Centavos :=
  parteEjecutada + porcentaje porcentajeFijado parteEjecutada

/-- Nunca se paga menos que la parte ejecutada. -/
theorem incumplimiento_ge_parte_ejecutada (parte pct : Nat) :
    parte ≤ pagoPorIncumplimientoDelEmpleador parte pct := by
  simp only [pagoPorIncumplimientoDelEmpleador, Centavos]
  omega

/-! ## Art. 195: incumplimiento del trabajador en el trabajo por obra -/

/-- Art. 195: el trabajador que rehuyere la obra "podrá ser compelido por la
respectiva autoridad del trabajo a llevarla a cabo o a indemnizar al
empleador mediante la rebaja del uno por ciento sobre el precio pactado, por
cada día de retardo, hasta la fecha de la entrega." El texto no pone tope: la
rebaja puede pasar del precio (I-121). -/
def rebajaPorRetardo (precioPactado diasDeRetardo : Nat) : Centavos :=
  precioPactado * diasDeRetardo / 100

/-- Más retraso nunca da una rebaja menor. -/
theorem rebaja_monotona (p : Nat) {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    rebajaPorRetardo p d₁ ≤ rebajaPorRetardo p d₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul_left p h)

/-- Con cien días de retraso la rebaja es todo el precio. -/
theorem rebaja_cien_dias (p : Nat) : rebajaPorRetardo p 100 = p := by
  simp [rebajaPorRetardo]

/-- Pasados cien días la rebaja supera el precio pactado (desde un precio de
cien centavos): el texto no lo impide. -/
theorem rebaja_supera_el_precio {p : Nat} (hp : 100 ≤ p) {d : Nat} (hd : 101 ≤ d) :
    p < rebajaPorRetardo p d := by
  simp only [rebajaPorRetardo]
  have h1 : p * 101 ≤ p * d := Nat.mul_le_mul_left p hd
  rw [Nat.lt_div_iff_mul_lt (by decide)]
  generalize p * d = x at *
  omega

end LeyesEcuador.CodigoTrabajo
