import LeyesEcuador.CodigoTrabajo.FondoReservaDisponibilidad

/-!
# Fondo de reserva, cesantía y seguro de desempleo (Ley de Seguridad Social, Arts. 79, 274, 275, 275.1, 279 a 282, 285 e innumerados)

Autor: Daniel Sánchez

Quién tiene fondo de reserva y cuánto deposita el empleador, cuándo se puede
retirar, qué es la cesantía y cuándo se paga su fondo, los requisitos, la
cuantía fija, la duración y el pago del seguro de desempleo, y el orden de los
derechohabientes de la cesantía.

El fondo de reserva lo crea el Código del Trabajo (Arts. 196 a 202, en
`FondoReserva.lean` y `FondoReservaDisponibilidad.lean`). Aquí no se redefine:
se prueba que la Ley de Seguridad Social pide lo mismo (Arts. 275 y 282) y
cuánto se acerca el depósito mensual del 8,33 % (Art. 280) al mes por año del
Código.

Los innumerados del seguro de desempleo se nombran por su identificador del
ledger, por ejemplo `innumerado-tras-275.1-2`. Un año tiene 365 días (I-02) y
los porcentajes se redondean hacia abajo (I-01). Las lecturas que el texto no
fija son I-809 a I-813 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LeySeguridadSocial

/-! ## Arts. 275 y 282: el fondo de reserva del Código del Trabajo -/

/-- Art. 275: el IESS recauda el fondo de reserva de los afiliados "que
prestaren servicios por más de un (1) año para un mismo empleador". -/
def iessRecaudaFondoDeReserva (diasConElMismoEmpleador : Nat) : Bool :=
  365 < diasConElMismoEmpleador

/-- Art. 282: "La aportación obligatoria del empleador para el Fondo de
Reserva será equivalente a un mes de remuneración, por cada año completo
posterior al primero de sus servicios, conforme lo dispone el Código del
Trabajo." -/
def aportacionAcumuladaAlFondo (remuneracion : Centavos) (diasDeServicio : Nat) : Centavos :=
  (diasDeServicio / 365 - 1) * remuneracion

/-- El Art. 282 es la misma regla que el Art. 196 del Código del Trabajo. -/
theorem art_282_igual_al_196 (r : Centavos) (d : Nat) :
    aportacionAcumuladaAlFondo r d = CodigoTrabajo.fondoDeReserva r d := rfl

/-- Cuando el IESS no recauda (un año o menos con el mismo empleador), el
Código del Trabajo tampoco genera fondo: los Arts. 275 y 197 coinciden. -/
theorem sin_recaudacion_sin_fondo (r : Centavos) {d : Nat}
    (h : iessRecaudaFondoDeReserva d = false) : CodigoTrabajo.fondoDeReserva r d = 0 := by
  simp only [iessRecaudaFondoDeReserva, decide_eq_false_iff_not] at h
  exact CodigoTrabajo.sin_fondo_antes_del_primer_anio r (by omega)

/-! ## Art. 280: depósito mensual del 8,33 % -/

/-- Art. 280, último inciso: "Los fondos de reserva de los trabajadores
públicos y privados se depositarán mensualmente en el Instituto Ecuatoriano de
Seguridad Social, en el equivalente al ocho punto treinta y tres por ciento
(8,33%) de la materia gravada, conjuntamente con el pago de los aportes
mensuales." En diezmilésimas: 833. -/
def depositoMensualDelFondo (materiaGravada : Centavos) : Centavos :=
  materiaGravada * 833 / 10000

/-- Doce depósitos del 8,33 % nunca pasan de un mes de remuneración: el
porcentaje redondea un doceavo hacia abajo. -/
theorem doce_depositos_le_un_mes (r : Nat) : 12 * depositoMensualDelFondo r ≤ r := by
  simp only [depositoMensualDelFondo, Centavos]
  omega

/-- Y se quedan cortos en menos del 0,04 % del mes, más el redondeo de doce
centavos: un año de depósitos es, a efectos prácticos, el mes por año del
Art. 196 del Código del Trabajo (I-809). -/
theorem doce_depositos_casi_un_mes (r : Nat) :
    r ≤ 12 * depositoMensualDelFondo r + r / 2500 + 12 := by
  simp only [depositoMensualDelFondo, Centavos]
  omega

/-- Con US$ 482 al mes, doce depósitos dan US$ 481,80. -/
example : 12 * depositoMensualDelFondo (usd 482) = 48180 := by decide

/-- Art. 79: "Con la excepción prevista en el Código del Trabajo, toda
transacción, pago o entrega que se hiciere directamente al trabajador
relacionada con aportes, descuentos o fondos de reserva, será nula y no
obligará al Instituto." Un pago directo vale solo en la excepción del Código. -/
def pagoDirectoValido (excepcionDelCodigoDelTrabajo : Bool) : Bool :=
  excepcionDelCodigoDelTrabajo

/-- La excepción del Código es el pago mensual y directo del Art. 201: en ese
caso el fondo no se deposita en el IESS. Fuera de ella, el pago directo es
nulo y, como en el Art. 199 del Código, el fondo sigue debido entero. -/
theorem pago_directo_fuera_de_excepcion (f p : Centavos) :
    pagoDirectoValido false = false ∧ CodigoTrabajo.fondoTrasUnPago f p false = f ∧
      CodigoTrabajo.fondoSeDepositaEnIess true false = false := by
  simp [pagoDirectoValido, CodigoTrabajo.fondoTrasUnPago, CodigoTrabajo.fondoSeDepositaEnIess]

/-! ## Arts. 279 a 281: retiro del fondo de reserva -/

/-- Las causas por las que la ley permite retirar el fondo de reserva. -/
inductive CausaDeRetiroDelFondo where
  /-- Art. 279: derecho a prestaciones de invalidez o vejez. -/
  | invalidezOVejez
  /-- Art. 280: treinta y seis o más aportaciones, a pedido del afiliado. -/
  | treintaYSeisAportaciones (aportaciones : Nat)
  /-- Art. 280: cesante por dos meses o más. -/
  | cesantia (mesesCesante : Nat)
  /-- Art. 280: derechohabientes del afiliado fallecido. -/
  | fallecimiento
  /-- Art. 280: el afiliado cumplió la edad mínima de jubilación. -/
  | edadMinimaDeJubilacion
  /-- `innumerado-tras-280-1`: el IESS "devolverá mensualmente los fondos de
  reserva a los trabajadores de la construcción", "sin perjuicio del número de
  aportaciones que tengan en su cuenta individual". -/
  | construccion
  /-- Cualquier otra causa. -/
  | otra
  deriving Repr, DecidableEq

/-- Art. 279: "Tendrá derecho a la libre disponibilidad del saldo acumulado en
su cuenta individual del Fondo de Reserva el afiliado que acreditare derecho
para las prestaciones de invalidez o vejez."

Art. 280: "El afiliado que acredite treinta y seis o más aportaciones
acumuladas mensuales, voluntariamente podrá solicitar que le sean entregados
la totalidad o parte de esos fondos." Y "A la persona que demostrare
encontrarse cesante por dos meses o más, se devolverá inmediatamente la
totalidad de su Fondo de Reserva acumulado."

Art. 281: "Prohíbese la devolución, utilización o retiro, parcial o total, del
Fondo de Reserva, fuera de los casos previstos en esta Ley." -/
def retiroPermitido : CausaDeRetiroDelFondo → Bool
  | .invalidezOVejez => true
  | .treintaYSeisAportaciones n => 36 ≤ n
  | .cesantia meses => 2 ≤ meses
  | .fallecimiento => true
  | .edadMinimaDeJubilacion => true
  | .construccion => true
  | .otra => false

/-- Lo que el IESS entrega del fondo acumulado. Art. 280: con treinta y seis
aportaciones el afiliado elige el porcentaje: "devolverá el ciento por ciento (100%), o el
porcentaje solicitado, del valor acumulado por aportaciones e intereses". En
los demás casos permitidos se entrega todo; fuera de ellos, nada. -/
def montoDevueltoDelFondo (causa : CausaDeRetiroDelFondo) (acumulado : Centavos)
    (porcentajeSolicitado : Nat) : Centavos :=
  if retiroPermitido causa then
    match causa with
    | .treintaYSeisAportaciones _ => porcentaje (min porcentajeSolicitado 100) acumulado
    | _ => acumulado
  else 0

/-- Nunca se devuelve más que lo acumulado. -/
theorem devuelto_le_acumulado (c : CausaDeRetiroDelFondo) (a : Centavos) (p : Nat) :
    montoDevueltoDelFondo c a p ≤ a := by
  unfold montoDevueltoDelFondo
  split
  · split
    · simp only [porcentaje, Centavos]
      have : min p 100 ≤ 100 := Nat.min_le_right p 100
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 100]; exact Nat.mul_le_mul_left a this)
    · exact Nat.le_refl a
  · exact Nat.zero_le a

/-- Fuera de los casos de la ley no se devuelve nada (Art. 281). -/
theorem otra_causa_nada (a : Centavos) (p : Nat) : montoDevueltoDelFondo .otra a p = 0 := rfl

/-- Con treinta y cinco aportaciones no se puede pedir el fondo; con treinta y
seis, sí. -/
example : montoDevueltoDelFondo (.treintaYSeisAportaciones 35) (usd 1000) 100 = 0 := by decide
example : montoDevueltoDelFondo (.treintaYSeisAportaciones 36) (usd 1000) 40 = usd 400 := by
  decide
example : montoDevueltoDelFondo (.cesantia 2) (usd 1000) 0 = usd 1000 := by decide

/-! ## Arts. 274 e innumerados tras el Art. 283: cesantía -/

/-- Art. 274: cesantía es la falta de ingresos del trabajo "siempre que" el
afiliado no haya abandonado voluntariamente su trabajo, "La terminación de la
relación laboral haya sido resuelta unilateralmente por el empleador", "La
permanencia en el trabajo supere los doce (12) meses" y "El afiliado cesante no
tenga acceso a recibir otras prestaciones del IESS". -/
def esCesantia (abandonoVoluntario terminacionUnilateralDelEmpleador : Bool)
    (mesesDePermanencia : Nat) (accesoAOtrasPrestaciones : Bool) : Bool :=
  !abandonoVoluntario && terminacionUnilateralDelEmpleador && 12 < mesesDePermanencia &&
    !accesoAOtrasPrestaciones

/-- Doce meses exactos no bastan: la permanencia tiene que superarlos. -/
example : esCesantia false true 12 false = false := by decide
example : esCesantia false true 13 false = true := by decide

/-- `innumerado-tras-283-1`: "Para solicitar el pago del Fondo de Cesantía, el
afiliado/a deberá acreditar veinticuatro (24) aportaciones mensuales no
simultáneas al Instituto Ecuatoriano de Seguridad Social y encontrarse cesante
por un período de al menos sesenta días."

`innumerado-tras-283-4`: tiene derecho al retiro total "el afiliado que se
encuentre cesante para acceder a las prestaciones de jubilación o mejora por
vejez, pensiones de invalidez o rentas permanentes totales o absolutas de
riesgos del trabajo; igual beneficio tendrán los derechohabientes del afiliado
fallecido. En estos casos no se requiere cumplir los requisitos de aportaciones
o tiempo de espera." -/
def puedeRetirarFondoDeCesantia (aportacionesNoSimultaneas diasCesante : Nat)
    (pensionamientoOFallecimiento : Bool) : Bool :=
  pensionamientoOFallecimiento || (24 ≤ aportacionesNoSimultaneas && 60 ≤ diasCesante)

/-- Quien se jubila retira la cesantía sin aportaciones ni espera. -/
theorem pensionamiento_sin_requisitos (a d : Nat) : puedeRetirarFondoDeCesantia a d true = true := by
  simp [puedeRetirarFondoDeCesantia]

example : puedeRetirarFondoDeCesantia 24 59 false = false := by decide
example : puedeRetirarFondoDeCesantia 24 60 false = true := by decide

/-! ## Innumerados tras el Art. 275.1: seguro de desempleo -/

/-- `innumerado-tras-275.1-2`: "a) Acreditar 24 aportaciones acumuladas y no
simultáneas en relación de dependencia, de las cuales al menos 6 deberán ser
continuas e inmediatamente anteriores a la contingencia"; "b) Encontrarse en
situación de desempleo por un período no menor a 60 días"; "c) Realizar la
solicitud para el pago de la prestación a partir del día 61 de encontrarse
desempleado, y hasta en un plazo máximo de 45 días posteriores al plazo
establecido en este literal"; "d) No ser jubilado". El plazo para solicitar va
del día 61 al 105 de desempleo (I-810). -/
def solicitudDeDesempleoEnPlazo (diaDeDesempleo : Nat) : Bool :=
  61 ≤ diaDeDesempleo && diaDeDesempleo ≤ 105

def derechoAlSeguroDeDesempleo (aportaciones aportacionesContinuasPrevias : Nat)
    (diaDeLaSolicitud : Nat) (esJubilado : Bool) : Bool :=
  24 ≤ aportaciones && 6 ≤ aportacionesContinuasPrevias &&
    solicitudDeDesempleoEnPlazo diaDeLaSolicitud && !esJubilado

/-- Quien pide a tiempo cumplió también los sesenta días de desempleo del
literal b. -/
theorem plazo_implica_sesenta_dias {d : Nat} (h : solicitudDeDesempleoEnPlazo d = true) :
    60 ≤ d := by
  simp only [solicitudDeDesempleoEnPlazo, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- La ventana para pedir el seguro dura cuarenta y cinco días. -/
theorem ventana_de_45_dias :
    ((List.range 200).filter (fun d => solicitudDeDesempleoEnPlazo d)).length = 45 := by
  decide

/-- Un jubilado no accede al seguro de desempleo. -/
theorem jubilado_sin_desempleo (a c d : Nat) : derechoAlSeguroDeDesempleo a c d true = false := by
  simp [derechoAlSeguroDeDesempleo]

/-- La cesantía (`innumerado-tras-283-1`) y el desempleo piden las mismas
veinticuatro aportaciones y los mismos sesenta días: quien puede pedir el
seguro de desempleo también podría retirar su fondo de cesantía. Por eso el
`innumerado-tras-275.1-3` obliga a elegir una de las dos. -/
theorem desempleo_implica_cesantia {a c d : Nat} {j : Bool}
    (h : derechoAlSeguroDeDesempleo a c d j = true) : puedeRetirarFondoDeCesantia a d false = true := by
  simp only [derechoAlSeguroDeDesempleo, solicitudDeDesempleoEnPlazo, puedeRetirarFondoDeCesantia,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.false_or] at *
  omega

/-- `innumerado-tras-275.1-4`: "El Fondo del Seguro de Desempleo será
financiado por las tasas de aportación correspondientes al 2% del aporte
personal de la remuneración del trabajador, obrero o servidor y con el aporte
del empleador del 1% de la remuneración". Aporte mensual al fondo. -/
def aporteAlSeguroDeDesempleo (remuneracion : Centavos) : Centavos :=
  porcentaje 2 remuneracion + porcentaje 1 remuneracion

example : aporteAlSeguroDeDesempleo (usd 482) = 1446 := by decide

/-- `innumerado-tras-275.1-6`: la parte fija "cubrirá el 70% del salario
básico unificado vigente a la fecha del evento". "Para los casos de las
personas que aportan un valor menor al salario básico unificado se calculará
sobre dicho valor." La tabla de porcentajes del artículo no está en el texto
consolidado (Lexis remite al Registro Oficial), así que solo se calcula la
parte fija (I-811). -/
def parteFijaDelDesempleo (salarioBasico promedioDeLaMateriaGravada : Centavos) : Centavos :=
  porcentaje 70 (min promedioDeLaMateriaGravada salarioBasico)

/-- La parte fija nunca pasa del 70 % del salario básico, también con varios
empleadores (`innumerado-tras-275.1-6`): "el pago mensual de la prestación no superará el 70% del salario
básico unificado vigente a la fecha del evento". -/
theorem parte_fija_le (s p : Centavos) : parteFijaDelDesempleo s p ≤ porcentaje 70 s := by
  simp only [parteFijaDelDesempleo, porcentaje]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right 70 (Nat.min_le_right p s))

/-- Con el salario básico de 2026 (US$ 482), la parte fija es US$ 337,40. -/
example : parteFijaDelDesempleo (usd 482) (usd 900) = 33740 := by decide
example : parteFijaDelDesempleo (usd 482) (usd 400) = usd 280 := by decide

/-- `innumerado-tras-275.1-7`: "La prestación por Seguro de Desempleo tendrá
una duración máxima de cinco (5) meses por cada evento."

`innumerado-tras-275.1-8`: "los pagos correspondientes al seguro de desempleo
se efectuarán de forma mensual a partir del día 91 de suscitado el evento."
Día del pago `k` (desde cero), uno cada treinta días (I-812). -/
def diaDelPagoDeDesempleo (k : Nat) : Option Nat :=
  if k < 5 then some (91 + 30 * k) else none

/-- Hay a lo sumo cinco pagos por evento. -/
theorem a_lo_sumo_cinco_pagos :
    ((List.range 100).filter (fun k => (diaDelPagoDeDesempleo k).isSome)).length = 5 := by
  decide

/-- La parte fija total de un evento no pasa de cinco veces el 70 % del
salario básico, es decir, tres salarios básicos y medio. -/
theorem parte_fija_total_le (s p : Centavos) :
    5 * parteFijaDelDesempleo s p ≤ 5 * porcentaje 70 s :=
  Nat.mul_le_mul_left 5 (parte_fija_le s p)

/-- `innumerado-tras-275.1-9`: "En caso de determinarse hechos fraudulentos,
los responsables devolverán el triple de lo percibido". -/
def devolucionPorFraude (percibido : Centavos) : Centavos := 3 * percibido

/-- `innumerado-tras-275.1-9`: el pago termina "Cuando el afiliado ejerza
nuevamente una actividad productiva que genere ingresos económicos", "Cuando
se cumpla el período máximo de duración de la prestación", "Cuando se
determinen hechos fraudulentos conforme a la ley" o "Cuando se produjera la
muerte de su titular". -/
def pagoDeDesempleoTermina (nuevaActividad fraude muerte : Bool) (pagosRecibidos : Nat) : Bool :=
  nuevaActividad || 5 ≤ pagosRecibidos || fraude || muerte

/-- `innumerado-tras-275.1-10`: el afiliado retira su fondo de cesantía "Una
vez recibidos los cinco pagos correspondientes al Seguro de Desempleo" o
"Retirarlos cuando se acoja a la jubilación". -/
def retiraCesantiaTrasElDesempleo (pagosRecibidos : Nat) (seJubila : Bool) : Bool :=
  5 ≤ pagosRecibidos || seJubila

/-- Cuando el pago termina por cumplir la duración máxima, el afiliado puede
retirar su cesantía. -/
theorem fin_del_pago_libera_la_cesantia {n : Nat} (h : 5 ≤ n) (j : Bool) :
    pagoDeDesempleoTermina false false false n = true ∧
      retiraCesantiaTrasElDesempleo n j = true := by
  simp [pagoDeDesempleoTermina, retiraCesantiaTrasElDesempleo, h]

/-- Art. 275.1: "Durante el período de goce de la prestación por desempleo, no
se cubrirá otro tipo de contingencias del seguro universal obligatorio, salvo
que coticen de manera voluntaria". -/
def otrasContingenciasCubiertasEnDesempleo (cotizaVoluntariamente : Bool) : Bool :=
  cotizaVoluntariamente

/-! ## Art. 285: derechohabientes de la cesantía -/

/-- Los grupos del Art. 285, en su orden. -/
inductive GrupoDeDerechohabientes where
  /-- Literal a: hijos menores de dieciocho años o con discapacidad, y el
  cónyuge o conviviente. -/
  | hijosMenoresYConyuge
  /-- Literal b: los demás hijos. -/
  | otrosHijos
  /-- Literal c: los padres. -/
  | padres
  deriving Repr, DecidableEq

/-- Art. 285: la devolución del capital acumulado va "en el siguiente orden
excluyente". Dados cuántos derechohabientes hay en cada grupo, el grupo que
recibe: el primero que no está vacío. -/
def grupoQueRecibe (literalA literalB literalC : Nat) : Option GrupoDeDerechohabientes :=
  if 0 < literalA then some .hijosMenoresYConyuge
  else if 0 < literalB then some .otrosHijos
  else if 0 < literalC then some .padres
  else none

/-- Art. 285: "En caso de que concurran dos o más derechohabientes y
observando el orden de exclusión, aquellos tendrán derecho a una distribución
equitativa e igualitaria de dicho capital acumulado." Partes iguales,
redondeadas hacia abajo (I-01). Con cónyuge e hijos rigen las normas
sucesorias del Código Civil, que quedan fuera del modelo (I-813). -/
def reparteCesantia (capital : Centavos) (derechohabientes : Nat) : List Centavos :=
  repartir capital (List.replicate derechohabientes 1)

/-- El reparto nunca entrega más que el capital. -/
theorem reparto_cesantia_le (c : Centavos) (n : Nat) : (reparteCesantia c n).sum ≤ c :=
  repartir_sum_le c _

/-- Si hay alguien en el literal a, los padres no reciben. -/
theorem literal_a_excluye_padres {a : Nat} (h : 0 < a) (b c : Nat) :
    grupoQueRecibe a b c = some .hijosMenoresYConyuge := by
  simp [grupoQueRecibe, h]

/-- US$ 900 entre tres hijos: US$ 300 a cada uno. -/
example : reparteCesantia (usd 900) 3 = [usd 300, usd 300, usd 300] := by decide

end LeyesEcuador.LeySeguridadSocial
