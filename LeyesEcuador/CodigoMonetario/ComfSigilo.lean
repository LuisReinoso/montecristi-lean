import LeyesEcuador.CodigoMonetario.ComfSeguroDepositos

/-!
# Seguros privados, sigilo y datos crediticios (Código Orgánico Monetario y Financiero, Arts. 345 a 347, 349, 353, 354, 358, 360 e `innumerado-tras-360-1`)

Autor: Daniel Sánchez

Qué cubre el Fondo de Seguros Privados y cuánto aportan las aseguradoras, quién
puede conocer los depósitos y créditos de una persona, y cuántos años hacia atrás
muestra un reporte de crédito.

Las tasas van en puntos básicos (1 % = 100) y los montos en centavos.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Arts. 345 a 347: cobertura del Fondo de Seguros Privados -/

/-- Art. 345: "No estarán protegidos por la cobertura de la garantía de seguro privado" las
personas "sentenciadas por delitos de narcotráfico o lavado de activos" ni las que tengan
pólizas con compañías "que no estén legamente constituidas en el Ecuador". -/
def aseguradoProtegido (sentenciado aseguradoraConstituidaEnEcuador : Bool) : Bool :=
  !sentenciado && aseguradoraConstituidaEnEcuador

/-- Art. 346: "se computará la totalidad de las pólizas que registre cada persona natural o
jurídica, pública o privada, en la empresa del sistema de seguro privado". Se suman los
derechos de todas las pólizas y se aplica un solo tope, que fija la Junta (Art. 344). -/
def montoProtegidoDePersona (tope : Nat) (sentenciado aseguradoraConstituida : Bool)
    (polizas : List Nat) : Nat :=
  if aseguradoProtegido sentenciado aseguradoraConstituida then min tope polizas.sum else 0

/-- Dividir un seguro en varias pólizas no sube la cobertura. -/
theorem varias_polizas_un_tope (t : Nat) (s a : Bool) (ps : List Nat) :
    montoProtegidoDePersona t s a ps ≤ t := by
  unfold montoProtegidoDePersona
  split
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _

example : montoProtegidoDePersona 1000 false true [700, 600] = 1000 := by decide
example : montoProtegidoDePersona 1000 true true [700, 600] = 0 := by decide

/-- Art. 347: el Fondo "se activará a partir de la notificación que haga el órgano de control a
la Corporación, con la declaratoria de liquidación forzosa". Es la misma regla que la del
seguro de depósitos (Art. 329). -/
def fondoDeSegurosActivo : Option CodigoCivil.Fecha → CodigoCivil.Fecha → Bool := seguroExigible

/-- Art. 347: el pago al asegurado "producirá la subrogación de pleno derecho a favor de la
misma, de los derechos de acreedor frente a la compañía de seguros". Lo que la aseguradora
sigue debiendo al asegurado y lo que debe a la Corporación, como en el Art. 331. -/
def trasElPagoDelFondoDeSeguros : Nat → Nat → Nat × Nat := trasElPagoDelSeguro

/-- La deuda de la aseguradora no cambia con el pago del Fondo. -/
theorem fondo_no_cambia_la_deuda (d p : Nat) :
    (trasElPagoDelFondoDeSeguros d p).1 + (trasElPagoDelFondoDeSeguros d p).2 = d :=
  subrogacion_no_cambia_la_deuda d p

/-! ## Art. 349: contribuciones de las aseguradoras -/

/-- Art. 349, literal a: "Una contribución básica de hasta el 0,7% sobre el valor de las primas
netas de seguros directos" y "una contribución variable de hasta el 0,8% del mismo valor en
función de las calificaciones de riesgo", "cuyo máximo porcentaje no podrá sobrepasar, en
ningún caso, el 120% de la contribución básica". Las dos tasas, en puntos básicos, son
válidas. El 120 % se toma de la básica que fijó la Junta. -/
def contribucionesValidas (basicaPb variablePb : Nat) : Bool :=
  decide (basicaPb ≤ 70) && decide (variablePb ≤ 80) && decide (variablePb * 100 ≤ basicaPb * 120)

/-- Las dos juntas nunca pasan del 1,5 % de las primas. -/
theorem contribucion_maxima {b v : Nat} (h : contribucionesValidas b v = true) : b + v ≤ 150 := by
  simp only [contribucionesValidas, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Con la básica en 0,5 %, la variable llega a 0,6 %; con la básica en 0,7 %, manda el tope de
0,8 % y no el 120 %. -/
example : contribucionesValidas 50 60 = true ∧ contribucionesValidas 50 61 = false ∧
    contribucionesValidas 70 80 = true ∧ contribucionesValidas 70 81 = false := by decide

/-- Contribución anual de una aseguradora sobre sus primas netas (Art. 349). -/
def contribucionAlFondo (primasNetas basicaPb variablePb : Nat) : Nat :=
  primasNetas * (basicaPb + variablePb) / 10000

example : contribucionAlFondo (usd 1000000) 70 80 = usd 15000 := by decide

/-! ## Arts. 353 y 354: sigilo y reserva -/

/-- Información que guarda una entidad financiera. -/
inductive InformacionFinanciera where
  /-- Art. 353: "Los depósitos y demás captaciones de cualquier naturaleza", sujetos a
  sigilo. -/
  | captacion
  /-- Art. 353: "Las demás operaciones quedan sujetas a reserva". -/
  | otraOperacion
  /-- Art. 353: "No habrá reserva respecto de la extinción total o parcial de las operaciones
  activas". -/
  | extincionDeOperacionActiva
  /-- Art. 353: "No se aplicará el sigilo ni reserva a los recursos de las entidades del sector
  público." -/
  | recursosPublicos
  deriving Repr, DecidableEq

/-- Quién pide la información. -/
inductive SolicitanteDeDatos where
  /-- Art. 353: "su titular o a quien haya sido expresamente autorizado por él o a quien lo
  represente legalmente". -/
  | titularOAutorizado
  /-- Art. 353: "la firma de auditoría externa contratada por la entidad". -/
  | auditoriaExterna
  /-- Art. 353: "quien demuestre un interés legítimo y siempre que no sea previsible que el
  conocimiento de esta información pueda ocasionar perjuicio al cliente". -/
  | conInteresLegitimo (perjuicioPrevisible : Bool)
  /-- Art. 354: pedido que cabe en uno de los ocho numerales de excepciones. -/
  | porExcepcion354 (numeral : Nat)
  | cualquiera
  deriving Repr, DecidableEq

/-- Arts. 353 y 354: la entidad puede entregar la información. El interés legítimo sirve para la
reserva y no para el sigilo de los depósitos. Art. 354: "No se aplican las disposiciones del
artículo precedente" para los pedidos de sus ocho numerales. -/
def puedeEntregarInformacion (i : InformacionFinanciera) (s : SolicitanteDeDatos) : Bool :=
  match i, s with
  | .extincionDeOperacionActiva, _ | .recursosPublicos, _ => true
  | _, .titularOAutorizado | _, .auditoriaExterna => true
  | _, .porExcepcion354 n => decide (1 ≤ n) && decide (n ≤ 8)
  | .otraOperacion, .conInteresLegitimo perjuicio => !perjuicio
  | .captacion, .conInteresLegitimo _ => false
  | _, .cualquiera => false

/-- Quien demuestra interés legítimo puede conocer un crédito, no un depósito. -/
example : puedeEntregarInformacion .otraOperacion (.conInteresLegitimo false) = true ∧
    puedeEntregarInformacion .captacion (.conInteresLegitimo false) = false := by decide

/-- El sigilo protege al menos tanto como la reserva. -/
theorem sigilo_mas_fuerte_que_reserva (s : SolicitanteDeDatos)
    (h : puedeEntregarInformacion .captacion s = true) :
    puedeEntregarInformacion .otraOperacion s = true := by
  cases s <;> simp_all [puedeEntregarInformacion]

/-- Art. 354: quien recibe la información asume "la responsabilidad inherente al sigilo y la
reserva. El traslado de esta responsabilidad no aplica en el caso de los numerales 6 y 7", los
pedidos de autoridades de otros países. -/
def trasladaResponsabilidad (numeral : Nat) : Bool :=
  decide (1 ≤ numeral) && decide (numeral ≤ 8) && numeral != 6 && numeral != 7

example : (List.range 10).filter trasladaResponsabilidad = [1, 2, 3, 4, 5, 8] := by decide

/-! ## Arts. 358 y 360: información crediticia -/

/-- Quién mira el historial de crédito y cómo. -/
inductive ConsultaCrediticia where
  /-- Art. 360: el acceso al Registro "no tendrá restricciones para el titular". -/
  | titular
  /-- Art. 360: en el caso de "terceros debidamente autorizados". -/
  | terceroAutorizado
  /-- Art. 358: "Los reportes de información crediticia". -/
  | reporte
  deriving Repr, DecidableEq

/-- Antigüedad máxima, en meses, de una operación visible. Art. 358: "La información de riesgo
crediticio no tendrá una antigüedad mayor a 4 años"; los reportes "harán referencia únicamente a
las operaciones vigentes, vencidas o canceladas de los dos (2) últimos años anteriores a la fecha
de su expedición". Art. 360: los terceros consultan "la información de las operaciones de los
tres (3) últimos años" (I-1451). -/
def mesesVisibles : ConsultaCrediticia → Nat
  | .titular => 48
  | .terceroAutorizado => 36
  | .reporte => 24

/-- Una operación se puede mostrar según los meses desde "la última fecha de vigencia de la
operación de crédito" (Art. 358); cero si sigue vigente. -/
def operacionVisible (c : ConsultaCrediticia) (mesesDesdeSuVigencia : Nat) : Bool :=
  decide (mesesDesdeSuVigencia ≤ mesesVisibles c)

/-- Nadie ve más que el titular. -/
theorem titular_ve_todo (c : ConsultaCrediticia) {m : Nat} (h : operacionVisible c m = true) :
    operacionVisible .titular m = true := by
  have hc : mesesVisibles c ≤ mesesVisibles .titular := by cases c <;> decide
  exact decide_eq_true (Nat.le_trans (of_decide_eq_true h) hc)

/-- Un crédito cancelado hace treinta meses no sale en el reporte, aunque un tercero autorizado
lo pueda consultar en el Registro. -/
example : operacionVisible .reporte 30 = false ∧ operacionVisible .terceroAutorizado 30 = true := by
  decide

/-! ## Art. `innumerado-tras-360-1`: gestión de recaudación -/

/-- Art. `innumerado-tras-360-1`: la gestión de cobro "deberá iniciar en un máximo de sesenta (60)
días transcurridos desde la autorización correspondiente, caso contrario la entidad cobradora
quedará inhabilitada para gestionar sus recursos a través del Banco Central del Ecuador y del
sistema financiero nacional". Días desde la autorización y si ya inició. -/
def cobradoraInhabilitada (iniciada : Bool) (diasDesdeLaAutorizacion : Nat) : Bool :=
  !iniciada && decide (60 < diasDesdeLaAutorizacion)

example : cobradoraInhabilitada false 60 = false ∧ cobradoraInhabilitada false 61 = true := by decide

end LeyesEcuador.CodigoMonetario
