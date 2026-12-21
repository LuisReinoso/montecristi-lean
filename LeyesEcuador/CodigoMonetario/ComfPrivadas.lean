import LeyesEcuador.CodigoMonetario.ComfProhibiciones
import LeyesEcuador.CodigoMonetario.ComfLiquidacion

/-!
# Entidades financieras privadas y sus grupos (Código Orgánico Monetario y Financiero, Arts. 389, 391, 393 a 397, 401, 403, 406, 408, 411, 412, 414, 417 a 421 y 439.3, con el Art. 441)

Autor: Daniel Sánchez

Cómo se constituye un banco y en qué plazos, de dónde puede salir su capital, cuánto
puede repartir por adelantado, cuándo se reúne la junta y qué pasa si el directorio
no funciona o es removido. También qué hace a un grupo financiero y con cuánto responde
la entidad que lo encabeza.

El Art. 441 repite para las cooperativas la remoción del Art. 412 con otro plazo. Los
montos van en centavos y las participaciones en puntos básicos.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Arts. 389 y 391: promotores y capital inicial -/

/-- Art. 389: las privadas se constituyen "con un mínimo de dos promotores". -/
def promotoresSuficientes (n : Nat) : Bool := decide (2 ≤ n)

/-- Es el mismo mínimo de accionistas que el Art. 399 pide en todo tiempo. -/
theorem promotores_como_accionistas (n : Nat) :
    promotoresSuficientes n = accionistasSuficientes n := rfl

/-- Art. 391, numeral 6: hay que acreditar un depósito "de por lo menos el 50% del capital
mínimo requerido para la constitución". -/
def depositoDeIntegracionSuficiente (capitalMinimo deposito : Nat) : Bool :=
  decide (capitalMinimo ≤ 2 * deposito)

/-- Con el capital mínimo del Art. 392, US$ 5,5 millones. -/
example : depositoDeIntegracionSuficiente capitalMinimoBanco (usd 5500000) = true ∧
    depositoDeIntegracionSuficiente capitalMinimoBanco (usd 5499999) = false := by decide

/-- Art. 391: las personas jurídicas promotoras y sus socios personas naturales "serán
calificados cuando su aporte a la entidad financiera por constituirse sea del 6% o más del
capital", el mismo umbral del Art. 399. -/
def promotorRequiereCalificacion : Nat → Bool := requiereCalificacion

/-! ## Arts. 393 a 397: trámite -/

/-- Art. 393: la Superintendencia verifica los requisitos y tramita las oposiciones "dentro del
plazo de ciento ochenta días". -/
def tramiteDeConstitucionATiempo (dias : Nat) : Bool := decide (dias ≤ 180)

/-- Causas del Art. 394. -/
inductive CausaDeNegativa where
  | requisitosIncumplidos
  | moratoria
  | objecionDeLaJunta
  | oposicionAceptada
  deriving Repr, DecidableEq

/-- Art. 394: se "podrá negar la constitución de una entidad financiera privada por las
siguientes causas, si no hubieran sido subsanadas". Cada causa va con su estado: `true` si se
subsanó. -/
def constitucionPuedeNegarse (causas : List (CausaDeNegativa × Bool)) : Bool :=
  causas.any (fun c => !c.2)

example : constitucionPuedeNegarse [(.requisitosIncumplidos, true)] = false := by decide
example : constitucionPuedeNegarse [(.requisitosIncumplidos, true), (.oposicionAceptada, false)] =
    true := by decide

/-- Una ampliación del plazo del Art. 395: el día en que se dio y sus meses. -/
structure Ampliacion where
  otorgada : CodigoCivil.Fecha
  meses : Nat
  deriving Repr, DecidableEq

/-- Art. 395: la entidad "dispondrá del plazo de seis meses, contados desde la fecha de
aprobación de la constitución" para iniciar actividades. La Superintendencia puede ampliarlo
"antes del vencimiento del plazo señalado", "por una sola vez hasta por seis meses". Último
día para cumplir; una ampliación tardía o de más de seis meses no cuenta. -/
def ultimoDiaParaIniciar (aprobacion : CodigoCivil.Fecha) (ampliacion : Option Ampliacion) :
    CodigoCivil.Fecha :=
  let base := CodigoCivil.finPlazoMeses aprobacion 6
  match ampliacion with
  | none => base
  | some a =>
    if CodigoCivil.actoEnPlazo base a.otorgada && decide (a.meses ≤ 6) then
      CodigoCivil.finPlazoMeses base a.meses
    else base

/-- Art. 395: si no se cumplen las acciones en el plazo, "la aprobación de constitución quedará
sin valor de pleno derecho". -/
def aprobacionVigente (aprobacion : CodigoCivil.Fecha) (ampliacion : Option Ampliacion)
    (inicioCumplido : Bool) (hoy : CodigoCivil.Fecha) : Bool :=
  inicioCumplido || CodigoCivil.actoEnPlazo (ultimoDiaParaIniciar aprobacion ampliacion) hoy

example : aprobacionVigente ⟨2026, 1, 20⟩ none false ⟨2026, 7, 21⟩ = false := by decide
example : aprobacionVigente ⟨2026, 1, 20⟩ (some ⟨⟨2026, 7, 1⟩, 6⟩) false ⟨2027, 1, 20⟩ = true := by
  decide

/-- Una ampliación pedida tarde no revive la aprobación. -/
example : aprobacionVigente ⟨2026, 1, 20⟩ (some ⟨⟨2026, 8, 1⟩, 6⟩) false ⟨2026, 8, 2⟩ = false := by
  decide

/-- Art. 396: para autorizar las actividades se verifica "el pago del 100% del capital suscrito y
pagado". La autorización rige "desde la fecha de su notificación a la entidad financiera
privada" y debe "estar inscrita en el Catastro Público". -/
def autorizacionDeActividadesVigente (suscrito pagado : Nat) (notificada inscritaEnCatastro : Bool) :
    Bool :=
  decide (suscrito ≤ pagado) && notificada && inscritaEnCatastro

/-- El 50 % que bastaba para pedir la constitución (Art. 391) no basta para operar. -/
example : depositoDeIntegracionSuficiente (usd 11000000) (usd 5500000) = true ∧
    autorizacionDeActividadesVigente (usd 11000000) (usd 5500000) true true = false := by decide

/-- Art. 397: el permiso "será expedido para cada una de las oficinas operativas que mantenga la
entidad". Oficinas que pueden operar, con la regla de los Arts. 144 y 200. -/
def oficinasQuePuedenOperar (autorizada permisoGeneral : Bool) (permisos : List Bool) : Nat :=
  (permisos.filter (fun p => puedeOperar autorizada permisoGeneral (some p))).length

example : oficinasQuePuedenOperar true true [true, false, true] = 2 := by decide
example : oficinasQuePuedenOperar false true [true, false, true] = 0 := by decide

/-! ## Arts. 401 y 403: acciones y capital -/

/-- Art. 401: "se determinará el valor nominal de las acciones que podrá ser de cien o múltiplo de
cien". En dólares (I-1454). -/
def valorNominalValido (dolares : Nat) : Bool := decide (0 < dolares) && dolares % 100 == 0

example : valorNominalValido 300 = true ∧ valorNominalValido 150 = false := by decide

/-- Origen del dinero con que se paga el capital. -/
inductive OrigenDelCapital where
  | dinero
  | compensacionDeCreditos
  /-- Art. 403, numeral 2: "Por capitalización de acreencias por vencer, previa valoración hecha
  por al menos dos compañías calificadoras de riesgo". -/
  | acreenciasPorVencer (calificadoras : Nat)
  | excedenteDeReservaLegal
  | utilidadesNoDistribuidas
  /-- Art. 403, numeral 5: "De reservas especiales, siempre que estuvieran destinadas para este
  fin". -/
  | reservasEspeciales (destinadas : Bool)
  | otro
  deriving Repr, DecidableEq

/-- Art. 403: "Los recursos para el pago del capital suscrito y pagado solamente podrán provenir" de
los cinco numerales. "La capitalización hecha por compensación de créditos y las acreencias por
vencer" necesita además a la junta general y "la autorización de la Superintendencia de
Bancos". -/
def origenDeCapitalValido (o : OrigenDelCapital) (apruebaLaJunta autorizaLaSuperintendencia : Bool) :
    Bool :=
  match o with
  | .dinero | .excedenteDeReservaLegal | .utilidadesNoDistribuidas => true
  | .compensacionDeCreditos => apruebaLaJunta && autorizaLaSuperintendencia
  | .acreenciasPorVencer n => decide (2 ≤ n) && apruebaLaJunta && autorizaLaSuperintendencia
  | .reservasEspeciales d => d
  | .otro => false

example : origenDeCapitalValido (.acreenciasPorVencer 1) true true = false := by decide
example : origenDeCapitalValido (.acreenciasPorVencer 2) true true = true := by decide

/-- Excedente de la reserva legal que se puede capitalizar (Art. 403, numeral 3): lo que pasa del 50 %
del capital que exige el Art. 168. -/
def excedenteDeReserva (reserva capitalPagado : Nat) : Nat := reserva - (capitalPagado + 1) / 2

/-- Capitalizar todo el excedente deja completa la reserva mínima calculada con el capital
anterior. -/
theorem reserva_completa_tras_usar_excedente {r c : Nat} (h : reservaLegalCompleta r c = true) :
    reservaLegalCompleta (r - excedenteDeReserva r c) c = true := by
  have h' : c ≤ 2 * r := of_decide_eq_true h
  apply decide_eq_true
  unfold excedenteDeReserva
  omega

/-! ## Art. 406: dividendos anticipados -/

/-- Art. 406: los dividendos anticipados no pueden "exceder del 40% de las utilidades acumuladas del
ejercicio en curso, ni ser superior al 80% del monto de la utilidad neta del ejercicio anterior. El
máximo valor para el reparto será el menor valor de las dos opciones." -/
def maximoDividendoAnticipado (utilidadEnCurso utilidadAnterior : Nat) : Nat :=
  min (porcentaje 40 utilidadEnCurso) (porcentaje 80 utilidadAnterior)

/-- Art. 406: "la entidad deberá cumplir previamente con las condiciones exigidas para el reparto de
utilidades y contar con la autorización de la Superintendencia de Bancos". -/
def dividendoAnticipadoValido (cumpleCondiciones405 autorizado : Bool)
    (utilidadEnCurso utilidadAnterior monto : Nat) : Bool :=
  cumpleCondiciones405 && autorizado &&
    decide (monto ≤ maximoDividendoAnticipado utilidadEnCurso utilidadAnterior)

/-- Art. 406: si se paga en contravención, los administradores responden y reembolsan "el monto de los
dividendos repartidos": todo, no solo el exceso. -/
def reembolsoDeAdministradores (valido : Bool) (repartido : Nat) : Nat := if valido then 0 else repartido

/-- US$ 10 millones este año y US$ 4 millones el anterior: hasta US$ 3,2 millones. -/
example : maximoDividendoAnticipado (usd 10000000) (usd 4000000) = usd 3200000 := by decide

/-- Sin utilidad el año anterior no hay anticipo. -/
theorem sin_utilidad_anterior_sin_anticipo (u : Nat) : maximoDividendoAnticipado u 0 = 0 := by
  simp [maximoDividendoAnticipado, porcentaje]

/-! ## Art. 408: junta general -/

/-- Art. 408: la junta se reúne "dentro de los noventa días siguientes al cierre de cada ejercicio
anual". Con cierre el 31 de diciembre del año anterior. -/
def juntaAnualATiempo (anio : Nat) (reunion : CodigoCivil.Fecha) : Bool :=
  decide (reunion.ordinal ≤ (CodigoCivil.Fecha.mk (anio - 1) 12 31).ordinal + 90)

/-- La junta aprueba los estados financieros en los dos plazos: noventa días (Art. 408) y el 31 de
marzo (Art. 219). -/
def juntaApruebaEstadosATiempo (anio : Nat) (reunion : CodigoCivil.Fecha) : Bool :=
  juntaAnualATiempo anio reunion && estadosAprobadosATiempo anio reunion

/-- En un año común los dos plazos terminan el mismo día. En uno bisiesto, los noventa días terminan el
30 de marzo (I-1455). -/
example : juntaApruebaEstadosATiempo 2027 ⟨2027, 3, 31⟩ = true ∧
    juntaApruebaEstadosATiempo 2028 ⟨2028, 3, 31⟩ = false ∧
    juntaApruebaEstadosATiempo 2028 ⟨2028, 3, 30⟩ = true := by decide

/-! ## Arts. 411, 412 y 441: directorio inoperante y remoción -/

/-- Una convocatoria al directorio. -/
structure Convocatoria where
  completoElQuorum : Bool
  notificadaATodos : Bool
  deriving Repr, DecidableEq

/-- Art. 411: se presume la inoperancia "cuando no se hubiese completado el quórum requerido en dos
convocatorias sucesivas a reuniones de directorio y siempre que se hubiese notificado en la forma
estatutaria a todos los miembros". Convocatorias en orden. -/
def directorioInoperante : List Convocatoria → Bool
  | a :: b :: resto =>
    (!a.completoElQuorum && a.notificadaATodos && !b.completoElQuorum && b.notificadaATodos) ||
      directorioInoperante (b :: resto)
  | _ => false

/-- Dos fracasos separados por una sesión con quórum no cuentan. -/
example : directorioInoperante [⟨false, true⟩, ⟨true, true⟩, ⟨false, true⟩] = false := by decide
example : directorioInoperante [⟨true, true⟩, ⟨false, true⟩, ⟨false, true⟩] = true := by decide

/-- Causas de remoción que repiten el Art. 412 y el Art. 441, numerales 1 a 7. -/
inductive CausaDeRemocion where
  /-- Art. 412, numeral 1: "Estar incurso en los impedimentos determinados en el artículo 258". -/
  | impedimento258
  | reticencia
  | adulteracionDeEstados
  | obstaculizacion
  | actosIlicitos
  | actosGravesContraLaEstabilidad
  | otraDelCodigo
  deriving Repr, DecidableEq

/-- Art. 412: los directores "podrán ser removidos, en cualquier tiempo, por el organismo de control
por cualquiera de las siguientes causas". Art. 441: lo mismo para los consejos de administración y
vigilancia; su numeral 1 remite al 412 y se lee como el 258 (I-1456). -/
def puedeRemoverse (s : SituacionPersonal) (otras : List CausaDeRemocion) : Bool :=
  impedidoParaDirigir .miembroDelDirectorio true s || !otras.isEmpty

/-- Un director que entra en mora de setenta días puede ser removido. -/
example : puedeRemoverse { sinImpedimentos with diasEnMora := 70 } [] = true := by decide

/-- Art. 412: la junta general, "en el plazo de tres días, convocará a sesión". Art. 441: quien preside,
"en el plazo de tres días contados a partir de la remoción, convocará a asamblea general". Si no lo
hacen, convoca el organismo de control. -/
def convocaElOrganismoDeControl (convocada : Bool) (diasDesdeLaRemocion : Nat) : Bool :=
  !convocada && decide (3 < diasDesdeLaRemocion)

/-- Art. 441: la asamblea "se realizará en un plazo máximo de treinta días". -/
def asambleaTrasRemocionATiempo (dias : Nat) : Bool := decide (dias ≤ 30)

/-- Días para corregir antes de la liquidación. Art. 412: "Si transcurrido el plazo de treinta días
contados desde la fecha en que el organismo de control dispuso las referidas remociones" la entidad no
corrige, se liquida. Art. 441: "Si transcurrido el plazo de noventa días". -/
def diasParaCorregir (popularYSolidaria : Bool) : Nat := if popularYSolidaria then 90 else 30

/-- Arts. 412 y 441: si no modificó sus procedimientos o el órgano no decidió, "se dispondrá sin más
trámite la liquidación forzosa de la entidad" (Art. 412). -/
def liquidacionTrasRemocion (popularYSolidaria modificoProcedimientos organoDecidio : Bool)
    (diasDesdeLaRemocion : Nat) : Bool :=
  decide (diasParaCorregir popularYSolidaria < diasDesdeLaRemocion) &&
    (!modificoProcedimientos || !organoDecidio)

/-- A los sesenta días un banco ya se liquida y una cooperativa todavía no. -/
example : liquidacionTrasRemocion false true false 60 = true ∧
    liquidacionTrasRemocion true true false 60 = false := by decide

/-! ## Art. 414: copias a la Superintendencia -/

/-- Art. 414, numeral 2: la copia certificada de la resolución del directorio "se remitirá a la
Superintendencia de Bancos dentro del término de un día contado a partir de la fecha en la que concluyó
la sesión". Días hábiles. -/
def copiaDeActaATiempo (diasHabiles : Nat) : Bool := decide (diasHabiles ≤ 1)

/-- Art. 414, numeral 1: se informa cada mes al directorio de las operaciones con una persona o grupo
"que sean superiores al 2% del patrimonio técnico de la entidad". -/
def entraEnInformeMensual (operacionesConElGrupo : List Nat) (patrimonioTecnico : Nat) : Bool :=
  decide (patrimonioTecnico * 2 < operacionesConElGrupo.sum * 100)

/-- Dos créditos del 1,5 % a personas relacionadas entran en el informe, aunque ninguno necesitó la
aprobación del directorio (Art. 410). -/
example : entraEnInformeMensual [15, 15] 1000 = true ∧ entraEnInformeMensual [15] 1000 = false := by
  decide

/-! ## Arts. 417 a 421 y 439.3: grupos financieros -/

/-- Integrante posible de un grupo. -/
inductive IntegranteDeGrupo where
  | banco
  | otraFinanciera
  | auxiliar
  | noFinanciera
  deriving Repr, DecidableEq

/-- Art. 417: el grupo está "conformado por más de una entidad que preste un servicio financiero o
realice actividades financieras o sea auxiliar del sistema financiero. Un grupo financiero deberá estar
integrado al menos por un banco." -/
def esGrupoFinanciero (integrantes : List IntegranteDeGrupo) : Bool :=
  decide (1 < (integrantes.filter (· != .noFinanciera)).length) && integrantes.contains .banco

example : esGrupoFinanciero [.banco, .auxiliar] = true := by decide
example : esGrupoFinanciero [.banco, .noFinanciera] = false := by decide
example : esGrupoFinanciero [.otraFinanciera, .auxiliar] = false := by decide

/-- Art. 419: se presume el grupo si hay "relaciones de negocio, dependencia de por lo menos el 20% de
las operaciones, de gestión o de propiedad indirecta, u otras". Dependencia en puntos básicos; el
porcentaje mide solo las operaciones. -/
def presuncionDeGrupo (relacionDeNegocio : Bool) (operacionesDependientesPb : Nat)
    (gestionOPropiedadIndirecta : Bool) : Bool :=
  relacionDeNegocio || decide (2000 ≤ operacionesDependientesPb) || gestionOPropiedadIndirecta

example : presuncionDeGrupo false 2000 false = true ∧ presuncionDeGrupo false 1999 false = false := by
  decide

/-- Destino de una inversión de una subsidiaria o afiliada. -/
inductive DestinoDeInversion where
  | entidadDelGrupo
  | accionistaDelGrupo
  | mercantilNoFinanciera
  | otraFinanciera
  deriving Repr, DecidableEq

/-- Art. 418: las subsidiarias y afiliadas "no podrán adquirir ni ser propietarias de acciones del banco
que haga cabeza de grupo financiero o de cualquier otra entidad del grupo", ni de "personas jurídicas
que sean accionistas de ellas", ni de "personas jurídicas mercantiles que operen en un ámbito distinto al
financiero". -/
def subsidiariaPuedeInvertir : DestinoDeInversion → Bool
  | .otraFinanciera => true
  | _ => false

/-- Cuánto puede invertir un banco en una empresa de finanzas tecnológicas. Art. 419: "hasta el 1% de su
patrimonio en entidades de finanzas tecnológicas". Art. 439.3: "Las entidades financieras privadas no
podrán participar en el capital de estas compañías", las de servicios financieros tecnológicos. Rige el
Art. 439.3 para las compañías del Art. 439.2 y el cupo queda para las demás (I-1457). -/
def cupoFintech (esCompaniaDeServiciosTecnologicos : Bool) (patrimonio : Nat) : Nat :=
  if esCompaniaDeServiciosTecnologicos then 0 else porcentaje 1 patrimonio

example : cupoFintech false (usd 80000000) = usd 800000 ∧ cupoFintech true (usd 80000000) = 0 := by
  decide

/-- Condiciones de una operación. -/
structure CondicionesDeOperacion where
  plazoEnDias : Nat
  tasaPb : Nat
  comisionPb : Nat
  garantia : Nat
  deriving Repr, DecidableEq

/-- Art. 420: los integrantes no pueden operar entre sí "en condiciones de plazo, precios, tasas, montos,
garantías y comisiones diferentes a las que utilicen en operaciones similares con terceros". -/
def operacionIntragrupoValida (entreIntegrantes conTerceros : CondicionesDeOperacion) : Bool :=
  entreIntegrantes == conTerceros

/-- Ni más barato ni más caro: una tasa distinta basta para incumplir. -/
example : operacionIntragrupoValida ⟨360, 700, 50, 120⟩ ⟨360, 900, 50, 120⟩ = false := by decide

/-- Art. 421: la cabeza de grupo "responderá por las pérdidas patrimoniales de las integrantes del grupo
financiero hasta por el valor porcentual de su participación". Participación en puntos básicos. -/
def responsabilidadDeLaCabeza (perdida participacionPb : Nat) : Nat :=
  perdida * participacionPb / 10000

/-- Nunca responde por más que la pérdida. -/
theorem cabeza_responde_hasta_la_perdida (p : Nat) {q : Nat} (h : q ≤ 10000) :
    responsabilidadDeLaCabeza p q ≤ p := by
  unfold responsabilidadDeLaCabeza
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000]; exact Nat.mul_le_mul_left p h)

/-- Con el 60 % de una filial que pierde US$ 5 millones, US$ 3 millones. -/
example : responsabilidadDeLaCabeza (usd 5000000) 6000 = usd 3000000 := by decide

end LeyesEcuador.CodigoMonetario
