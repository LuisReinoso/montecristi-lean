import LeyesEcuador.LeyCompanias.CompaniasLiquidadorYCancelacion

/-!
# Superintendencia de Compañías (Ley de Compañías, Arts. 431 a 460)

Autor: Daniel Sánchez

A qué compañías controla, cuándo interviene por una inspección, los plazos de la inspección y del reemplazo del
Superintendente, y las multas con cuantía propia.
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Control e intervención (Arts. 431 y 432) -/

/-- Art. 431: ejerce la vigilancia y control "De las compañías nacionales anónimas, en comandita por acciones y de economía mixta, en general", de las extranjeras, "De las compañías
de responsabilidad limitada" y "De las sociedades por acciones simplificada". La colectiva y la comandita simple no están en la lista. -/
def controladaPorLaSuperintendencia (e : Especie) (extranjeraQueOperaAqui : Bool) : Bool :=
  extranjeraQueOperaAqui || match e with
    | .nombreColectivo | .comanditaSimple => false
    | _ => true

example : (todasLasEspecies.filter (controladaPorLaSuperintendencia · false)).length + 2 = todasLasEspecies.length := by decide

/-- Art. 432: si se comprueba "que se han violado los derechos de los socios, que se ha contravenido el contrato social o la ley, o que se ha abusado de la personalidad jurídica de la
sociedad según lo dispuesto en el Art. 17; en perjuicio de la propia compañía, de sus socios o terceros, se dispondrá inmediatamente la intervención de la compañía." -/
def intervencionPorInspeccion (derechosViolados contratoOLeyContravenidos abusoDePersonalidad hayPerjuicio : Bool) : Bool :=
  (derechosViolados || contratoOLeyContravenidos || abusoDePersonalidad) && hayPerjuicio

/-- La infracción sin perjuicio no basta. -/
example : intervencionPorInspeccion false true false false = false := by decide

/-- La intervención de esta regla es uno de los casos del Art. 354, que remite al Art. 432. -/
theorem inspeccion_es_caso_del_354 (a b c d : Bool) (h : intervencionPorInspeccion a b c d = true) :
    intervencionProcede { casoDeLosArts325O432 := intervencionPorInspeccion a b c d } = true := by
  rw [h]; decide

/-! ## Plazos e informes (Arts. 436, 442, 443 y 459) -/

/-- Art. 436: en caso de ausencia definitiva, el Presidente envía la terna "en el plazo máximo de treinta días", y el nuevo Superintendente dura "el tiempo que faltare para completar
el período para el cual fue designada la persona en cuyo reemplazo asume el cargo." -/
def ternaATiempo (diasDesdeLaAusencia : Nat) : Bool := decide (diasDesdeLaAusencia ≤ 30)

def duracionDelReemplazo (periodo transcurrido : Nat) : Nat := periodo - transcurrido

/-- Art. 442: a la compañía inspeccionada se le concede "un término de hasta treinta días, a fin de que pueda formular sus descargos". -/
def terminoDeDescargosValido (diasHabilesConcedidos : Nat) : Bool := decide (diasHabilesConcedidos ≤ 30)

/-- Art. 443: el informe de inspección puede darse a conocer de oficio a los accionistas del sector público en las compañías de economía mixta y en las anónimas en que instituciones
públicas "tuvieren el 50% o más de su capital social". -/
def informeAlSectorPublico (e : Especie) (capitalPublico capitalSocial : Nat) : Bool :=
  e == .economiaMixta || (e == .anonima && decide (capitalSocial ≤ capitalPublico * 2))

example : informeAlSectorPublico .anonima 50 100 = true ∧ informeAlSectorPublico .anonima 49 100 = false := by decide

/-- Art. 459: la periodicidad de los reportes al Registro Crediticio "en ningún caso podrá ser superior a un mes." Y no se reportan valores "que no se hayan originado en operaciones de
crédito directas y que no hayan sido solicitadas expresamente por el cliente." -/
def periodicidadValida (meses : Nat) : Bool := decide (1 ≤ meses) && decide (meses ≤ 1)

def valorReportable (creditoDirecto solicitadoPorElCliente : Bool) : Bool := creditoDirecto && solicitadoPorElCliente

/-! ## Multas (Arts. 445 y 460) -/

/-- Art. 445: si "la Ley no contuviere una sanción especial", el Superintendente puede imponer una multa que "no excederá de doce salarios mínimo vitales generales". El Art. 457, reformado
después, lleva las multas de la ley a doce salarios básicos, y el modelo usa ese tope (I-1247). -/
def multaResidualValida (haySancionEspecial : Bool) (anio multa : Nat) : Bool :=
  !haySancionEspecial && multaDentroDelTope anio multa

example : multaResidualValida false 2026 (usd 5784) = true ∧ multaResidualValida true 2026 (usd 1) = false := by decide

/-- Faltas con la información crediticia. -/
inductive FaltaCrediticia where
  | informacionFalsaConDolo
  | informacionFalsaPorErrorOCulpa
  | divulgacionSinAutorizacion
  deriving Repr, DecidableEq

/-- Art. 460: quien da información falsa con dolo paga "una multa de 50 salarios básicos unificados"; por error o culpa, "una multa de hasta 20 Remuneraciones Básicas Unificadas cada vez"; y
quien divulga la base sin autorización, "una multa de 100 salarios básicos unificados". Son cuantías propias, mayores que el tope general del Art. 457 (I-1248). La segunda es un
máximo; las otras dos son fijas. -/
def multaCrediticiaValida (f : FaltaCrediticia) (salarioBasico multa : Nat) : Bool :=
  match f with
  | .informacionFalsaConDolo => decide (multa = 50 * salarioBasico)
  | .informacionFalsaPorErrorOCulpa => decide (multa ≤ 20 * salarioBasico)
  | .divulgacionSinAutorizacion => decide (multa = 100 * salarioBasico)

example : multaCrediticiaValida .divulgacionSinAutorizacion (usd 482) (usd 48200) = true := by decide
example : multaCrediticiaValida .informacionFalsaConDolo (usd 482) (usd 5784) = false := by decide

/-- Art. 460: el Superintendente se pronuncia "en un término de 30 días sobre cualquier infracción puesta en su conocimiento". -/
def pronunciamientoATiempo (diasHabiles : Nat) : Bool := decide (diasHabiles ≤ 30)

/-! ## Cancelación de un acto inscrito (innumerado tras el Art. 457) -/

/-- `innumerado-tras-457-1`: cada socio infractor recibe "multa equivalente de hasta diez (10) salarios básicos unificados." -/
def multaPorActoCanceladoValida (salarioBasico multa : Nat) : Bool := decide (multa ≤ 10 * salarioBasico)

/-- `innumerado-tras-457-1`: los representantes restauran la información "en el plazo improrrogable de 60 días contados a partir de la inscripción de la cancelación registral." Si no lo
hacen, "la sociedad se verá incursa en la causal de disolución". -/
def disolucionPorNoRestaurar (restaurada : Bool) (diasDesdeLaCancelacion : Nat) : Bool :=
  !restaurada && decide (60 < diasDesdeLaCancelacion)

example : disolucionPorNoRestaurar false 60 = false ∧ disolucionPorNoRestaurar false 61 = true := by decide

end LeyesEcuador.LeyCompanias
