import LeyesEcuador.LeyCompanias.CompaniasLiquidadorYCancelacion

/-!
# Compañías extranjeras, cambio de domicilio y grupos empresariales (Ley de Compañías, Arts. 415 a 419J y 429.3 a 429.15)

Autor: Daniel Sánchez

Requisitos de la sucursal de una compañía extranjera, traslado del domicilio a otro país, presunción de
subordinación y reglas entre la matriz y sus subordinadas.
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Sucursales de compañías extranjeras (Arts. 415, 416 y 419) -/

/-- Lo que una compañía extranjera acredita para operar habitualmente en el Ecuador. -/
structure SolicitudDeSucursal where
  constituidaSegunSuLey : Bool
  puedeCrearSucursalesYDecidioHacerlo : Bool
  representantesPermanentes : Nat
  representanteExtranjero : Bool
  representanteResidente : Bool
  capitalAsignado : Nat

/-- Art. 416: "Si el representante fuere un ciudadano extranjero, deberá tener en el Ecuador la calidad de residente." -/
def representanteAdmisible (extranjero residente : Bool) : Bool := !extranjero || residente

/-- Art. 415: debe "Tener permanentemente en el Ecuador, cuando menos, un representante con amplias facultades" y un capital asignado que "no podrá ser menor al fijado por el
Superintendente de Compañías, Valores y Seguros". También comprueba que existe según su ley y que puede crear sucursales. `minimo` es el fijado por el
Superintendente. -/
def sucursalPuedeOperar (minimo : Nat) (s : SolicitudDeSucursal) : Bool :=
  s.constituidaSegunSuLey && s.puedeCrearSucursalesYDecidioHacerlo && decide (1 ≤ s.representantesPermanentes) &&
    representanteAdmisible s.representanteExtranjero s.representanteResidente && decide (minimo ≤ s.capitalAsignado)

example : sucursalPuedeOperar (usd 2000) ⟨true, true, 1, true, false, usd 5000⟩ = false := by decide
example : sucursalPuedeOperar (usd 2000) ⟨true, true, 1, true, true, usd 2000⟩ = true := by decide

/-- Art. 419: el apoderado que renuncia sigue en funciones "hasta ser legalmente reemplazado, a menos que hubieren transcurrido treinta días desde aquel en que se efectuó la
anotación en el Registro Mercantil." Si la sucursal está demandada o debe atender un requerimiento, "el apoderado renunciante continuará en ejercicio de sus funciones
hasta ser legalmente reemplazado", salvo orden de un juez. -/
def apoderadoRenuncianteSigue (reemplazado sucursalRequerida ordenJudicialEnContra : Bool) (diasDesdeLaAnotacion : Nat) : Bool :=
  !reemplazado && ((sucursalRequerida && !ordenJudicialEnContra) || decide (diasDesdeLaAnotacion < 30))

example : apoderadoRenuncianteSigue false false false 30 = false := by decide
example : apoderadoRenuncianteSigue false true false 90 = true := by decide

/-! ## Traslado del domicilio al extranjero (Arts. 419C y 419D) -/

/-- Art. 419C: el traslado "sólo podrá realizarse si el Estado a cuyo territorio se traslada permite el mantenimiento de la personalidad jurídica de la sociedad." No pueden
trasladarse "las sociedades intervenidas, en liquidación, ni aquellas que se encuentren en concurso de acreedores." Art. 419D: la decisión necesita "una mayoría que
represente, al menos, el 75% del capital social de la sociedad que pretende emigrar", y "La aprobación del balance final de operaciones con el pasivo completamente
saneado." -/
def puedeTrasladarseAlExtranjero (destinoMantieneLaPersonalidad intervenida enLiquidacion enConcurso pasivoSaneado : Bool)
    (capitalAFavor capitalSocial : Nat) : Bool :=
  destinoMantieneLaPersonalidad && !intervenida && !enLiquidacion && !enConcurso && pasivoSaneado &&
    alMenos 3 4 capitalAFavor capitalSocial

example : puedeTrasladarseAlExtranjero true false false false true 75 100 = true := by decide
example : puedeTrasladarseAlExtranjero true false false false true 74 100 = false := by decide
example : puedeTrasladarseAlExtranjero true true false false true 100 100 = false := by decide

/-! ## Subordinación (Arts. 429.3 y 429.4) -/

/-- Hechos con los que el Art. 429.3 presume que una compañía está subordinada. -/
structure VinculoConLaMatriz where
  /-- Acciones con voto de la matriz y de sus otras subordinadas. -/
  accionesConVotoDelGrupo : Nat
  accionesConVoto : Nat
  aseguraLaMayoriaDecisoria : Bool := false
  influenciaDominantePorContrato : Bool := false
  acuerdoDeActuacionConjunta : Bool := false
  actuaPorCuentaDeLaMatriz : Bool := false
  /-- La matriz decide o predefinió la actuación y así obtiene la mayoría de los beneficios. -/
  poderDeDecisionConMayoriaDeBeneficios : Bool := false
  derechoALaMayoriaDeLosBeneficios : Bool := false
  retieneLaMayorParteDeLosRiesgos : Bool := false

/-- Art. 429.3: "Se presumirá que una compañía es subordinada de otra cuando se encuentre en uno o más de los siguientes casos": el primero, "Cuando más del cincuenta por ciento
(50%) del capital pertenezca a la matriz, directamente o por intermedio o con el concurso de sus subordinadas", donde "solamente se computarán a las acciones que otorguen
derecho de voto." -/
def sePresumeSubordinada (v : VinculoConLaMatriz) : Bool :=
  mayoriaAbsoluta v.accionesConVotoDelGrupo v.accionesConVoto || v.aseguraLaMayoriaDecisoria ||
    v.influenciaDominantePorContrato || v.acuerdoDeActuacionConjunta || v.actuaPorCuentaDeLaMatriz ||
    v.poderDeDecisionConMayoriaDeBeneficios || v.derechoALaMayoriaDeLosBeneficios || v.retieneLaMayorParteDeLosRiesgos

/-- La mitad exacta no basta, pero sí junto a un acuerdo de actuación conjunta. -/
example : sePresumeSubordinada { accionesConVotoDelGrupo := 50, accionesConVoto := 100 } = false := by decide
example : sePresumeSubordinada { accionesConVotoDelGrupo := 51, accionesConVoto := 100 } = true := by decide
example : sePresumeSubordinada { accionesConVotoDelGrupo := 50, accionesConVoto := 100, acuerdoDeActuacionConjunta := true } = true := by
  decide

/-- Quién compra acciones de la matriz. -/
inductive Adquirente where
  | subordinada
  | administradorDeLaSubordinada
  | tercero
  deriving Repr, DecidableEq

/-- Art. 429.4: "Las compañías subordinadas no podrán adquirir, por ninguna vía, ni directa ni indirectamente, acciones con derecho de voto o participaciones emitidas por su
compañía matriz. Esta prohibición también es aplicable para los administradores de las compañías subordinadas. Será nula cualquier adquisición que contravenga esta
prohibición." La acción sin voto queda fuera de ese inciso. -/
def adquisicionDeLaMatrizNula (a : Adquirente) (accionSinVoto : Bool) : Bool := a != .tercero && !accionSinVoto

example : adquisicionDeLaMatrizNula .administradorDeLaSubordinada false = true := by decide

/-! ## Responsabilidad, registro y decisiones del grupo (Arts. 429.8, 429.9, 429.14 y 429.15) -/

/-- Art. 429.8: si la quiebra de la subordinada "hubiera sido producida por actuaciones realizadas por la compañía matriz o sus controlantes en virtud de la subordinación", la
matriz y las demás "responderán, en forma subsidiaria, por los créditos insolutos de la compañía declarada en quiebra". El interés de la matriz se presume, "salvo que"
demuestren "que la correspondiente quiebra fue ocasionada por una causa distinta." Lo que se puede cobrar al grupo. -/
def exigibleAlGrupo (quiebraPorActosDeLaMatriz pruebaDeOtraCausa : Bool) (creditos activos : Nat) : Nat :=
  if quiebraPorActosDeLaMatriz && !pruebaDeOtraCausa then creditos - activos else 0

example : exigibleAlGrupo true false (usd 1000) (usd 300) = usd 700 := by decide
/-- Sin quiebra causada por la matriz, el grupo no responde. -/
example : exigibleAlGrupo false false (usd 1000) (usd 300) = 0 := by decide

/-- Art. 429.9: el documento que declara el control se presenta "dentro de los treinta días siguientes a la configuración de la situación de control." Después, la Superintendencia
"podrá declarar la situación de vinculación" y multar. -/
def controlDeclaradoATiempo (diasDesdeElControl : Nat) : Bool := decide (diasDesdeElControl ≤ 30)

example : controlDeclaradoATiempo 30 = true ∧ controlDeclaradoATiempo 31 = false := by decide

/-- Si la matriz es dueña de toda la subordinada, requisito de los Arts. 429.14 y 429.15. -/
def integramenteParticipada (accionesDeLaMatriz accionesTotales : Nat) : Bool :=
  pactoEstatutarioUnanime accionesDeLaMatriz accionesTotales

/-- Art. 429.14: la junta de la matriz autoriza vender o gravar activos de la subordinada "Cuando la compañía matriz fuera titular de todas las acciones o participaciones sociales".
Si el negocio es con un socio de la matriz, requiere el "voto favorable del 75% de los socios o accionistas de la compañía matriz concurrentes a la reunión habilitados para
votar", y los que no tienen prohibición de votar "constituirán el cien por ciento del capital habilitado para tomar la decisión." Se cuenta por capital (I-1251). -/
def matrizAutorizaNegocioConSuSocio (accionesDeLaMatriz accionesTotales capitalAFavor capitalHabilitadoPresente : Nat) : Bool :=
  integramenteParticipada accionesDeLaMatriz accionesTotales && autorizadaPorLaJunta capitalAFavor capitalHabilitadoPresente

/-- El socio interesado con 60 de 100 no vota: deciden los otros 40, y bastan 30. -/
example : matrizAutorizaNegocioConSuSocio 10 10 30 40 = true ∧ matrizAutorizaNegocioConSuSocio 10 10 29 40 = false := by decide
example : matrizAutorizaNegocioConSuSocio 9 10 40 40 = false := by decide

/-- Art. 429.15: a la matriz se la demanda también en el domicilio de sus subordinadas, "siempre que la sociedad matriz fuera titular de todas las acciones o participaciones sociales en
que se divida el capital de la sociedad o sociedades subordinadas." -/
def competenteElJuezDeLaOtra (accionesDeLaMatriz accionesTotales : Nat) : Bool :=
  integramenteParticipada accionesDeLaMatriz accionesTotales

end LeyesEcuador.LeyCompanias
