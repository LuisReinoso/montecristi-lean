import LeyesEcuador.LeyCompanias.CompaniasSASCapitalYAcciones
import LeyesEcuador.LeyCompanias.CompaniasDisolucionYLiquidacion

/-!
# SAS: asamblea, representante legal y actos societarios (Ley de Compañías, innumerados tras el Art. 317)

Autor: Daniel Sánchez

Inspección, convocatoria, actas y acuerdos de accionistas de la sociedad por acciones simplificada; plazos y
prohibiciones de su representante legal; mayorías para reformarla y transformarla; fusión abreviada; actos que
piden resolución previa de la Superintendencia y orden de las normas supletorias.

El quórum y la mayoría de la asamblea están en `CompaniasJuntasGenerales.lean`.
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Asamblea de accionistas -/

/-- `innumerado-tras-317-32`: el derecho de inspección "podrá ser ejercido durante los cinco (5) días hábiles anteriores a la reunión, a
menos que en el estatuto se convenga un término superior." -/
def inspeccionEnSASATiempo (diasHabilesAntes terminoEstatutario : Nat) : Bool :=
  decide (1 ≤ diasHabilesAntes) && decide (diasHabilesAntes ≤ max 5 terminoEstatutario)

example : inspeccionEnSASATiempo 5 0 = true ∧ inspeccionEnSASATiempo 6 0 = false ∧ inspeccionEnSASATiempo 6 10 = true := by
  decide

/-- `innumerado-tras-317-34`: "se entenderá que los accionistas que asistan a la reunión correspondiente han renunciado al derecho a ser
convocados, a menos que manifiesten su inconformidad con la falta de convocatoria antes que la reunión se lleve a cabo." Es la
regla del Art. 233 para la anónima. -/
def puedeAlegarFaltaDeConvocatoriaEnSAS (fueConvocado renuncioPorEscrito asistio protestoAntes : Bool) : Bool :=
  puedeAlegarFaltaDeConvocatoria fueConvocado renuncioPorEscrito asistio protestoAntes

example : puedeAlegarFaltaDeConvocatoriaEnSAS false true false false = false := by decide

/-- `innumerado-tras-317-38`: las actas se asientan "dentro de los 30 días siguientes a aquél en que la asamblea se celebró." El doble de
lo que tiene la anónima (Art. 246). La falta de las firmas anula el acta como prueba. -/
def actaDeSASValida (diasDesdeLaAsamblea : Nat) (firmaElPresidente firmaElSecretario : Bool) : Bool × Bool :=
  (decide (diasDesdeLaAsamblea ≤ 30), firmaElPresidente && firmaElSecretario)

example : actaDeSASValida 30 true false = (true, false) := by decide

/-- `innumerado-tras-317-39`: la asamblea universal vale "siempre que esté presente todo el capital social, y los asistentes acepten, por
unanimidad, la celebración de la asamblea universal." Si es por medios digitales, "todos los accionistas cursarán,
obligatoriamente, un correo electrónico dirigido al presidente y al secretario de la asamblea". -/
def asambleaUniversalValida (capitalPresente capitalSocial : Nat) (aceptacionUnanime esDigital
    todosEnviaronCorreo : Bool) : Bool :=
  juntaUniversalValida capitalPresente capitalSocial aceptacionUnanime && (!esDigital || todosEnviaronCorreo)

example : asambleaUniversalValida 100 100 true true false = false := by decide
example : asambleaUniversalValida 100 100 true false false = true := by decide

/-- `innumerado-tras-317-66`: "La prohibición contenida en el artículo 211 de esta Ley no será aplicable sobre una sociedad por acciones
simplificada, a menos que en el estatuto social se disponga lo contrario." -/
def puedeRepresentarEnSAS (elEstatutoMantieneLaProhibicion : Bool) (r : Representante) : Bool :=
  !elEstatutoMantieneLaProhibicion || puedeRepresentar r

/-- El administrador puede representar a un accionista en la SAS y no en la anónima. -/
example : puedeRepresentarEnSAS false .administrador = true ∧ puedeRepresentar .administrador = false := by decide

/-! ## Acuerdos de accionistas -/

/-- `innumerado-tras-317-40`: la compañía acata los acuerdos "cuando hubieren sido depositados en las oficinas donde funcione la
administración de la sociedad", y el presidente "no computará el voto proferido en contravención a un acuerdo de accionistas
debidamente depositado." -/
def votoSeComputa (contravieneElAcuerdo depositado : Bool) : Bool := !(contravieneElAcuerdo && depositado)

example : votoSeComputa true true = false ∧ votoSeComputa true false = true := by decide

/-- `innumerado-tras-317-40`: las aclaraciones se dan "dentro de los cinco (5) días comunes siguientes al recibo de la solicitud." Días
comunes: de calendario. -/
def aclaracionATiempo (diasDesdeElRecibo : Nat) : Bool := decide (diasDesdeElRecibo ≤ 5)

/-! ## Representante legal -/

/-- `innumerado-tras-317-42`: el representante inscribe su nombramiento "dentro de los treinta días posteriores a su designación. La fecha
de la inscripción del nombramiento será la del comienzo de sus funciones." El plazo es el del Art. 13. -/
def nombramientoEnSASATiempo (diasDesdeLaDesignacion : Nat) : Bool := nombramientoInscritoATiempo diasDesdeLaDesignacion

/-- `innumerado-tras-317-44`: la inscripción del reemplazo del único administrador "no podrá tardar por más de 30 días desde que se acordó la
referida separación, remoción o reemplazo", y la tardanza cuesta "una multa de hasta 3 salarios básicos unificados por cada mes
de retardo." Tope de la multa; meses completos de retardo. -/
def topePorRetardoEnSAS (diasDesdeElAcuerdo mesesDeRetardo sbu : Nat) : Nat :=
  if 30 < diasDesdeElAcuerdo then topePorRetardoDelReemplazo mesesDeRetardo sbu else 0

example : topePorRetardoEnSAS 30 0 (usd 482) = 0 ∧ topePorRetardoEnSAS 61 1 (usd 482) = usd 1446 := by decide

/-- `innumerado-tras-317-45`: el único administrador que renuncia sigue "hasta ser legalmente reemplazado, a menos que hubieren transcurrido
treinta días desde aquel en que se efectuó la inscripción de su renuncia en el Registro de Sociedades"; y si la asamblea no conoce
la renuncia "dentro de quince días siguientes a la entrega", basta una constancia de recepción. Son las reglas del Art. 269. -/
def renuncianteDeSASSigue (hayOtros reemplazado : Bool) (diasDesdeLaInscripcion : Nat) : Bool :=
  renuncianteSigueEnElCargo hayOtros reemplazado diasDesdeLaInscripcion

example : renuncianteDeSASSigue false false 30 = false := by decide

/-- `innumerado-tras-317-48`: el representante no contrata con la SAS, ni a través de "cualquier pariente dentro del cuarto grado de
consanguinidad o segundo grado de afinidad", salvo las excepciones de la anónima y "Los demás actos o contratos cuya celebración
hubiere sido aprobada por la asamblea de accionistas, con el consentimiento unánime de la totalidad de ellos, o aquéllos autorizados
por el estatuto social". Donde la anónima pide el 75 % de los presentes, la SAS pide a todos o el estatuto. Para vender o gravar
activos en favor del representante sigue el 75 % del Art. 261, literal h), "Salvo disposición en contrario del estatuto social". -/
def contratoPermitidoEnSAS (parte : Contraparte) (c : ContratoConLaCompania) (condicionesDeMercadoSinBeneficio
    : Bool) (consentimientoUnanime autorizaElEstatuto : Bool) (aFavor habilitadoPresente : Nat) : Bool :=
  contratoPermitido parte c condicionesDeMercadoSinBeneficio
    (consentimientoUnanime || autorizaElEstatuto ||
      (c == .enajenacionGravamenOCompraDeBienes && autorizadaPorLaJunta aFavor habilitadoPresente))

/-- Un contrato cualquiera con el 75 % vale en la anónima y no en la SAS. -/
example : contratoPermitidoEnSAS .elAdministrador .otro true false false 75 100 = false ∧
    contratoPermitido .elAdministrador .otro true (autorizadaPorLaJunta 75 100) = true := by decide
example : contratoPermitidoEnSAS .elAdministrador .enajenacionGravamenOCompraDeBienes true false false 75 100 = true := by
  decide

/-- `innumerado-tras-317-49`: "La comisión de vigilancia estará integrada por tres miembros, accionistas o no". La limitada la admite solo con
más de diez socios (Art. 135); la SAS, con cualquier número. -/
def comisionDeVigilanciaDeSASValida (miembros : Nat) : Bool := miembros == miembrosDeLaComisionDeVigilancia

/-- `innumerado-tras-317-65`: la información anual se remite "dentro del primer cuatrimestre del correspondiente ejercicio económico." Es el
plazo del Art. 20. -/
def informacionDeSASATiempo (mes : Nat) : Bool := informacionAnualATiempo mes

example : informacionDeSASATiempo 4 = true ∧ informacionDeSASATiempo 5 = false := by decide

/-! ## Reformas, transformación y fusión abreviada -/

/-- `innumerado-tras-317-50`: para un acto societario la asamblea se instala en primera convocatoria con "la mitad del capital social con
derecho a voto", y decide con "la mitad más uno de las acciones con derecho a voto, presentes en la respectiva reunión, salvo
previsión en contrario del estatuto social." Es el quórum ordinario de la SAS. -/
def actoSocietarioDeSASAprobado (c : Convocatoria) (capitalConVoto presentes aFavor : Nat) : Bool :=
  decide (0 < presentes) && quorumSAS c presentes capitalConVoto && resolucionSASAprobada aFavor presentes

/-- En segunda convocatoria basta un solo accionista. -/
example : actoSocietarioDeSASAprobado .primera 100 49 49 = false ∧ actoSocietarioDeSASAprobado .segunda 100 1 1 = true := by
  decide

/-- `innumerado-tras-317-50`: el acto va en documento privado, "a menos que la reforma implique la transferencia de bienes mediante escritura
pública, caso en el cual se regirá por dicha formalidad." La misma regla que al constituir. -/
def formaDelActoDeSAS (bienesQuePidenEscritura : List Bool) : FormaDelActo := formaDeConstituirLaSAS bienesQuePidenEscritura

/-- `innumerado-tras-317-52`: una compañía se transforma en SAS "antes de su disolución" con el voto de "cuando menos, las dos terceras
partes del capital social". La SAS se transforma en otra compañía con el mismo voto; ese inciso no repite la condición. -/
def transformacionEnSASAprobada (haciaSAS disuelta : Bool) (aFavor capitalSocial : Nat) : Bool :=
  (!haciaSAS || !disuelta) && alMenos 2 3 aFavor capitalSocial

example : transformacionEnSASAprobada true false 67 100 = true ∧ transformacionEnSASAprobada true false 66 100 = false ∧
    transformacionEnSASAprobada true true 67 100 = false ∧ transformacionEnSASAprobada false true 67 100 = true := by decide

/-- `innumerado-tras-317-56`: "En aquellos casos en que una sociedad por acciones simplificada detente más del 90% de las acciones de otra
sociedad de la misma especie", la absorbe por decisión de los representantes legales o las juntas directivas. -/
def fusionAbreviadaProcede (ambasSonSAS : Bool) (accionesQueTiene accionesTotales : Nat) : Bool :=
  ambasSonSAS && decide (accionesTotales * 9 < accionesQueTiene * 10)

example : fusionAbreviadaProcede true 90 100 = false ∧ fusionAbreviadaProcede true 91 100 = true := by decide

/-- `innumerado-tras-317-56`: la decisión se notifica "por tres días consecutivos, en un plazo máximo de tres días hábiles contado a partir de la
fecha en que los correspondientes órganos de administración tomaron la decisión". Cada notificación va con los días hábiles desde la
decisión: las tres deben caer dentro de los tres. -/
def notificacionDeFusionAbreviadaValida (diasHabiles : List Nat) : Bool :=
  publicacionCompleta diasHabiles && diasHabiles.all fun d => decide (1 ≤ d) && decide (d ≤ 3)

/-- El plazo no deja margen: se notifica en los días 1, 2 y 3. -/
example : notificacionDeFusionAbreviadaValida [1, 2, 3] = true ∧ notificacionDeFusionAbreviadaValida [2, 3, 4] = false := by
  decide

/-! ## Actos que piden resolución previa -/

/-- Actos societarios de la SAS. -/
inductive ActoDeSAS where
  | aumentoDeCapital
  | disminucionDeCapital
  | reformaDeEstatutos
  | transformacion
  | fusion
  | escision
  | disolucionVoluntaria
  | disolucionAbreviada
  | cancelacionExpedita
  | reactivacion
  | exclusionSinSentencia
  | exclusionConSentencia
  | convalidacionDeActoSujetoAAprobacion
  | convalidacionDeOtroActo
  deriving Repr, DecidableEq

/-- `innumerado-tras-317-80`: piden resolución la disminución, la transformación, la fusión, la escisión, la "Disolución, liquidación y
cancelación abreviada y cancelación expedita", la "Exclusión de accionistas, cuando no existiere sentencia ejecutoriada que la
ordenare" y la "Convalidación de actos societarios sujetos a aprobación previa de la Superintendencia". Los innumerados
siguientes añaden la reactivación y confirman que la disolución voluntaria no la pide. -/
def requiereResolucionPrevia : ActoDeSAS → Bool
  | .aumentoDeCapital => false
  | .reformaDeEstatutos => false
  | .disolucionVoluntaria => false
  | .exclusionConSentencia => false
  | .convalidacionDeOtroActo => false
  | _ => true

/- `innumerado-tras-317-60`: "solamente el proceso abreviado de disolución, liquidación y cancelación requerirá de una resolución
aprobatoria previa a su inscripción en el Registro de Sociedades." -/
example : requiereResolucionPrevia .disolucionVoluntaria = false ∧ requiereResolucionPrevia .disolucionAbreviada = true := by
  decide

/-- `innumerado-tras-317-63`: la SAS "puede reactivarse hasta antes de que se cancele su inscripción", si se solucionó la causa. "Si la disolución
tuvo como antecedente un informe de inspección o control", hace falta un informe favorable. -/
def sasPuedeReactivarse (inscripcionCancelada causaSolucionada disueltaPorInforme informeFavorable : Bool) : Bool :=
  puedeReactivarse inscripcionCancelada causaSolucionada disueltaPorInforme informeFavorable

example : sasPuedeReactivarse false true true false = false := by decide
example : sasPuedeReactivarse false true false false = true := by decide

/-- `innumerado-tras-317-80`: la potestad de iniciar el control posterior "caducará en el plazo de siete años, contado a partir de la inscripción
del acto societario en el Registro de Sociedades." -/
def controlPosteriorDeSASCaduco (aniosDesdeLaInscripcion : Nat) : Bool := decide (7 ≤ aniosDesdeLaInscripcion)

example : controlPosteriorDeSASCaduco 6 = false ∧ controlPosteriorDeSASCaduco 7 = true := by decide

/-! ## Cláusulas unánimes y normas supletorias -/

/-- Cláusulas del estatuto de una SAS. -/
inductive ClausulaDeSAS where
  | restriccionALaNegociacion
  | autorizacionParaTransferir
  | mediacionOArbitraje
  | otra
  deriving Repr, DecidableEq

/-- `innumerado-tras-317-72`: las cláusulas de restricción, autorización o arbitraje "sólo podrán ser incluidas o modificadas mediante la
resolución unánime de los titulares del cien por ciento (100 %) del capital social." Las demás van por la regla ordinaria. -/
def clausulaAprobada (c : ClausulaDeSAS) (aFavor presentes capitalSocial : Nat) : Bool :=
  match c with
  | .otra => resolucionSASAprobada aFavor presentes
  | _ => pactoEstatutarioUnanime aFavor capitalSocial

example : clausulaAprobada .mediacionOArbitraje 99 99 100 = false ∧ clausulaAprobada .otra 60 99 100 = true := by decide

/-- `innumerado-tras-317-78`: en lo no previsto, la SAS sigue "las disposiciones contenidas en su estatuto social y, únicamente cuando no
resulten contradictorias con sus cláusulas estatutarias, por las normas legales que rigen a la sociedad anónima", después las
disposiciones generales y las del Código de Comercio y del Código Civil. Cada fuente es lo que ella dice sobre el punto, si dice
algo; rige la primera que lo resuelve. -/
def reglaSupletoria (seccionDeSAS estatuto normasDeAnonima disposicionesGenerales codigos : Option Nat) : Option Nat :=
  [seccionDeSAS, estatuto, normasDeAnonima, disposicionesGenerales, codigos].findSome? id

/-- El estatuto va antes que las normas de la anónima. -/
example : reglaSupletoria none (some 1) (some 2) none none = some 1 := by decide
/-- La sección de la SAS va antes que el estatuto. -/
theorem la_seccion_va_primero (r : Nat) (e a g c : Option Nat) : reglaSupletoria (some r) e a g c = some r := rfl

end LeyesEcuador.LeyCompanias
