import LeyesEcuador.LeyCompanias.CompaniasDeberesDelAdministrador
import LeyesEcuador.LeyCompanias.CompaniasColectivaYComandita
import LeyesEcuador.LeyCompanias.CompaniasPersonalidadYFormacion
import LeyesEcuador.LeyCompanias.CompaniasAccionesYCapital

/-!
# SAS: constitución, capital y acciones (Ley de Compañías, innumerados tras el Art. 317)

Autor: Daniel Sánchez

Qué actividades puede tener la sociedad por acciones simplificada, qué suple la ley cuando el documento
constitutivo calla, los aportes, el aumento de capital, el derecho de preferencia, el voto por acción y las
restricciones para transferir acciones.

El capital mínimo, el plazo de pago y el valor nominal están en `CompaniasSociosYCapital.lean`; las asambleas,
en `CompaniasSASAsambleaYActos.lean`. Los términos van en días hábiles y los plazos en días de calendario
(I-1227).
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Personalidad y actividades -/

/-- `innumerado-tras-317-2`: la SAS, "una vez inscrita en el Registro de Sociedades de la Superintendencia de Compañías,
Valores y Seguros, formará una persona jurídica distinta de sus accionistas." -/
def sasEsPersonaJuridica (documentoCelebrado inscritaEnElRegistroDeSociedades : Bool) : Bool :=
  estadoDeLaCompania documentoCelebrado inscritaEnElRegistroDeSociedades == .constituida

/-- `innumerado-tras-317-11`: quienes celebren contratos "a nombre de una sociedad por acciones simplificada no constituida
legalmente, serán solidaria e ilimitadamente responsables frente a terceros." -/
def respondeQuienContrataPorLaSAS (documentoCelebrado inscrita : Bool) : Bool :=
  !sasEsPersonaJuridica documentoCelebrado inscrita

/-- Con el documento firmado y sin inscripción, la SAS está en formación y responde quien contrató. -/
example : respondeQuienContrataPorLaSAS true false = true ∧ respondeQuienContrataPorLaSAS true true = false := by
  decide

/-- Actividades que una SAS puede proponerse. -/
inductive ActividadDeSAS where
  | civilOMercantil
  | financiera
  | mercadoDeValores
  | seguros
  | sectorEstrategicoOMineria
  | otraConTratamientoEspecial
  deriving Repr, DecidableEq

/-- `innumerado-tras-317-4`: las SAS "no podrán realizar actividades relacionadas con operaciones financieras, de mercado de
valores, seguros" y otras que tengan un tratamiento especial. Los sectores estratégicos y la minería los agregó una ley que
la Corte Constitucional declaró inconstitucional, así que ya no están prohibidos por esta norma (I-1242). -/
def actividadPermitidaASAS : ActividadDeSAS → Bool
  | .civilOMercantil => true
  | .sectorEstrategicoOMineria => true
  | _ => false

/-! ## Documento constitutivo y control previo -/

/-- `innumerado-tras-317-7`: "Si nada se expresa en el acto de constitución, se entenderá que la sociedad se ha constituido por
plazo indefinido", y "Si nada se expresa en el acto de constitución, se entenderá que la sociedad podrá realizar cualquier
actividad lícita". Si una actividad lícita cabe en el objeto: `none` es el silencio. -/
def actividadEnElObjeto (objeto : Option (List Nat)) (actividad : Nat) : Bool :=
  match objeto with
  | none => true
  | some l => l.contains actividad

example : actividadEnElObjeto none 7 = true ∧ actividadEnElObjeto (some [1, 2]) 7 = false := by decide

/-- El silencio sobre el plazo deja a la SAS sin vencimiento, como en las demás compañías. -/
example : duracionIndefinida none = true := by decide

/-- `innumerado-tras-317-8`: la Superintendencia notifica las observaciones "para que, en el término de diez días, éstos subsanen
su omisión." Si no se corrigen a tiempo, puede negar la constitución. -/
def solicitudPuedeNegarse (corrigieron : Bool) (diasHabilesDesdeLaNotificacion : Nat) : Bool :=
  !corrigieron && decide (10 < diasHabilesDesdeLaNotificacion)

example : solicitudPuedeNegarse false 10 = false ∧ solicitudPuedeNegarse false 11 = true := by decide

/-! ## Aportes -/

/-- Cómo se aporta a la SAS. -/
inductive AporteASAS where
  | numerario
  | especie
  deriving Repr, DecidableEq

/-- `innumerado-tras-317-14`: el dinero se deposita en la cuenta de la compañía "en un plazo máximo de 24 meses". -/
def aporteEnNumerarioATiempo (meses : Nat) : Bool := pagoDeSASATiempo meses

/-- `innumerado-tras-317-16`: "Los aportes en especie deberán integrarse en un 100% al momento de la suscripción." -/
def aporteEnEspecieDeSASValido (suscrito entregado : Nat) : Bool := aporteEnEspecieIntegrado suscrito entregado

/-- Lo que debe estar pagado `meses` después de suscribir, según el tipo de aporte. En dinero, nada hasta el mes 24. -/
def debePagado (a : AporteASAS) (suscrito meses : Nat) : Nat :=
  match a with
  | .especie => suscrito
  | .numerario => if aporteEnNumerarioATiempo meses then 0 else suscrito

example : debePagado .numerario (usd 100) 24 = 0 ∧ debePagado .numerario (usd 100) 25 = usd 100 ∧
    debePagado .especie (usd 100) 0 = usd 100 := by decide

/-- `innumerado-tras-317-16`: los fundadores y peritos responden solidariamente "por la diferencia entre la valoración que
hubiesen realizado o aprobado y el valor real de las aportaciones." Es la misma cuenta del Art. 162 para la anónima, sin las
excepciones del aumento. -/
def diferenciaDeAvaluoEnSAS (valorAtribuido valorReal : Nat) : Nat :=
  responsabilidadPorAvaluo valorAtribuido valorReal false true false

example : diferenciaDeAvaluoEnSAS (usd 900) (usd 600) = usd 300 := by decide

/-- Forma del documento en que consta un acto de la SAS. -/
inductive FormaDelActo where
  | documentoPrivado
  | escrituraPublica
  deriving Repr, DecidableEq

/-- `innumerado-tras-317-18`: "Cuando los activos aportados a la sociedad comprendan bienes cuya transferencia requiera escritura
pública, la constitución de la sociedad deberá hacerse de igual manera". Cada bien va con `true` si su transferencia pide
escritura. -/
def formaDeConstituirLaSAS (bienesQuePidenEscritura : List Bool) : FormaDelActo :=
  if bienesQuePidenEscritura.any id then .escrituraPublica else .documentoPrivado

example : formaDeConstituirLaSAS [] = .documentoPrivado ∧ formaDeConstituirLaSAS [false, true] = .escrituraPublica := by
  decide

/-! ## Clases de acciones y voto -/

/-- `innumerado-tras-317-19`: salvo que el estatuto diga otra cosa, los derechos de una clase "no podrán ser suprimidos ni
modificados mediante reforma de los estatutos sin el consentimiento unánime de los accionistas de la clase cuyos derechos se
pretenden reformar." -/
def reformaDeClaseValida (elEstatutoLoPermite : Bool) (consientenDeLaClase accionesDeLaClase : Nat) : Bool :=
  elEstatutoLoPermite || pactoEstatutarioUnanime consientenDeLaClase accionesDeLaClase

example : reformaDeClaseValida false 99 100 = false := by decide

/-- `innumerado-tras-317-23`: "Salvo disposición en contrario del estatuto social, cada accionista dispondrá de un voto por cada
acción que posea o represente." `votosPorAccion` es lo que diga el estatuto para la serie. -/
def votosEnSAS (acciones : Nat) (votosPorAccion : Option Nat) : Nat := acciones * votosPorAccion.getD 1

example : votosEnSAS 10 none = 10 ∧ votosEnSAS 10 (some 3) = 30 := by decide

/-! ## Aumento de capital y preferencia -/

/-- `innumerado-tras-317-20`: "en ningún caso el plazo para el pago en numerario de las acciones producto del aumento de capital
excederá de 24 meses." -/
def pagoDelAumentoATiempo (mesesDesdeLaSuscripcion : Nat) : Bool := pagoDeSASATiempo mesesDesdeLaSuscripcion

/-- `innumerado-tras-317-21`: "los accionistas tendrán derecho de preferencia en ese aumento, en proporción a sus acciones, si es que
en el estatuto social no se conviniere lo contrario." El plazo es el pactado; "de no haberlo, será de treinta días desde la
publicación del respectivo acuerdo de la asamblea de accionistas." -/
def preferenciaEnSASATiempo (elEstatutoLaQuita : Bool) (plazoPactado : Option Nat)
    (diasDesdeLaPublicacion : Nat) : Bool :=
  !elEstatutoLaQuita && decide (diasDesdeLaPublicacion ≤ plazoPactado.getD 30)

/-- Si el estatuto calla, la preferencia de la SAS dura lo mismo que la de la anónima. -/
theorem preferencia_supletoria_como_anonima (d : Nat) :
    preferenciaEnSASATiempo false none d = preferenciaEjercidaATiempo d := by
  simp [preferenciaEnSASATiempo, preferenciaEjercidaATiempo]

example : preferenciaEnSASATiempo true none 1 = false ∧ preferenciaEnSASATiempo false (some 10) 11 = false := by decide

/-- `innumerado-tras-317-22`: si el aumento sale de cuentas patrimoniales, los accionistas reciben las acciones "en estricta prorrata
a su participación en el capital social." -/
def atribucionEnSAS (nuevas : Nat) (acciones : List Nat) : List Nat := atribucionDeAcciones nuevas acciones

example : atribucionEnSAS 10 [60, 40] = [6, 4] := by decide

/-! ## Restricciones a la transferencia -/

/-- Lo que el estatuto dice sobre transferir una clase de acciones. -/
inductive RestriccionDeTransferencia where
  | ninguna
  | requiereAutorizacion
  | prohibida
  deriving Repr, DecidableEq

/-- `innumerado-tras-317-26`: el estatuto puede pedir autorización previa de la asamblea; "De no haberse pactado dicha estipulación de
forma expresa, se entenderá que las acciones son libremente transferibles." -/
def transferenciaConforme (r : RestriccionDeTransferencia) (autorizada : Bool) : Bool :=
  match r with
  | .ninguna => true
  | .requiereAutorizacion => autorizada
  | .prohibida => false

/-- `innumerado-tras-317-27`: "Toda negociación o transferencia de acciones efectuada en contravención a lo previsto en los artículos
anteriores, adolecerá de nulidad relativa." -/
def transferenciaConNulidadRelativa (r : RestriccionDeTransferencia) (autorizada : Bool) : Bool :=
  !transferenciaConforme r autorizada

example : transferenciaConNulidadRelativa .requiereAutorizacion false = true := by decide
example : transferenciaConNulidadRelativa .ninguna false = false := by decide

/-! ## Exclusión de accionistas -/

/-- `innumerado-tras-317-28`: tras un cambio de control en una sociedad accionista, su exclusión pide el voto de "cuando menos la mitad
más una de las acciones con derecho a voto, presentes en la respectiva reunión, excluido el voto del accionista que fuere objeto
de estas medidas." Más de la mitad (I-1212). -/
def exclusionPorCambioDeControl (aFavor presentesConVoto delExcluidoPresentes : Nat) : Bool :=
  resolucionSASAprobada aFavor (presentesConVoto - delExcluidoPresentes)

/-- `innumerado-tras-317-67`: las demás exclusiones piden "cuando menos, la mitad más uno del capital social con derecho de voto. Para el
cómputo de dicho quórum decisorio, no se contará el porcentaje representado por el accionista o los accionistas que fueren objeto
de esta medida." Aquí la base es todo el capital, no solo el presente. -/
def exclusionDeAccionistaAprobada (sentenciaLaOrdena : Bool) (aFavor capitalConVoto delExcluido : Nat) : Bool :=
  sentenciaLaOrdena || mayoriaAbsoluta aFavor (capitalConVoto - delExcluido)

/-- Con 100 acciones, 40 del excluido y 40 presentes de las otras 60: 25 votos bastan por cambio de control, no para las demás causas. -/
example : exclusionPorCambioDeControl 25 80 40 = true ∧ exclusionDeAccionistaAprobada false 25 100 40 = false := by decide
example : exclusionDeAccionistaAprobada false 31 100 40 = true := by decide

/-- Si excluye la mayoría de todo el capital, también excluiría la mayoría de los presentes. -/
theorem exclusion_general_mas_exigente (f p c e ep : Nat) (hp : p - ep ≤ c - e)
    (h : exclusionDeAccionistaAprobada false f c e = true) : exclusionPorCambioDeControl f p ep = true := by
  simp only [exclusionDeAccionistaAprobada, exclusionPorCambioDeControl, resolucionSASAprobada, mayoriaAbsoluta,
    Bool.false_or, decide_eq_true_eq] at *
  omega

/-- `innumerado-tras-317-67`: las sociedades extranjeras son excluibles "cuando hubieren incumplido sus obligaciones documentales por, al
menos, dos años consecutivos". -/
def extranjeraExcluibleDeSAS (aniosConsecutivos : Nat) : Bool := sociaExtranjeraExcluible aniosConsecutivos

/-! ## Asistencia financiera -/

/-- `innumerado-tras-317-70`: "Salvo disposición en contrario del estatuto social o de la totalidad de su capital social expresada en la
asamblea de accionistas", la SAS no puede prestar ni dar garantías para que se compren sus propias acciones. -/
def asistenciaFinancieraPermitida (elEstatutoLaPermite : Bool) (capitalQueConsiente capitalSocial : Nat) : Bool :=
  elEstatutoLaPermite || pactoEstatutarioUnanime capitalQueConsiente capitalSocial

example : asistenciaFinancieraPermitida false 99 100 = false ∧ asistenciaFinancieraPermitida false 100 100 = true := by
  decide

end LeyesEcuador.LeyCompanias
