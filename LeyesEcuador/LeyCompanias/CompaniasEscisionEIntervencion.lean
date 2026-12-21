import LeyesEcuador.LeyCompanias.CompaniasTransformacionYFusion

/-!
# Escisión, sucursales, fusión transfronteriza e intervención (Ley de Compañías, Arts. 345.1 a 345.4, 345.6, 345.7, 351, 353, 354, 356 y 357)

Autor: Daniel Sánchez

Las tres modalidades de escisión, cómo se reparten las acciones, los activos y las deudas, la transformación de
una sucursal extranjera, las fusiones con compañías de otro país y cuándo se interviene una compañía.
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Modalidades de la escisión (Arts. 345.1 a 345.4) -/

/-- Art. 345.1: "Escisión total, escisión parcial o segregación." -/
inductive ModalidadDeEscision where
  | total
  | parcial
  | segregacion
  deriving Repr, DecidableEq

/-- Art. 345.2: la total es "la extinción de una sociedad, con división de todo su patrimonio en dos o más partes". Las otras dos la dejan viva. -/
def seExtingueLaEscindida : ModalidadDeEscision → Bool
  | .total => true
  | _ => false

/-- Quién recibe las acciones de las sociedades beneficiarias. -/
inductive RecibeLasAcciones where
  | losSocios
  | laPropiaSociedad
  deriving Repr, DecidableEq

/-- Art. 345.3: en la parcial las reciben los socios de la que se escinde, "reduciendo ésta el capital social en la cuantía necesaria." Art. 345.4: en
la segregación, la entrega es "recibiendo a cambio la sociedad segregada acciones, participaciones o cuotas de las sociedades beneficiarias." -/
def recibeLasAcciones : ModalidadDeEscision → RecibeLasAcciones
  | .segregacion => .laPropiaSociedad
  | _ => .losSocios

/-- Solo la parcial obliga a reducir el capital: la total extingue la sociedad y en la segregación entra un activo a cambio de otro. -/
def reduceSuCapital (m : ModalidadDeEscision) : Bool :=
  !seExtingueLaEscindida m && recibeLasAcciones m == .losSocios

example : [ModalidadDeEscision.total, .parcial, .segregacion].map reduceSuCapital = [false, true, false] := by decide

/-! ## Reparto de acciones, activos y deudas (Arts. 345.1, 345.6, 345.7 y 351) -/

/-- Art. 345.1: los socios participan en las beneficiarias "en la misma proporción que tengan en aquélla, salvo que por unanimidad del capital social
de la compañía escindente, se apruebe una participación diferente." -/
def repartoEnLaBeneficiaria (acciones : Nat) (participaciones : List Nat) (otroReparto : List Nat)
    (capitalQueLoAprueba : Nat) : List Nat :=
  if pactoEstatutarioUnanime capitalQueLoAprueba participaciones.sum then otroReparto
  else canjeDeAcciones acciones participaciones

example : repartoEnLaBeneficiaria 10 [60, 40] [10, 0] 99 = [6, 4] := by decide
example : repartoEnLaBeneficiaria 10 [60, 40] [10, 0] 100 = [10, 0] := by decide

/-- Art. 345.7: con varias beneficiarias, si no se dan a los socios acciones de todas ellas, "será necesario el consentimiento individual de todos los
afectados." `consienten` recorre a los socios que no reciben de todas. -/
def repartoIncompletoValido (consienten : List Bool) : Bool := consienten.all id

example : repartoIncompletoValido [true, false] = false := by decide

/-- Art. 345.6: en la total, un activo que las bases olvidaron se distribuye "entre todas las compañías beneficiarias de manera proporcional al activo
atribuido a cada una de ellas en las bases de la escisión." -/
def activoOlvidado (valor : Nat) (activoAtribuido : List Nat) : List Nat := repartir valor activoAtribuido

example : activoOlvidado (usd 100) [usd 300, usd 100] = [usd 75, usd 25] := by decide

/-- Art. 351: por una deuda incumplida responden solidariamente todas las participantes, pero "la responsabilidad de las compañías beneficiarias se
limitará a los activos netos que les hubieren correspondido en el acuerdo de escisión." Lo que el acreedor puede pedir a una compañía. -/
def exigibleTrasLaEscision (deuda : Nat) (activosNetosRecibidos : Option Nat) : Nat :=
  match activosNetosRecibidos with
  | none => deuda
  | some a => min deuda a

/-- La escindida (`none`) responde por todo; la beneficiaria, hasta lo que recibió. -/
example : exigibleTrasLaEscision (usd 1000) none = usd 1000 ∧ exigibleTrasLaEscision (usd 1000) (some (usd 400)) = usd 400 := by
  decide

/-- Art. 345.6: la deuda que las bases de la escisión total no atribuyeron la responden "solidariamente de él todas las sociedades beneficiarias." El Art.
351 lo repite para la escindente que se extingue. Ese caso no menciona el límite de los activos netos (I-1246). -/
def exigiblePorDeudaNoAtribuida (deuda : Nat) : Nat := exigibleTrasLaEscision deuda none

/-! ## Balance, sucursales y fusiones transfronterizas -/

/-- `innumerado-tras-352-9`: el balance va "cortado al día anterior a la fecha de celebración de la correspondiente junta general o asamblea, salvo en el
caso de la transformación de una sucursal en sociedad local, en cuyo caso el balance será cortado al día anterior al otorgamiento de la
escritura correspondiente." Día de corte. -/
def diaDeCorteDelBalance (esSucursal : Bool) (diaDeLaJunta diaDeLaEscritura : Nat) : Nat :=
  (if esSucursal then diaDeLaEscritura else diaDeLaJunta) - 1

example : diaDeCorteDelBalance false 10 30 = 9 ∧ diaDeCorteDelBalance true 10 30 = 29 := by decide

/-- El corte de esta regla es el que el Art. 332 pide a la transformación. -/
theorem corte_como_transformacion (j e : Nat) (h : 0 < j) :
    balanceDeTransformacionBienCortado (diaDeCorteDelBalance false j e) j = true := by
  simp only [balanceDeTransformacionBienCortado, diaDeCorteDelBalance, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  omega

/-- `innumerado-tras-352-2`: al transformar una sucursal, la compañía extranjera "responderá solidariamente por las obligaciones contraídas hasta esa fecha
por la sucursal de compañía extranjera", y "El capital de la sociedad resultante de la transformación será igual al capital asignado a la
sucursal". -/
def matrizResponde (diaDeLaObligacion diaDeLaTransformacion : Nat) : Bool := decide (diaDeLaObligacion ≤ diaDeLaTransformacion)

def capitalTrasTransformarLaSucursal (capitalAsignado : Nat) : Nat := capitalAsignado

/-- `innumerado-tras-352-5`: "Podrán participar en fusiones transfronterizas las sociedades anónimas, en comandita por acciones y responsabilidad
limitada." -/
def puedeFusionarseConExtranjera : Especie → Bool
  | .anonima | .comanditaPorAcciones | .responsabilidadLimitada => true
  | _ => false

example : (todasLasEspecies.filter puedeFusionarseConExtranjera).length = 3 := by decide

/-! ## Intervención (Arts. 353, 354, 356 y 357) -/

/-- Hechos que el Art. 354 toma en cuenta. -/
structure HechosDeIntervencion where
  socioDenunciaPerjuicio : Bool := false
  irregularidadContableComprobada : Bool := false
  irregularidadPuedeCausarPerjuicio : Bool := false
  noRemitioInformacionRequerida : Bool := false
  motivosParaTemerEncubrimiento : Bool := false
  captacionSinGarantiasConRiesgo : Bool := false
  ofertaPublicaSinRequisitos : Bool := false
  /-- Persiste sin auditor (Art. 325) o está en el caso del Art. 432, inciso cuarto. -/
  casoDeLosArts325O432 : Bool := false
  indiciosDeActividadReservada : Bool := false

/-- Art. 354: la Superintendencia declara la intervención "solamente en los siguientes casos": la denuncia de un socio; irregularidades contables que
"pudieren generar perjuicios para los socios, accionistas o terceros"; no remitir la información pedida "siempre que hubiere motivos para temer
que, con su renuencia, la compañía trate de encubrir una situación económica o financiera"; captar dinero del público; los casos de los Arts. 325 y
432; y los indicios de actividades "que sean privativas de las instituciones del sistema financiero". -/
def intervencionProcede (h : HechosDeIntervencion) : Bool :=
  h.socioDenunciaPerjuicio || (h.irregularidadContableComprobada && h.irregularidadPuedeCausarPerjuicio) ||
    (h.noRemitioInformacionRequerida && h.motivosParaTemerEncubrimiento) || h.captacionSinGarantiasConRiesgo ||
    h.ofertaPublicaSinRequisitos || h.casoDeLosArts325O432 || h.indiciosDeActividadReservada

/-- No enviar la información, sin motivo de sospecha, no basta. -/
example : intervencionProcede { noRemitioInformacionRequerida := true } = false := by decide
/-- La lista es cerrada: sin ninguno de esos hechos no hay intervención. -/
example : intervencionProcede {} = false := by decide

/-- Art. 353: las operaciones que piden la firma del interventor y no la tienen "carecerán de validez para la compañía intervenida, pero el o los
representantes legales, administradores o personeros que los hubieren autorizado, serán personal y pecuniariamente responsables".
Devuelve `(vale para la compañía, responde el administrador)`. -/
def efectoDeLaOperacionIntervenida (requiereFirma firmada : Bool) : Bool × Bool :=
  let vale := !requiereFirma || firmada
  (vale, !vale)

example : efectoDeLaOperacionIntervenida true false = (false, true) := by decide

/-- Art. 356: si la denuncia "resultare manifiestamente infundada", se multa a los denunciantes con "hasta doce salarios básicos unificados del trabajador
en general", y responden solidariamente. -/
def multaPorDenunciaInfundadaValida (infundada : Bool) (anio multa : Nat) : Bool := infundada && multaDentroDelTope anio multa

example : multaPorDenunciaInfundadaValida true 2026 (usd 5785) = false := by decide

/-- Art. 357: se multa a los administradores que "retardaren dicha entrega por más de cinco días, desde que fueron notificadas por escrito por el
interventor designado". Es la regla del Art. 263, numeral 7. -/
def multaPorNoEntregarAlInterventor (seNego causaJustificada : Bool) (dias : Nat) : Bool :=
  multaPorNoEntregarLosLibros seNego causaJustificada dias

example : multaPorNoEntregarAlInterventor false false 6 = true := by decide

end LeyesEcuador.LeyCompanias
