import LeyesEcuador.LeyCompanias.CompaniasLiquidadorYCancelacion

/-!
# Liquidación abreviada, cancelación expedita y liquidación simplificada (Ley de Compañías, Arts. 414 a 414.26)

Autor: Daniel Sánchez

Las vías rápidas para cerrar una compañía, todas con el voto de la totalidad del capital, y las causas para
revocar el permiso de una sucursal extranjera.

Los términos llegan ya contados en días hábiles (I-1217).
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Trámite abreviado y cancelación expedita (Arts. 414, 414.4, 414.5, 414.16 y 414.18) -/

/-- Una obligación de la compañía. -/
structure ObligacionPendiente where
  monto : Nat
  /-- La asumió expresamente un socio o un tercero antes de iniciar el trámite. -/
  asumida : Bool
  /-- El acreedor es un socio que renunció a cobrarla en la junta. -/
  renunciada : Bool

/-- Art. 414.16: la compañía con pasivos puede usar el trámite abreviado "siempre y cuando tales obligaciones fueren asumidas, previo al inicio de dicho trámite y de
manera expresa, por sus socios, accionistas o terceros." Los socios "también podrán renunciar, de forma expresa en la respectiva junta general, al cobro de las
acreencias que mantengan contra la compañía". -/
def sinObligacionesConTerceros (obligaciones : List ObligacionPendiente) : Bool :=
  obligaciones.all fun o => o.monto == 0 || o.asumida || o.renunciada

/-- Art. 414.4: "Las compañías que no tengan obligaciones con terceros podrán solicitar a la Superintendencia que en un solo acto disponga su disolución, liquidación y
cancelación". Art. 414.5: el acta recoge que "la totalidad del capital social de la compañía o sociedad manifieste, inequívocamente, su voluntad de disolver y
liquidar la compañía". Art. 414: los "haberes pendientes de pago" con la Superintendencia no frenan la disolución, "Salvo el procedimiento de disolución
abreviado". -/
def procedeTramiteAbreviado (obligaciones : List ObligacionPendiente) (deudaConLaSuperintendencia capitalAFavor capitalSocial : Nat) : Bool :=
  sinObligacionesConTerceros obligaciones && decide (deudaConLaSuperintendencia = 0) &&
    pactoEstatutarioUnanime capitalAFavor capitalSocial

example : procedeTramiteAbreviado [⟨usd 500, true, false⟩] 0 100 100 = true := by decide
example : procedeTramiteAbreviado [⟨usd 500, false, false⟩] 0 100 100 = false := by decide
example : procedeTramiteAbreviado [] 0 99 100 = false := by decide

/-- Art. 414.5: la información contable se mantiene "durante siete años, de conformidad con el Código Tributario." -/
def debeConservarLaContabilidad (aniosCompletos : Nat) : Bool := decide (aniosCompletos < 7)

/-- Art. 414.18: la cancelación expedita se pide "con la anuencia de todos los socios o accionistas expresada en junta general, una vez que demuestre documentadamente que
su representada no tiene obligaciones pendientes con la Superintendencia de Compañías, Valores y Seguros". El acta ratifica que tampoco las hay con terceros. El
haber se adjudica "en proporción a su participación en el capital social". -/
def cancelacionExpedita (obligaciones : List ObligacionPendiente) (deudaConLaSuperintendencia haber : Nat)
    (participaciones : List (Nat × Bool)) : Option (List Nat) :=
  if sinObligacionesConTerceros obligaciones && decide (deudaConLaSuperintendencia = 0) && participaciones.all (·.2) then
    some (repartir haber (participaciones.map (·.1)))
  else none

example : cancelacionExpedita [] 0 (usd 100) [(3, true), (1, true)] = some [usd 75, usd 25] := by decide
example : cancelacionExpedita [] (usd 1) (usd 100) [(3, true), (1, true)] = none := by decide

/-! ## Cesión global de activos y pasivos (Art. 414.17) -/

/-- Art. 414.17: la cesión se aprueba "con el consentimiento unánime del capital social en junta general", a cambio de una contraprestación "que no podrá consistir en
acciones, participaciones o cuotas sociales del cesionario." Una compañía en liquidación puede ceder "siempre que no hubiera comenzado la distribución de su
patrimonio entre los accionistas o socios." -/
def cesionGlobalValida (capitalAFavor capitalSocial : Nat) (pagoEnAccionesDelCesionario repartoIniciado : Bool) : Bool :=
  pactoEstatutarioUnanime capitalAFavor capitalSocial && !pagoEnAccionesDelCesionario && !repartoIniciado

example : cesionGlobalValida 100 100 true false = false ∧ cesionGlobalValida 100 100 false false = true := by decide

/-! ## Liquidación simplificada (Arts. 414.21 a 414.26) -/

/-- Qué sucede con el plan de liquidación. -/
inductive EstadoDelPlan where
  | noPresentable
  | enOposicion
  | aprobado
  | debeModificarse
  | clausurado
  deriving Repr, DecidableEq

/-- Una objeción al plan: día hábil en que llegó, desde la última publicación, y si la Superintendencia la halla fundada. -/
structure Objecion where
  diaHabil : Nat
  fundada : Bool

/-- Art. 414.21: el plan pide "el consentimiento unánime de todo el capital social". Art. 414.22: los acreedores se oponen "en el término improrrogable de diez días
contado a partir de la última publicación"; "De no presentarse objeciones en dicho período de tiempo, el plan se entenderá aprobado". Art. 414.23: si la oposición es
fundada, "se concederá un término improrrogable de diez días para la presentación de un plan alternativo"; sin él "ordenará la clausura del procedimiento"; si no lo
es, el plan se aprueba. `diasDesdeElPedido` son los días hábiles desde que se pidió el plan alternativo; `alternativo` es el día hábil en que se presentó
el plan y si supera las objeciones; presentado tras el décimo día, se clausura. -/
def estadoDelPlan (unanime : Bool) (diasDesdeLaPublicacion : Nat) (objeciones : List Objecion) (diasDesdeElPedido : Nat)
    (alternativo : Option (Nat × Bool)) : EstadoDelPlan :=
  if !unanime then .noPresentable
  else if (objeciones.filter fun o => decide (o.diaHabil ≤ 10) && o.fundada).isEmpty then
    if diasDesdeLaPublicacion ≤ 10 then .enOposicion else .aprobado
  else match alternativo with
    | some (dia, supera) => if dia ≤ 10 && supera then .aprobado else .clausurado
    | none => if diasDesdeElPedido ≤ 10 then .debeModificarse else .clausurado

example : estadoDelPlan true 11 [] 0 none = .aprobado := by decide
/-- La objeción fundada del undécimo día llega tarde. -/
example : estadoDelPlan true 12 [⟨11, true⟩] 0 none = .aprobado := by decide
example : estadoDelPlan true 11 [⟨5, true⟩] 10 none = .debeModificarse := by decide
example : estadoDelPlan true 11 [⟨5, true⟩] 11 none = .clausurado := by decide
example : estadoDelPlan true 11 [⟨5, true⟩] 11 (some (11, true)) = .clausurado := by decide
example : estadoDelPlan true 11 [⟨5, true⟩] 11 (some (10, true)) = .aprobado := by decide

/-- Art. 414.22: la Superintendencia notifica el plan a los acreedores "en el plazo máximo de diez días contado a partir de su recepción. Dichas publicaciones serán
efectuadas por tres días consecutivos." -/
def planNotificadoATiempo (diasDesdeLaRecepcion diasConsecutivosPublicado : Nat) : Bool :=
  decide (diasDesdeLaRecepcion ≤ 10) && decide (3 ≤ diasConsecutivosPublicado)

/-- Art. 414.25: "la enajenación se realizará por un valor no inferior al avalúo de los bienes, a menos de que se trate de bienes perecederos". La venta privada pide
autorización del estatuto o de la junta. -/
def ventaSimplificadaValida (precio avaluo : Nat) (perecedero enSubasta ventaPrivadaAutorizada : Bool) : Bool :=
  (perecedero || decide (avaluo ≤ precio)) && (enSubasta || ventaPrivadaAutorizada)

example : ventaSimplificadaValida (usd 99) (usd 100) false true false = false := by decide
example : ventaSimplificadaValida (usd 50) (usd 100) true true false = true := by decide

/-- Art. 414.26: los interesados pueden apelar la cancelación "en un término de diez días contado a partir de la correspondiente notificación." -/
def apelacionDeLaCancelacionATiempo (diasHabiles : Nat) : Bool := decide (diasHabiles ≤ 10)

/-- Art. 414.26: "Si los activos disponibles de la compañía deudora resultaren insuficientes para cubrir todas sus obligaciones, se efectuará la liquidación hasta donde
los recursos disponibles así lo permitan". Devuelve `(pagado a los acreedores, remanente)`. -/
def resultadoDeLaLiquidacion (activo pasivo : Nat) : Nat × Nat := (min activo pasivo, activo - pasivo)

/-- Hay acta de carencia de patrimonio cuando no queda remanente, como en el Art. 406. -/
theorem acta_de_carencia (a p : Nat) : careceDePatrimonio a p = true ↔ (resultadoDeLaLiquidacion a p).2 = 0 :=
  carece_si_no_hay_remanente a p

/-! ## Permiso de las sucursales extranjeras (Art. 414.11) -/

/-- Casos del Art. 414.11 que siguen vigentes; el numeral 3 está derogado. -/
inductive CausaDeRevocatoria where
  | matrizExtinguida
  | sinRepresentante
  | actividadConcluidaOImposible
  /-- La pide el representante, con facultad expresa. -/
  | decisionDeLaMatriz (facultadExpresa : Bool)
  | violacionDeLaLey
  | obstaculizacionDelControl

/-- Art. 414.11: la matriz puede pedir la revocatoria a través del representante de la sucursal, "siempre que estuviera facultado expresamente para ello". Las otras
causas, como "Si la sucursal establecida en el Ecuador quedare sin representante debidamente acreditado", no piden nada más. -/
def puedeRevocarseElPermiso : CausaDeRevocatoria → Bool
  | .decisionDeLaMatriz f => f
  | _ => true

example : puedeRevocarseElPermiso (.decisionDeLaMatriz false) = false := by decide

end LeyesEcuador.LeyCompanias
