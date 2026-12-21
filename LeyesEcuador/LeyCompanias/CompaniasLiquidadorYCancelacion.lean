import LeyesEcuador.LeyCompanias.CompaniasEscisionEIntervencion

/-!
# Pago a los acreedores, liquidador y cancelación (Ley de Compañías, Arts. 362 a 412)

Autor: Daniel Sánchez

En qué orden cobran los acreedores, cuándo puede repartirse el remanente, quién puede ser liquidador y de qué
responde, y qué pasa si aparecen deudas o bienes después de cancelada la compañía.

El término de sesenta días y los balances están en `CompaniasDisolucionYLiquidacion`.
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Acreedores (Arts. 362, 367, 374 y 414.24) -/

/-- Cuándo se paga una acreencia. -/
inductive TurnoDePago where
  /-- En el orden del Código Civil. -/
  | ordinario
  /-- Al final, antes de repartir a los socios. -/
  | alFinal
  | noSePaga
  deriving Repr, DecidableEq

/-- Arts. 362 y 374: los acreedores tienen el "término de sesenta días" para presentar sus documentos. Art. 367: se paga "a los acreedores que hayan
probado su calidad en el término conferido para el efecto y a todos los que aparezcan reconocidos como tales en la contabilidad de la compañía, con
la debida justificación. Si se presentan acreedores luego del término legal, sus acreencias, de estar debidamente justificadas, se las tomará en
cuenta al final del proceso de liquidación." Art. 414.24: igual en la liquidación simplificada, "en caso de existir remanente, antes de la distribución
del acervo social entre los socios o accionistas". `diasHabiles`: `none` si nunca se presentó. -/
def turnoDePago (justificada enLaContabilidad : Bool) (diasHabiles : Option Nat) : TurnoDePago :=
  if !justificada then .noSePaga
  else if enLaContabilidad then .ordinario
  else match diasHabiles with
    | none => .noSePaga
    | some d => if d ≤ terminoDeAcreedores then .ordinario else .alFinal

example : turnoDePago true false (some 60) = .ordinario ∧ turnoDePago true false (some 61) = .alFinal := by decide
/-- El que consta en la contabilidad no pierde su turno por no presentarse. -/
example : turnoDePago true true none = .ordinario := by decide

/-- Art. 362: la Superintendencia ordena por resolución "Convocar a los acreedores con el fin de que en el término de sesenta días presenten a la compañía
los documentos que justifiquen sus acreencias". Art. 374: en la disolución voluntaria los convoca "a través de aviso publicado en su portal web". -/
def acreedorATiempo (diasHabiles : Nat) : Bool := decide (diasHabiles ≤ terminoDeAcreedores)

/-- Art. 402: "Ningún socio o accionista podrá exigir la entrega del haber que le corresponda en la división de la masa social, mientras no se hallen
extinguidas todas las deudas y obligaciones de la compañía." Art. 389: el liquidador reparte cuando "hayan sido satisfechos todos los acreedores o
depositado el importe de sus créditos." -/
def puedeRepartirse (deudas pagado depositado : Nat) : Bool := decide (deudas ≤ pagado + depositado)

example : puedeRepartirse (usd 100) (usd 60) (usd 40) = true := by decide
example : puedeRepartirse (usd 100) (usd 60) (usd 39) = false := by decide

/-! ## Causa de disolución y contribución (Arts. 378 y 382E) -/

/-- Art. 378: la compañía no puede cumplir su objeto "cuando la autorización o permiso estatal que requiere para operar le ha sido retirado
definitivamente, salvo que dicho acto administrativo sea susceptible de algún recurso y este tenga efecto suspensivo." -/
def objetoImposiblePorRetiroDelPermiso (retiroDefinitivo recursoSuspensivoDisponible : Bool) : Bool :=
  retiroDefinitivo && !recursoSuspensivoDisponible

example : objetoImposiblePorRetiroDelPermiso true true = false := by decide

/-- Art. 382E: "La contribución se calculará de manera proporcional hasta la fecha de emisión de la resolución de disolución", y desde ahí no se genera; con la
reactivación se debe también la del "tiempo que permaneció en estado de disolución y liquidación." `diaDeLaResolucion` es el día del año, sobre 365
(I-1249). -/
def contribucionDelAnioDeDisolucion (contribucionDelAnio diaDeLaResolucion : Nat) (seReactivo : Bool) : Nat :=
  if seReactivo then contribucionDelAnio else contribucionDelAnio * min diaDeLaResolucion 365 / 365

example : contribucionDelAnioDeDisolucion (usd 365) 73 false = usd 73 := by decide
example : contribucionDelAnioDeDisolucion (usd 365) 73 true = usd 365 := by decide

/-! ## El liquidador (Arts. 386, 387, 391, 392, 395, 396 y 401) -/

/-- Art. 387: "No podrán ser liquidadores de una compañía quienes no tienen capacidad civil, ni sus acreedores, deudores o representantes de estos." -/
def puedeSerLiquidador (capaz acreedorDeLaCompania deudorDeLaCompania representaAUnoDeEllos : Bool) : Bool :=
  capaz && !acreedorDeLaCompania && !deudorDeLaCompania && !representaAUnoDeEllos

/-- Art. 386: el liquidador que designa la Superintendencia no responde por las deudas de la compañía con el Estado, "salvo que, en ejercicio de sus funciones, no
aplique el orden de prelación previsto en el Código Civil para el pago de las acreencias, o, teniendo recursos la compañía, hubiera omitido el pago de las
obligaciones." La exención no alcanza "a los representantes legales a cargo de la liquidación." Si el liquidador está exento. -/
def exentoPorDeudasPublicas (designadoPorLaSuperintendencia respetoLaPrelacion omitioPagarConRecursos : Bool) : Bool :=
  designadoPorLaSuperintendencia && respetoLaPrelacion && !omitioPagarConRecursos

example : exentoPorDeudasPublicas false true false = false := by decide

/-- Art. 391: pueden pedir la remoción los socios "que representen por lo menos el veinticinco por ciento del capital pagado, cuando se hubieren producido hechos que
ameriten su remoción." La Superintendencia también puede removerlo de oficio. -/
def sociosPuedenPedirRemocion (capitalPagadoQuePide capitalPagado : Nat) (hayHechos : Bool) : Bool :=
  hayHechos && alMenos 1 4 capitalPagadoQuePide capitalPagado

example : sociosPuedenPedirRemocion 25 100 true = true ∧ sociosPuedenPedirRemocion 24 100 true = false := by decide

/-- Art. 392: se multa a los administradores que "retardaren dicha entrega por más de cinco días desde que fueron notificadas por escrito por el liquidador". Es la
regla que el Art. 357 usa para el interventor. -/
def multaPorNoEntregarAlLiquidador (seNego causaJustificada : Bool) (dias : Nat) : Bool :=
  multaPorNoEntregarAlInterventor seNego causaJustificada dias

example : multaPorNoEntregarAlLiquidador false false 5 = false ∧ multaPorNoEntregarAlLiquidador false false 6 = true := by decide

/-- Art. 395: "La venta de bienes inmuebles o del total del activo y pasivo la efectuará: a) En remate; o, b) Directamente, siempre que el estatuto haya dado esta
facultad al liquidador, o la junta general exonerare del proceso de pública subasta". Los muebles se venden de cualquiera de las dos formas. -/
def ventaDirectaValida (inmuebleOTodoElPatrimonio facultadEstatutaria exoneradoPorLaJunta : Bool) : Bool :=
  !inmuebleOTodoElPatrimonio || facultadEstatutaria || exoneradoPorLaJunta

/-- Art. 401: el liquidador y el representante legal no adquieren bienes de la compañía, "a menos que la junta general de socios o accionistas, lo acepte. Esta
prohibición se extiende al cónyuge y parientes dentro del cuarto grado de consanguinidad o segundo de afinidad." El artículo no nombra al conviviente; el
modelo lo incluye (I-1250). `none`: compra el propio liquidador. -/
def puedeComprarBienes (relacion : Option Parentesco) (loAceptaLaJunta : Bool) : Bool :=
  loAceptaLaJunta || match relacion with
    | none => false
    | some p => !parienteCercano p

example : puedeComprarBienes none false = false ∧ puedeComprarBienes (some (.consanguinidad 5)) false = true := by decide

/-- Art. 396: las inscripciones de la liquidación están exentas de impuestos y tasas, "a excepción de aquellas resoluciones que resulten de una disolución voluntaria y
anticipada." El notario o registrador que se retarda paga una "multa, de uno a doce salarios básicos unificados del trabajador en general". -/
def inscripcionExenta (disolucionVoluntaria : Bool) : Bool := !disolucionVoluntaria

def multaPorRetardoEnLaAnotacionValida (salarioBasico multa : Nat) : Bool :=
  decide (salarioBasico ≤ multa) && decide (multa ≤ 12 * salarioBasico)

example : multaPorRetardoEnLaAnotacionValida (usd 482) (usd 481) = false ∧ multaPorRetardoEnLaAnotacionValida (usd 482) (usd 5784) = true := by decide

/-! ## Después del reparto (Arts. 403, 406, 412 y 422) -/

/-- Art. 403: los acreedores que aparecen después del reparto reclaman a los socios "en proporción a la cuota de liquidación percibida y hasta el monto que éstos
hubieren recibido, hasta dentro de los tres años contados desde la aprobación del balance final de liquidación en junta general." Lo que pueden cobrar a cada
socio, según las cuotas repartidas. -/
def reclamoALosSocios (deuda aniosDesdeElBalance : Nat) (cuotas : List Nat) : List Nat :=
  if aniosDesdeElBalance < 3 then repartir (min deuda cuotas.sum) cuotas else cuotas.map (fun _ => 0)

example : reclamoALosSocios (usd 100) 2 [usd 300, usd 100] = [usd 75, usd 25] := by decide
/-- La deuda mayor que lo repartido no pasa de lo que cada uno recibió. -/
example : reclamoALosSocios (usd 900) 0 [usd 300, usd 100] = [usd 300, usd 100] := by decide
example : reclamoALosSocios (usd 100) 3 [usd 300, usd 100] = [0, 0] := by decide

/-- Dentro de los tres años, lo cobrado entre todos no pasa de lo que se repartió. -/
theorem reclamo_no_pasa_de_lo_repartido (d a : Nat) (c : List Nat) (h : a < 3) :
    (reclamoALosSocios d a c).sum ≤ c.sum := by
  simp only [reclamoALosSocios, h, ↓reduceIte]
  exact Nat.le_trans (repartir_sum_le _ _) (Nat.min_le_right _ _)

/-- Art. 406: carece de patrimonio la compañía cuyos "activos resultarán insuficientes para cubrir las obligaciones de la compañía en liquidación", y también "Si
realizado el activo y saneado el pasivo se establece que no existe remanente." -/
def careceDePatrimonio (activo pasivo : Nat) : Bool := decide (activo < pasivo) || decide (activo - pasivo = 0)

/-- Las dos causas juntas equivalen a que no quede nada por repartir. -/
theorem carece_si_no_hay_remanente (a p : Nat) : careceDePatrimonio a p = true ↔ a - p = 0 := by
  simp only [careceDePatrimonio, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- Art. 412: los bienes que aparecen tras la cancelación se adjudican ante notario "en proporción al aporte de cada socio en el momento de la liquidación", salvo
"los acuerdos a los que lleguen los socios o accionistas". Es el reparto del Art. 368. -/
def repartoDelActivoSobrevenido (activo : Nat) (aportes : List Nat) (acuerdo : Option (List Nat)) : List Nat :=
  repartoDelRemanente activo aportes acuerdo

example : repartoDelActivoSobrevenido (usd 100) [3, 1] none = [usd 75, usd 25] := by decide

/-- Art. 422: los liquidadores que pagan deudas con su dinero "no podrán ejercer contra los socios derechos mayores que los que corresponderían a los acreedores
pagados." -/
def reembolsoAlLiquidador (pagado derechoDelAcreedorContraLosSocios : Nat) : Nat :=
  min pagado derechoDelAcreedorContraLosSocios

end LeyesEcuador.LeyCompanias
