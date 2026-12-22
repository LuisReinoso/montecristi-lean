import LeyesEcuador.CodigoMonetario.ComfChequesAcciones

/-!
# Usuarios financieros: cargos no aceptados y reclamos (Código Orgánico Monetario y Financiero, Arts. 154, 158.1, 158.2, 158.3 y 158.5)

Autor: Daniel Sánchez

Un cargo solo vale si el cliente lo aceptó antes y la entidad puede probarlo. Si
no puede, devuelve el dinero con intereses, con o sin reclamo. Aquí quedan los
términos para responder un reclamo, los de la devolución y las causas por las que
el organismo de control suspende un cobro.

Los artículos numerados con punto los agregó la ley del R.O.-S. 1, 11-II-2022.
Los términos se cuentan en días hábiles.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Arts. 154, 158.2 y 158.5: qué cargo vale -/

/-- Un cargo o cobro a la cuenta de un cliente. -/
structure Cargo where
  monto : Nat
  /-- El cliente lo aceptó de forma expresa y antes del cargo. -/
  aceptado : Bool
  /-- La entidad tiene el respaldo de esa aceptación. -/
  respaldo : Bool
  deriving Repr, DecidableEq

/-- Art. 154: los cargos se efectúan "luego de que hayan sido expresa y
previamente aceptados". Art. 158.2: las entidades "deberán probar, por cualquier
forma reconocida por la Ley", que "contaban con la aceptación previa y expresa de
sus clientes". Sin respaldo, el cargo se trata como no aceptado. -/
def cargoValido (c : Cargo) : Bool := c.aceptado && c.respaldo

/-- La carga de la prueba es de la entidad: el cargo aceptado que no puede probar
no vale. -/
theorem sin_respaldo_no_vale (m : Nat) (a : Bool) : cargoValido ⟨m, a, false⟩ = false := by
  simp [cargoValido]

/-- Casos en que el organismo de control ordena suspender un cobro. -/
structure CausasDeSuspension where
  /-- Numeral 1: "no corresponde a un servicio financiero efectivamente
  prestado" (Art. 158.5). -/
  servicioNoPrestado : Bool
  /-- Numeral 2: condiciones no divulgadas ni pactadas antes. -/
  condicionesNoPactadas : Bool
  /-- Numeral 3: producto no aceptado antes. -/
  noAceptado : Bool
  /-- Numeral 4: la entidad no tiene respaldos. -/
  sinRespaldos : Bool
  /-- Numeral 5: el tercero no entrega las autorizaciones. -/
  terceroSinAutorizaciones : Bool
  deriving Repr

/-- Art. 158.5: los organismos de control "ordenarán la suspensión del cobro o del
cargo realizado por una entidad financiera por servicios o productos financieros y
no financieros" en cualquiera de los cinco casos. -/
def debeSuspenderse (c : CausasDeSuspension) : Bool :=
  c.servicioNoPrestado || c.condicionesNoPactadas || c.noAceptado || c.sinRespaldos ||
    c.terceroSinAutorizaciones

/-- Las causas de aceptación y respaldo de un cargo (numerales 3 y 4). -/
def causasDelCargo (c : Cargo) : CausasDeSuspension :=
  { servicioNoPrestado := false, condicionesNoPactadas := false, noAceptado := !c.aceptado,
    sinRespaldos := !c.respaldo, terceroSinAutorizaciones := false }

/-- Si el servicio se prestó y las condiciones se pactaron, se suspende justo el
cargo que no vale según los Arts. 154 y 158.2. -/
theorem suspension_iff_cargo_no_valido (c : Cargo) :
    debeSuspenderse (causasDelCargo c) = !cargoValido c := by
  rcases c with ⟨m, a, r⟩
  cases a <;> cases r <;> rfl

/-! ## Art. 158.1: reclamos -/

/-- De dónde viene el reclamo. -/
inductive OrigenDelReclamo where
  | nacional
  | internacional
  deriving Repr, DecidableEq

/-- Art. 158.1: la entidad responde "en el término máximo de quince (15) días,
tratándose de reclamos originados en el país, y en el término máximo de cuarenta
(40) días cuando el reclamo se produzca por operaciones relacionadas con
transacciones internacionales, contados desde la presentación de la queja o
reclamo". -/
def terminoParaResponder : OrigenDelReclamo → Nat
  | .nacional => 15
  | .internacional => 40

/-- `respuesta` son los días hábiles que tardó, o `none` si no hubo. -/
def respondidoATiempo (o : OrigenDelReclamo) (respuesta : Option Nat) : Bool :=
  match respuesta with
  | none => false
  | some d => decide (d ≤ terminoParaResponder o)

/-- Art. 158.1: "En los casos de reclamos en los que no exista la autorización
previa del cliente o usuario para los cargos o cobros, así como en los casos que
no hubieran sido respondidos dentro de los términos establecidos para el efecto,
la entidad financiera deberá devolver, sin más trámite, la totalidad del monto
disputado". -/
def debeDevolverPorReclamo (c : Cargo) (o : OrigenDelReclamo) (respuesta : Option Nat) : Bool :=
  !cargoValido c || !respondidoATiempo o respuesta

/-- El silencio obliga a devolver aunque el cargo fuera válido. -/
example : debeDevolverPorReclamo ⟨usd 20, true, true⟩ .nacional (some 16) = true := by decide
example : debeDevolverPorReclamo ⟨usd 20, true, true⟩ .internacional (some 16) = false := by decide
example : debeDevolverPorReclamo ⟨usd 20, true, true⟩ .nacional none = true := by decide

/-- Art. 158.1: se devuelve el monto "más los intereses calculados desde la fecha
en la que ocurrieron los cargos y cobros objeto del reclamo hasta la fecha de
devolución, a la tasa de interés legal publicada por el Banco Central del Ecuador
y vigente a la fecha efectiva de pago". Una sola tasa para todos los días, con el
interés simple de I-1420. -/
def montoADevolver (cargo tasaLegalPb diasDesdeElCargo : Nat) : Nat :=
  cargo + interesPorDias cargo tasaLegalPb diasDesdeElCargo

/-- US$ 100 cobrados hace un año, con tasa legal del 8 %: US$ 108. -/
example : montoADevolver (usd 100) 800 365 = usd 108 := by decide

/-- Nunca se devuelve menos que lo cobrado, y esperar no abarata la deuda. -/
theorem devolucion_monotona (c t : Nat) {d d' : Nat} (h : d ≤ d') :
    c ≤ montoADevolver c t d ∧ montoADevolver c t d ≤ montoADevolver c t d' := by
  simp only [montoADevolver, interesPorDias]
  have : c * t * d / 3650000 ≤ c * t * d' / 3650000 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  omega

/-- Quién dispone la devolución. -/
inductive OrigenDeLaDevolucion where
  /-- Por el reclamo del cliente (Art. 158.1). -/
  | reclamo
  /-- Por orden de la superintendencia (Art. 158.1). -/
  | ordenDeLaSuperintendencia
  /-- De oficio, sin reclamo (Art. 158.3). -/
  | oficio
  deriving Repr, DecidableEq

/-- Días hábiles para devolver. Art. 158.1: "Estas devoluciones deberán realizarse
en el término máximo de tres (3) días"; si no lo hace, la superintendencia puede
disponer "que en el término de diez (10) días realice la devolución". Art. 158.3:
de oficio, "dentro del término máximo de treinta (30) días". Los tres días corren
desde que nace el deber de devolver (I-1428). -/
def terminoParaDevolver : OrigenDeLaDevolucion → Nat
  | .reclamo => 3
  | .ordenDeLaSuperintendencia => 10
  | .oficio => 30

/-- Un reclamo nacional sin respuesta: el dinero vuelve en 18 días hábiles como
máximo; uno internacional, en 43. -/
example : terminoParaResponder .nacional + terminoParaDevolver .reclamo = 18 ∧
    terminoParaResponder .internacional + terminoParaDevolver .reclamo = 43 := by decide

/-- Art. 158.1: en caso de disconformidad, el reclamante va a la superintendencia
en "un término de sesenta (60) días contados a partir de dicha respuesta". -/
def puedeAcudirALaSuperintendencia (diasHabilesDesdeLaRespuesta : Nat) : Bool :=
  decide (diasHabilesDesdeLaRespuesta ≤ 60)

/-! ## Art. 158.3: restitución de oficio -/

/-- Art. 158.3: sin respaldos, las entidades "deberán restituir de oficio, y
aunque no exista un reclamo, los cargos o cobros realizados" más los intereses. Lo
que se restituye por una lista de cargos con los días que pasaron desde cada
uno. -/
def restitucionDeOficio (tasaLegalPb : Nat) (cargos : List (Cargo × Nat)) : Nat :=
  ((cargos.filter (fun c => !cargoValido c.1)).map
    (fun c => montoADevolver c.1.monto tasaLegalPb c.2)).sum

/-- Dos cargos de US$ 100, uno sin respaldo hace un año: se devuelve solo ese. -/
example : restitucionDeOficio 800 [(⟨usd 100, true, true⟩, 365), (⟨usd 100, true, false⟩, 365)] =
    usd 108 := by decide

/-- Si todos los cargos tienen respaldo y aceptación, no hay nada que restituir. -/
theorem todo_respaldado_nada_que_restituir (t : Nat) (cs : List (Cargo × Nat))
    (h : ∀ c ∈ cs, cargoValido c.1 = true) : restitucionDeOficio t cs = 0 := by
  have : cs.filter (fun c => !cargoValido c.1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    simp [h c hc]
  simp [restitucionDeOficio, this]

/-- Art. 158.3: la periodicidad de la restitución de oficio "deberá ser al menos
una vez al año". Meses entre dos revisiones. -/
def revisionDeOficioAlDia (mesesDesdeLaUltima : Nat) : Bool := decide (mesesDesdeLaUltima ≤ 12)

/-- Art. 158.3: "El prestador del servicio que no entregaré la autorización expresa
a la entidad financiera estará obligado a devolverle los montos que ésta hubiera
pagado al usuario y/o cliente." -/
def reembolsoDelPrestador (entregoLaAutorizacion : Bool) (pagadoAlCliente : Nat) : Nat :=
  if entregoLaAutorizacion then 0 else pagadoAlCliente

end LeyesEcuador.CodigoMonetario
