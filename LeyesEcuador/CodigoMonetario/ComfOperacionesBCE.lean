import LeyesEcuador.CodigoMonetario.ComfSanciones

/-!
# Cuentas, liquidez y pagos en el Banco Central (Código Orgánico Monetario y Financiero, Arts. 36.2, 38, 40, 41, 43, 96, 100, 106, 114, 120, 121, 122, 126, 127 y 162.5)

Autor: Daniel Sánchez

Quién puede tener cuenta en el Banco Central, qué aprobación pide cada crédito
que contrata, dónde se guarda y se invierte el dinero público, qué liquidez se
mantiene en el país, qué valores emite el Banco Central y por qué un pago ya
aceptado no se puede deshacer.

Los montos van en centavos de dólar y los porcentajes en puntos básicos.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Art. 36.2: cuentas corrientes en el Banco Central -/

/-- Quien pide una cuenta corriente en el Banco Central. -/
inductive SolicitanteDeCuenta where
  /-- Numeral 1. -/
  | entidadFinancieraNacional
  | entidadPublica
  /-- Numeral 2: bancos extranjeros o centrales y organismos internacionales. -/
  | entidadExtranjeraOInternacional
  /-- Numeral 3: participante del mercado de valores que no es emisor. -/
  | participanteDelMercadoDeValores
  | emisorDeValores
  | personaNatural
  deriving Repr, DecidableEq

/-- Art. 36.2: el Banco Central puede abrir cuentas para "Entidades financieras
nacionales y entidades del sector público", para bancos extranjeros y organismos
internacionales, y para "Entidades participantes del Mercado de Valores, excepto
emisores". "El Banco Central del Ecuador no abrirá cuentas corrientes para
personas naturales." -/
def puedeTenerCuentaEnBCE : SolicitanteDeCuenta → Bool
  | .entidadFinancieraNacional | .entidadPublica | .entidadExtranjeraOInternacional
  | .participanteDelMercadoDeValores => true
  | .emisorDeValores | .personaNatural => false

example : puedeTenerCuentaEnBCE .personaNatural = false := by decide

/-! ## Art. 38: créditos externos y líneas contingentes -/

/-- Financiamiento que contrata el Banco Central. -/
inductive FinanciamientoDelBCE where
  /-- Crédito externo "a nombre del Estado ecuatoriano". -/
  | creditoExternoDelEstado
  /-- Línea contingente de liquidez "por cuenta propia". -/
  | lineaContingentePropia
  deriving Repr, DecidableEq

/-- Art. 38: el crédito externo se contrata "con la aprobación del Comité de
Deuda y Financiamiento". Las líneas contingentes propias "no serán consideradas
como endeudamiento público y no requerirán aprobación del Comité de Deuda y
Financiamiento", pero "deberán contar con la aprobación previa de la Junta". -/
def aprobacionSuficiente (f : FinanciamientoDelBCE) (comiteDeDeuda junta : Bool) : Bool :=
  match f with
  | .creditoExternoDelEstado => comiteDeDeuda
  | .lineaContingentePropia => junta

def esDeudaPublica : FinanciamientoDelBCE → Bool
  | .creditoExternoDelEstado => true
  | .lineaContingentePropia => false

/-- Lo que es deuda pública necesita al Comité; lo que no lo es, a la Junta. -/
theorem comite_solo_para_deuda_publica (f : FinanciamientoDelBCE) (c j : Bool) :
    aprobacionSuficiente f c j = if esDeudaPublica f then c else j := by
  cases f <;> rfl

/-! ## Arts. 40, 41 y 43: recursos públicos -/

/-- Cuenta que una entidad financiera abre a nombre de una institución
pública. -/
inductive CuentaPublica where
  | recolectora
  | otra
  deriving Repr, DecidableEq

/-- Art. 40: las entidades recaudan "a través de cuentas recolectoras a nombre de
las entidades públicas no financieras". No pueden abrirles "otro tipo de
cuentas, salvo que cuenten con la autorización otorgada por la Junta de Política
y Regulación Monetaria, previo informe favorable del ente rector de las Finanzas
públicas". -/
def cuentaPublicaPermitida (c : CuentaPublica) (autorizaLaJunta informeDeFinanzas : Bool) : Bool :=
  match c with
  | .recolectora => true
  | .otra => autorizaLaJunta && informeDeFinanzas

/-- Entidad pública no financiera que quiere invertir. -/
inductive InversionistaPublico where
  | enteRectorDeFinanzas
  | seguridadSocial
  | gobiernoAutonomoDescentralizado
  | cosede
  | otraEntidadPublica
  deriving Repr, DecidableEq

/-- Art. 41: "Con excepción del ente rector de las finanzas públicas, las
entidades de seguridad social, los Gobiernos Autónomos Descentralizados, y la
Corporación del Seguro de Depósitos, Fondo de Liquidez y Fondo de Seguros
Privados, las entidades del sector público no financiero no podrán realizar
inversiones financieras, salvo autorización expresa del ente rector de las
finanzas públicas." -/
def puedeInvertir (e : InversionistaPublico) (autorizaFinanzas : Bool) : Bool :=
  match e with
  | .otraEntidadPublica => autorizaFinanzas
  | _ => true

/-- Un municipio invierte sin permiso; un ministerio lo necesita. -/
example : puedeInvertir .gobiernoAutonomoDescentralizado false = true := by decide
example : puedeInvertir .otraEntidadPublica false = false := by decide

/-- Deberes frente al Banco Central cuyo incumplimiento el código califica. -/
inductive DeberConElBCE where
  /-- Art. 40: depósitos del sector público. -/
  | depositosPublicos
  /-- Art. 41: operaciones financieras del sector público. -/
  | operacionesPublicas
  /-- Art. 43: información sobre negociación de divisas. -/
  | informacionDeDivisas
  deriving Repr, DecidableEq

/-- Arts. 40 y 41: "El Banco Central del Ecuador sancionará la inobservancia o
falta de cumplimiento a las disposiciones de este artículo como infracción muy
grave." Art. 43: "El Banco Central del Ecuador sancionará el incumplimiento de
esta disposición como infracción muy grave de acuerdo con este Código." -/
def gravedadDelIncumplimiento : DeberConElBCE → Gravedad
  | .depositosPublicos | .operacionesPublicas | .informacionDeDivisas => .muyGrave

/-! ## Art. 114: concurso de infracciones -/

/-- Art. 114: "Si un mismo hecho fuere constitutivo de dos o más infracciones
administrativas, se tomará en consideración la más grave. Si las dos infracciones
son igualmente graves, se tomará en consideración la que conlleve una sanción de
mayor valor pecuniario." -/
def masGrave114 : Gravedad × Nat → Gravedad × Nat → Gravedad × Nat := masGrave

/-- Es la misma regla del Art. 265. -/
theorem concurso_114_como_265 (a b : Gravedad × Nat) : masGrave114 a b = masGrave a b := rfl

/-! ## Art. 96: remesas -/

/-- De dónde sale el dinero de una remesa hacia el Ecuador. -/
inductive CargoDeRemesa where
  | ordinario
  | activosExternosDeLaEntidad
  deriving Repr, DecidableEq

/-- Art. 96: "Cuando la demanda por especie monetaria, que las entidades del
sistema financiero nacional hacen al Banco Central del Ecuador, supere las metas
establecidas por la Junta", las remesas "se realizarán con cargo a los activos
externos líquidos que las instituciones financieras tengan en el exterior". -/
def cargoDeRemesa (demanda metaDeLaJunta : Nat) : CargoDeRemesa :=
  if metaDeLaJunta < demanda then .activosExternosDeLaEntidad else .ordinario

example : cargoDeRemesa 100 100 = .ordinario := by decide
example : cargoDeRemesa 101 100 = .activosExternosDeLaEntidad := by decide

/-! ## Art. 100: obligaciones en otra divisa -/

/-- Pago de una obligación pactada en divisas. -/
inductive PagoEnDivisa where
  | divisaAcordada (monto : Nat)
  | dolares (centavos : Nat)
  deriving Repr, DecidableEq

/-- Art. 100: "se cumplirá la obligación entregando la divisa acordada o la
moneda determinada en el artículo 94, al cambio vigente en el lugar y fecha del
vencimiento de la obligación". `cambio` son centavos de dólar por cada mil
unidades menores de la divisa, a la fecha del vencimiento. -/
def cumpleObligacionEnDivisa (deuda cambio : Nat) : PagoEnDivisa → Bool
  | .divisaAcordada m => decide (deuda ≤ m)
  | .dolares c => decide (deuda * cambio / 1000 ≤ c)

/-- 1.000,00 euros a 1,10 dólares: basta pagar 1.000 euros o US$ 1.100. -/
example : cumpleObligacionEnDivisa 100000 1100 (.divisaAcordada 100000) = true := by decide
example : cumpleObligacionEnDivisa 100000 1100 (.dolares (usd 1100)) = true := by decide
example : cumpleObligacionEnDivisa 100000 1100 (.dolares (usd 1000)) = false := by decide

/-! ## Art. 106: irrevocabilidad de los pagos -/

/-- Art. 106: "Ninguna providencia judicial, decisión arbitral, acto
administrativo, medida cautelar ni embargo podrá suspender, revocar o dejar sin
efecto un pago previamente ordenado por el participante y aceptado por el
administrador del sistema. Estas medidas solo regirán a futuro y surtirán efecto
a partir de la notificación". Los momentos van en un mismo contador; `aceptado`
es `none` si el administrador todavía no acepta. -/
def medidaAlcanzaAlPago (notificacion : Nat) (aceptado : Option Nat) : Bool :=
  match aceptado with
  | none => true
  | some t => decide (notificacion ≤ t)

/-- Un pago aceptado antes de la notificación no se toca. -/
theorem pago_aceptado_irrevocable {n t : Nat} (h : t < n) :
    medidaAlcanzaAlPago n (some t) = false := by
  simp only [medidaAlcanzaAlPago, decide_eq_false_iff_not]
  omega

/-! ## Arts. 120 a 122: liquidez de las entidades -/

/-- Art. 120: las entidades "están obligadas a mantener en el país la proporción
de la liquidez total que determine la Junta". Lo que falta para la proporción,
que es la base de la multa del Art. 123. -/
def deficienciaDeLiquidez (liquidezTotal enElPais proporcionPb : Nat) : Nat :=
  liquidezTotal * proporcionPb / 10000 - enElPais

/-- Si la proporción se cumple, el Art. 123 no impone multa. -/
theorem sin_deficiencia_sin_multa {l p q : Nat} (h : l * q / 10000 ≤ p) (t : Nat) :
    multaDeficienciaLiquidez t (deficienciaDeLiquidez l p q) = 0 := by
  have : deficienciaDeLiquidez l p q = 0 := by
    simp only [deficienciaDeLiquidez]
    omega
  simp [this, multaDeficienciaLiquidez]

/-- Con una proporción del 60 %, una entidad con US$ 100 millones líquidos y 55
en el país tiene una deficiencia de US$ 5 millones. -/
example : deficienciaDeLiquidez (usd 100000000) (usd 55000000) 6000 = usd 5000000 := by decide

/-- Art. 121: las entidades mantienen reservas de liquidez en el Banco Central
según la Junta. "Se exceptúa de esta obligación a las sociedades especializadas
en depósitos y pagos electrónicos". Reserva requerida, con la proporción que fija
la Junta. -/
def reservaDeLiquidezRequerida (esSEDPES : Bool) (base proporcionPb : Nat) : Nat :=
  if esSEDPES then 0 else base * proporcionPb / 10000

/-- Arts. 121 y 162.5: "La totalidad de los recursos de los clientes de las SEDPES
deberán mantenerse depositados en cuentas en el Banco Central del Ecuador o en
cuentas de entidades financieras que mantengan encaje en el Banco Central del
Ecuador". -/
def recursosSEDPESCubiertos (deClientes enBCE enEntidadesConEncaje : Nat) : Bool :=
  decide (deClientes ≤ enBCE + enEntidadesConEncaje)

/-- La SEDPES no hace reserva parcial porque guarda todo: si cubre los recursos,
cubre cualquier proporción de ellos. -/
theorem sedpes_cubre_cualquier_reserva {c b e p : Nat} (hp : p ≤ 10000)
    (h : recursosSEDPESCubiertos c b e = true) :
    reservaDeLiquidezRequerida false c p ≤ b + e := by
  have h' : c ≤ b + e := of_decide_eq_true h
  have hd : c * p / 10000 ≤ c := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm 10000]
    exact Nat.mul_le_mul_left c hp
  simp only [reservaDeLiquidezRequerida, Bool.false_eq_true, ↓reduceIte]
  omega

/-- Art. 122: el Banco Central "no reconocerá remuneración alguna sobre la porción
de la reserva de liquidez depositada en las cuentas corrientes". La Junta "podrá
determinar la remuneración sobre el exceso de depósitos mantenidos por concepto
de reservas". Remuneración con la tasa que fije la Junta (cero si no la fija). -/
def remuneracionDeReservas (requerida depositada tasaPb : Nat) : Nat :=
  (depositada - requerida) * tasaPb / 10000

/-- Quien solo deposita lo requerido no gana nada. -/
theorem reserva_requerida_sin_remuneracion {r d : Nat} (h : d ≤ r) (t : Nat) :
    remuneracionDeReservas r d t = 0 := by
  simp [remuneracionDeReservas, Nat.sub_eq_zero_of_le h]

/-! ## Arts. 126 y 127: valores del Banco Central y mercado abierto -/

/-- Art. 126: el Banco Central "podrá emitir valores, a corto plazo menores a 360
días, denominados Títulos del Banco Central (TBC)". -/
def plazoTBCValido (dias : Nat) : Bool := decide (0 < dias) && decide (dias < 360)

example : plazoTBCValido 359 = true ∧ plazoTBCValido 360 = false := by decide

/-- Forma de una operación con entidades del sistema financiero. -/
inductive OperacionDeMercadoAbierto where
  | reporto
  | compraDefinitiva
  | prestamo
  deriving Repr, DecidableEq

/-- Art. 127: las operaciones de mercado abierto se hacen "únicamente a través de
operaciones de reporto o compra definitiva de valores emitidos por el Banco
Central del Ecuador". -/
def mercadoAbiertoPermitido (o : OperacionDeMercadoAbierto) (valorEmitidoPorBCE : Bool) : Bool :=
  match o with
  | .reporto | .compraDefinitiva => valorEmitidoPorBCE
  | .prestamo => false

/-- Ninguna operación de mercado abierto se hace con valores que no emitió el
Banco Central, como los del Estado (Art. 56). -/
theorem mercado_abierto_solo_valores_propios (o : OperacionDeMercadoAbierto) :
    mercadoAbiertoPermitido o false = false := by
  cases o <;> rfl

end LeyesEcuador.CodigoMonetario
