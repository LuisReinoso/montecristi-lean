import LeyesEcuador.CodigoMonetario.ComfUsuarios
import LeyesEcuador.CodigoMonetario.ComfSanciones

/-!
# Información, cargos, seguros y contratos con el usuario (Código Orgánico Monetario y Financiero, Arts. 245 a 250, 250.1 y 252)

Autor: Daniel Sánchez

Qué información debe entregar una entidad financiera, qué cargos puede cobrar,
quién asume los pagos hechos con una tarjeta perdida, qué seguro puede contratar
el cliente por su cuenta y qué cláusulas y avisos exige un contrato de adhesión.

Los montos van en centavos de dólar como `Nat`.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Arts. 245 y 246: información obligatoria -/

/-- Art. 245: las entidades "deberán presentar a sus accionistas y socios, según
corresponda, al menos la siguiente información", en diez numerales. El informe de la
calificadora (numeral 6) solo "cuando corresponda". `entregado i` es el numeral
`i + 1`. -/
def informacionAAccionistasCompleta (requiereCalificadora : Bool) (entregado : Fin 10 → Bool) :
    Bool :=
  decide (∀ i, entregado i = true ∨ (i = 5 ∧ requiereCalificadora = false))

/-- Art. 263, numeral 2: es infracción leve "No proporcionar a los accionistas o
socios la información dispuesta en este Código". Gravedad de lo que falta del Art.
245. -/
def gravedadInformacionIncompleta (requiereCalificadora : Bool) (entregado : Fin 10 → Bool) :
    Option Gravedad :=
  if informacionAAccionistasCompleta requiereCalificadora entregado then none else some .leve

/-- Falta solo el informe de la calificadora: importa si la entidad debe tenerlo. -/
example : gravedadInformacionIncompleta false (fun i => i != 5) = none ∧
    gravedadInformacionIncompleta true (fun i => i != 5) = some .leve := by decide

/-- Art. 246: "Para quienes no hayan señalado un correo electrónico, se deberá
remitir un ejemplar del documento físico del contrato del producto o servicio que
comprometan el cargo o cobro en la institución financiera nacional, a la dirección
física señalada por el cliente". Numeral 9: también hay ejemplar físico "cuando la
Institución financiera requiera la firma del usuario". -/
def debeEntregarEjemplarFisico (senaloCorreo pideFirma comprometeCargo : Bool) : Bool :=
  pideFirma || (!senaloCorreo && comprometeCargo)

/-- Art. 246, numeral 10: si se acordó el envío electrónico de los estados de cuenta,
"la certificación bancaria física que se requiera no tendrá costo". Costo que se
puede cobrar, según la tarifa. -/
def costoCertificacionFisica (acordoEnvioElectronico : Bool) (tarifa : Nat) : Nat :=
  if acordoEnvioElectronico then 0 else tarifa

example : debeEntregarEjemplarFisico true false true = false := by decide
example : debeEntregarEjemplarFisico false false true = true := by decide

/-! ## Arts. 247 y 248: cargos -/

/-- Art. 247: los cargos por servicios financieros exigen que "hayan sido aceptadas
de manera previa, voluntaria, inequívoca y expresa"; no se cobran "servicios que no
han sido prestados por la entidad" ni cargos "que no estén autorizados por la Junta
de Política y Regulación Financiera". -/
def cargoFinancieroPermitido (c : Cargo) (prestado autorizadoPorLaJunta : Bool) : Bool :=
  cargoValido c && prestado && autorizadoPorLaJunta

/-- Art. 247: "Cualquier cargo efectuado en contra de esta disposición deberá ser
restituido al usuario y/o cliente juntamente con los intereses que correspondan". Los
intereses son los de la tasa legal, como en el Art. 158.1 (I-1439). -/
def restitucionDelCargo (c : Cargo) (prestado autorizadoPorLaJunta : Bool)
    (tasaLegalPb diasDesdeElCargo : Nat) : Nat :=
  if cargoFinancieroPermitido c prestado autorizadoPorLaJunta then 0
  else montoADevolver c.monto tasaLegalPb diasDesdeElCargo

/-- Que el cliente acepte no salva un cargo que la Junta no autorizó. -/
theorem aceptar_no_suple_la_autorizacion (c : Cargo) (p : Bool) (t d : Nat) :
    restitucionDelCargo c p false t d = montoADevolver c.monto t d := by
  simp [restitucionDelCargo, cargoFinancieroPermitido]

/-- Lo que debe decir la aceptación de un servicio no financiero. -/
structure AceptacionNoFinanciera where
  /-- Art. 248: "los elementos esenciales del servicio no financiero". -/
  servicio : Bool
  /-- Art. 248: "la autorización del cargo o cobro". -/
  autorizacion : Bool
  /-- Art. 248: "su monto y periodicidad". -/
  montoYPeriodicidad : Bool
  /-- Art. 248: "voluntaria, previa, expresa, clara e inequívoca". -/
  previaYExpresa : Bool
  deriving Repr, DecidableEq

/-- Art. 248: se puede cobrar un servicio no financiero a nombre de un tercero "si
cumplen con la regulación que la Junta de Política y Regulación Financiera expida
para el efecto, y únicamente si cuentan con la aceptación" del usuario, que "deberá
referirse al menos a los elementos esenciales". -/
def cargoNoFinancieroPermitido (cumpleRegulacion : Bool) (a : AceptacionNoFinanciera) : Bool :=
  cumpleRegulacion && a.servicio && a.autorizacion && a.montoYPeriodicidad && a.previaYExpresa

/-- Aceptar el servicio sin conocer el monto no autoriza el cobro. -/
example : cargoNoFinancieroPermitido true ⟨true, true, false, true⟩ = false := by decide

/-! ## Art. 249: pérdida de tarjetas y fraude -/

/-- Quién asume un cargo o pago hecho por cuenta de un cliente. -/
inductive QuienAsume where
  | entidad
  | cliente
  deriving Repr, DecidableEq

/-- Art. 249: la entidad suspende los cargos "a partir de la hora en que se notifiquen
dichos eventos"; los que "no hayan tomado en cuenta la notificación de pérdida,
sustracción, robo o hurto, serán asumidos por la entidad". También asume los
"fraudes informáticos causados por la debilidad o defectos en sus sistemas". Los
cargos de clientes "imputables a éstos serán de su propia responsabilidad". Fuera de
esos casos el artículo no dice quién asume (`none`, I-1440). Las horas van en minutos
desde un origen común. -/
def quienAsumeElCargo (cargo : Nat) (notificacion : Option Nat)
    (fraudePorDefectoDelSistema imputableAlCliente : Bool) : Option QuienAsume :=
  let notificado := match notificacion with
    | some n => decide (n ≤ cargo)
    | none => false
  if fraudePorDefectoDelSistema || notificado then some .entidad
  else if imputableAlCliente then some .cliente
  else none

/-- Tras la notificación paga la entidad, sea o no descuidado el cliente. -/
theorem tras_notificar_paga_la_entidad {n c : Nat} (h : n ≤ c) (f i : Bool) :
    quienAsumeElCargo c (some n) f i = some .entidad := by
  simp [quienAsumeElCargo, h]

/-- Un consumo diez minutos antes del aviso, por descuido del cliente. -/
example : quienAsumeElCargo 100 (some 110) false true = some .cliente := by decide

/-! ## Arts. 250 y 250.1: seguros de los créditos -/

/-- Art. 250: si el cliente contrata la póliza por su cuenta, "las condiciones de
cobertura deberán ser iguales o mayores a las alternativas ofrecidas, sin que por este
motivo se pueda cargar costos adicionales". Basta igualar una de las alternativas
(I-1441). -/
def polizaPropiaAceptable (cobertura : Nat) (alternativas : List Nat) : Bool :=
  alternativas.isEmpty || alternativas.any (fun a => decide (a ≤ cobertura))

/-- Art. 250: las entidades "no podrán exigir ni cobrar a sus usuarios y/o clientes por
concepto de seguro de desgravamen ningún otro tipo de seguros complementarios". Primas
que se pueden cobrar con el desgravamen. -/
def primaDeDesgravamenCobrable (desgravamen _complementarios : Nat) : Nat := desgravamen

example : polizaPropiaAceptable 80 [100, 80] = true ∧ polizaPropiaAceptable 70 [100, 80] = false := by
  decide

/-- Art. 250.1: las entidades financieras públicas pueden, "previa aprobación del
directorio, asumir los costos relacionados a los seguros obligatorios para operaciones
de crédito del segmento microcrédito, de hasta diez mil dólares de los Estados Unidos
de América (US$ 10.000) de capital". -/
def bancaPublicaPuedePagarElSeguro (esPublica apruebaElDirectorio esMicrocredito : Bool)
    (capital : Nat) : Bool :=
  esPublica && apruebaElDirectorio && esMicrocredito && decide (capital ≤ usd 10000)

example : bancaPublicaPuedePagarElSeguro true true true (usd 10000) = true := by decide
example : bancaPublicaPuedePagarElSeguro true true true (usd 10001) = false := by decide

/-! ## Art. 252: contratos de adhesión -/

/-- Una cláusula de un contrato de adhesión. -/
structure Clausula where
  identificador : Nat
  /-- Art. 252: contraria a la legislación. -/
  prohibida : Bool
  /-- Art. 252: implica "renuncia o disminución de un derecho del usuario
  financiero". -/
  disminuyeDerechos : Bool
  deriving Repr, DecidableEq

/-- Art. 252: las cláusulas prohibidas y las que disminuyen derechos "serán nulas de
pleno derecho". Cláusulas que valen. -/
def clausulasValidas (cs : List Clausula) : List Clausula :=
  cs.filter (fun c => !c.prohibida && !c.disminuyeDerechos)

/-- La nulidad es de la cláusula: agregar una nula no cambia las demás. -/
theorem clausula_nula_no_cuenta (c : Clausula) (cs : List Clausula)
    (h : c.disminuyeDerechos = true) : clausulasValidas (c :: cs) = clausulasValidas cs := by
  simp [clausulasValidas, h]

/-- Art. 252: la renovación automática "será notificada con quince (15) días de
anticipación a los medios de contacto registrados". -/
def avisoDeRenovacionATiempo (diasDeAnticipacion : Nat) : Bool := decide (15 ≤ diasDeAnticipacion)

/-- Canal por el que se contrata o se termina un servicio. -/
inductive CanalDeAtencion where
  | presencial
  | telefonico
  | digital
  deriving Repr, DecidableEq

/-- Art. 252: "No se podrá obligar al usuario y/o cliente a dar por terminado el
contrato del servicio de manera presencial, o por un canal, proveedor o intermediario,
modalidad y requisitos distintos a los utilizados al momento de contratarlo." La
entidad puede exigir un canal solo si es el de la contratación, y nunca el
presencial. -/
def puedeExigirCanalDeTermino (contratacion exigido : CanalDeAtencion) : Bool :=
  exigido != .presencial && exigido == contratacion

/-- Un servicio contratado por la aplicación se termina por la aplicación. -/
example : puedeExigirCanalDeTermino .digital .telefonico = false ∧
    puedeExigirCanalDeTermino .digital .digital = true := by decide

/-- Nadie puede ser obligado a ir a la oficina, aunque haya contratado ahí. -/
theorem nunca_solo_en_oficina (c : CanalDeAtencion) :
    puedeExigirCanalDeTermino c .presencial = false := rfl

end LeyesEcuador.CodigoMonetario
