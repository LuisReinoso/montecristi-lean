import LeyesEcuador.CodigoCivil.Plazos
import LeyesEcuador.CodigoMonetario.ComfEntidades

/-!
# Servicios financieros y almacenes de depósito (Código Orgánico Monetario y Financiero, Arts. 427, 428, 430, 431, 434 y 443)

Autor: Daniel Sánchez

Las tres entidades de servicios financieros, qué partes del código no les tocan,
los certificados que emite un almacén general de depósito y cuándo puede pedir la
venta de la mercadería, y qué compañías auxiliares necesitan permiso para trabajar
con terceros.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Arts. 427, 428 y 443: entidades de servicios financieros -/

/-- Art. 427: "Las entidades de servicios financieros son los almacenes generales de depósito, las casas de
cambio y las corporaciones de desarrollo de mercado secundario de hipotecas." -/
inductive EntidadDeServiciosFinancieros where
  | almacenGeneralDeDeposito
  | casaDeCambio
  | corporacionDeHipotecas
  deriving Repr, DecidableEq

/-- Partes del título sobre el sistema financiero. -/
inductive ParteDelTitulo where
  | exclusionYTransferencia
  | seguroDeDepositos
  | fondoDeLiquidez
  | demasDisposiciones
  deriving Repr, DecidableEq

/-- Art. 428: "No son aplicables a estas entidades las disposiciones de este Título relativas a exclusión y
transferencia de activos y pasivos, seguro de depósitos y fondo de liquidez". Las demás se aplican según
lo que regule la Junta. -/
def aplicaAServiciosFinancieros : ParteDelTitulo → Bool
  | .demasDisposiciones => true
  | _ => false

/-- Art. 443: las populares y solidarias pueden participar en las "entidades de servicios financieros, con
excepción de las casas de cambio, y en entidades de servicios auxiliares". `none` es una entidad de
servicios auxiliares. -/
def popularPuedeParticipar : Option EntidadDeServiciosFinancieros → Bool
  | some .casaDeCambio => false
  | _ => true

example : popularPuedeParticipar (some .casaDeCambio) = false ∧
    popularPuedeParticipar (some .almacenGeneralDeDeposito) = true ∧
    popularPuedeParticipar none = true := by decide

/-! ## Arts. 430 y 431: almacenes generales de depósito -/

/-- Art. 430: los almacenes expiden certificados de depósito "por un monto de hasta cincuenta veces su
patrimonio". Certificados vigentes y patrimonio. -/
def certificadosDentroDelLimite (certificados patrimonio : Nat) : Bool :=
  decide (certificados ≤ 50 * patrimonio)

example : certificadosDentroDelLimite (usd 50000000) (usd 1000000) = true := by decide
example : certificadosDentroDelLimite (usd 50000001) (usd 1000000) = false := by decide

/-- Quién recibe un certificado de depósito. -/
inductive BeneficiarioDelCertificado where
  | elPropioAlmacen
  | administradorOEmpleado
  | tercero
  deriving Repr, DecidableEq

/-- Art. 430: los almacenes "no podrán expedir certificados de depósito en su propio favor o en el de sus
administradores, funcionarios o empleados", ni se les puede transferir "a favor del almacén que lo expidió
ni de sus administradores, funcionarios o empleados". -/
def puedeRecibirCertificado : BeneficiarioDelCertificado → Bool
  | .tercero => true
  | _ => false

/-- Lo que un juez puede embargar. -/
inductive BienEmbargable where
  | cosaDepositada
  | certificadoDeDeposito
  deriving Repr, DecidableEq

/-- Art. 430: las cosas depositadas, el producto de su venta o la indemnización "no podrán ser objeto de
embargo, secuestro, retención o prohibición de enajenar. Pero el certificado de depósito podrá ser objeto
de tales providencias judiciales." -/
def embargoPermitido : BienEmbargable → Bool
  | .certificadoDeDeposito => true
  | .cosaDepositada => false

/-- Art. 430: las acciones para retirar las mercancías "prescriben en el plazo de cinco años, a partir de la
fecha de expedición del certificado". -/
def retiroPrescrito (expedicion hoy : CodigoCivil.Fecha) : Bool :=
  CodigoCivil.derechoNacidoOExpirado (CodigoCivil.finPlazoAnios expedicion 5) hoy

example : retiroPrescrito ⟨2021, 4, 12⟩ ⟨2026, 4, 12⟩ = false ∧
    retiroPrescrito ⟨2021, 4, 12⟩ ⟨2026, 4, 13⟩ = true := by decide

/-- Art. 431: el almacén puede pedir al juez "la venta al martillo de las mercaderías cuando haya transcurrido
un año desde la fecha del depósito, y no se haya satisfecho el costo de almacenamiento, o cuando las
mercancías estén amenazadas de perecer o destruirse", con "Previo aviso escrito" al depositante "con quince
días de anticipación, por lo menos". -/
def puedePedirVentaAlMartillo (deposito hoy : CodigoCivil.Fecha) (almacenajeImpago enPeligro : Bool)
    (diasDesdeElAviso : Option Nat) : Bool :=
  ((CodigoCivil.derechoNacidoOExpirado (CodigoCivil.finPlazoAnios deposito 1) hoy && almacenajeImpago) ||
      enPeligro) &&
    match diasDesdeElAviso with
    | none => false
    | some d => decide (15 ≤ d)

/-- La mercadería en peligro se puede vender antes del año, pero el aviso sigue siendo necesario. -/
example : puedePedirVentaAlMartillo ⟨2026, 5, 1⟩ ⟨2026, 8, 1⟩ false true (some 15) = true ∧
    puedePedirVentaAlMartillo ⟨2026, 5, 1⟩ ⟨2026, 8, 1⟩ false true none = false := by decide

/-- Art. 431: los almacenes responden por la conservación y restitución, pero "No serán responsables de las
pérdidas, mermas o averías provenientes de fuerza mayor o caso fortuito." Lo que deben por una pérdida. -/
def perdidaACargoDelAlmacen (perdida : Nat) (fuerzaMayor : Bool) : Nat := if fuerzaMayor then 0 else perdida

/-! ## Art. 434: servicios a terceros -/

/-- Art. 434: las auxiliares "que tengan capital de propiedad de entidades del sector financiero" necesitan
autorización para prestar servicios a personas ajenas al sistema; las que "no tienen acciones o
participaciones de propiedad de una entidad financiera privada, no requerirán autorización". Si el capital financiero es
solo público o popular y solidario, no hace falta autorización. -/
def auxiliarPuedeServirATerceros (tieneAccionistaFinancieroPrivado autorizada : Bool) : Bool :=
  !tieneAccionistaFinancieroPrivado || autorizada

example : auxiliarPuedeServirATerceros true false = false ∧
    auxiliarPuedeServirATerceros false false = true := by decide

/-- Art. 434: las auxiliares se constituyen "como sociedades anónimas o compañías limitadas". "Las entidades
del sector financiero privado podrán invertir en compañías de responsabilidad limitada únicamente de
servicios auxiliares." Inversión de un banco en una compañía según su forma y su objeto. -/
def bancoPuedeInvertirPorForma (esCompaniaLimitada esAuxiliar : Bool) : Bool :=
  !esCompaniaLimitada || esAuxiliar

example : bancoPuedeInvertirPorForma true false = false := by decide

end LeyesEcuador.CodigoMonetario
