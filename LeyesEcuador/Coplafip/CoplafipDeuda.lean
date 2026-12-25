import LeyesEcuador.Constitucion.FinanzasPublicas

/-!
# Endeudamiento público (COPLAFIP, Arts. 123, 126, 128 a 131, 133 y 137)

Autor: Daniel Sánchez

Qué operaciones son endeudamiento público, para qué se puede usar, qué está
prohibido y hasta qué monto se pagan obligaciones con títulos.

El destino de la deuda es el del Art. 290 de la Constitución, la excepción para
gasto permanente es la del Art. 286 y la renuncia a la reclamación diplomática
es la del Art. 307.
-/

namespace LeyesEcuador.Coplafip

open Constitucion

/-! ## Art. 123: qué es endeudamiento público -/

/-- Operaciones que el Art. 123 incluye o excluye. `garantia` dice si requiere garantía
soberana. -/
inductive Operacion where
  | mutuo
  /-- Bonos y otros títulos valores, también las notas del tesoro, con su plazo en días. -/
  | tituloValor (plazoEnDias : Nat)
  | novacionOConsolidacion
  /-- Obligación no pagada y registrada de un presupuesto clausurado. -/
  | noPagadaDePresupuestoClausurado
  | deudaConLaSeguridadSocial
  /-- Convenio de pago; `extingue` si al entrar en vigencia extingue la obligación o traspasa
  la propiedad. -/
  | convenioDePago (extingue : Bool)
  | derechoContractualOrdinario (garantia : Bool)
  /-- Obligación pendiente que se paga en el mismo ejercicio de su devengo. -/
  | pagadaEnElMismoEjercicio
  | creditoDeProveedorAEmpresaPublica (garantia : Bool)
  | liquidezDeBancaPublica (garantia : Bool)
  | lineaContingenteDelBancoCentral
  deriving Repr, DecidableEq

/-- Art. 123: "Además constituyen endeudamiento público, las obligaciones no pagadas y registradas
de los presupuestos clausurados, así como las deudas contraídas con las entidades de la
Seguridad Social". Se excluyen "Los convenios de pago que contemplen o no costos, cuya entrada en
vigencia no provoca de forma inmediata una extinción de las obligaciones ni traspaso de
propiedad"; los "Derechos contractuales originados o vinculados a operaciones ordinarias que no
requieran garantía soberana"; "Las obligaciones pendientes de pago que sean canceladas en el
mismo ejercicio fiscal de su devengo"; y "Líneas contingentes contratadas por el Banco Central
del Ecuador para atender necesidades de liquidez."
Art. 123, numeral 4: "Cualquier título valor o nota del tesoro con un plazo de menos de trescientos
sesenta (360) días; superado ese plazo, todo título valor constituye parte del endeudamiento
público." A los 360 días exactos ya es endeudamiento (I-1710).
Art. 123, numerales 5 y 6: en las empresas públicas y en la banca pública la exclusión vale si "no
requieran garantía soberana". -/
def esEndeudamientoPublico : Operacion → Bool
  | .mutuo | .novacionOConsolidacion | .noPagadaDePresupuestoClausurado
  | .deudaConLaSeguridadSocial => true
  | .tituloValor plazo => decide (360 ≤ plazo)
  | .convenioDePago extingue => extingue
  | .derechoContractualOrdinario g | .creditoDeProveedorAEmpresaPublica g
  | .liquidezDeBancaPublica g => g
  | .pagadaEnElMismoEjercicio | .lineaContingenteDelBancoCentral => false

example : esEndeudamientoPublico (.tituloValor 359) = false := by decide
example : esEndeudamientoPublico (.tituloValor 360) = true := by decide

/-- La misma obligación impaga cambia de naturaleza el 31 de diciembre: pagada en el año no es
deuda pública; pendiente al clausurar el presupuesto, sí. -/
theorem clausura_convierte_en_deuda :
    esEndeudamientoPublico .pagadaEnElMismoEjercicio = false ∧
      esEndeudamientoPublico .noPagadaDePresupuestoClausurado = true := ⟨rfl, rfl⟩

/-- La garantía soberana trae a la deuda pública las tres operaciones que la exceptúan. -/
theorem garantia_soberana_es_deuda :
    [Operacion.derechoContractualOrdinario true, .creditoDeProveedorAEmpresaPublica true,
      .liquidezDeBancaPublica true].all esEndeudamientoPublico = true := by decide

/-- Art. 123: "Un pasivo contingente solo se constituirá en deuda pública, en el monto
correspondiente a la parte de la obligación que fuera exigible." -/
def deudaPorContingente (montoGarantizado montoExigible : Nat) : Nat :=
  min montoGarantizado montoExigible

/-- Una garantía que nadie ha cobrado no suma deuda. -/
theorem contingente_no_exigible (g : Nat) : deudaPorContingente g 0 = 0 := Nat.min_zero g

/-! ## Arts. 126 y 129: destino -/

inductive DestinoDelCredito where
  /-- Programa o proyecto de inversión, clasificado como en el Art. 290. -/
  | programaOProyecto (d : DestinoDeuda)
  /-- Refinanciar deuda; `mejoresCondiciones` si son más beneficiosas para el país. -/
  | refinanciamiento (mejoresCondiciones : Bool)
  /-- Gasto permanente; con el sector y la calificación presidencial. -/
  | gastoPermanente (saludEducacionOJusticia calificadoPorLaPresidencia : Bool)
  deriving Repr, DecidableEq

/-- Art. 126: el endeudamiento es "exclusivamente para financiar" programas, proyectos de inversión
"para infraestructura" o "que tengan capacidad financiera de pago", y "Refinanciamiento de deuda
pública externa o renegociación de deuda pública interna en condiciones más beneficiosas para el
país." Los programas cumplen las mismas condiciones que los proyectos (I-1711).
Art. 126: "Se prohíbe el endeudamiento para gasto permanente. Con excepción de los que prevé la
Constitución de la República, para salud, educación y justicia; previa calificación de la
situación excepcional, realizada por la Presidenta o el Presidente de la República." -/
def destinoDelCreditoPermitido : DestinoDelCredito → Bool
  | .programaOProyecto d => destinoPermitido d
  | .refinanciamiento mejor => mejor
  | .gastoPermanente sector calificado => sector && calificado

/-- Para programas y proyectos es la regla del Art. 290, numeral 3, de la Constitución. -/
theorem destino_conforme_290 (d : DestinoDeuda) :
    destinoDelCreditoPermitido (.programaOProyecto d) = destinoPermitido d := rfl

/-- Art. 129: "Igualmente, se prohíbe cubrir con recursos originados en el endeudamiento público,
los gastos de carácter permanente, exceptuando las disposiciones constitucionales." Fuera de
salud, educación y justicia, ni la calificación presidencial lo permite. -/
theorem deuda_no_cubre_gasto_permanente (c : Bool) :
    destinoDelCreditoPermitido (.gastoPermanente false c) = false := rfl

/-- Art. 129: "Se prohíbe a todas las entidades del sector público, excepto a la banca pública y las
entidades públicas crediticias la realización de operaciones de crédito a favor de personas
naturales o jurídicas de derecho privado, salvo anticipos. Cualquiera excepción a esta norma,
solo se la podrá realizar previa autorización del Comité de Deuda y Financiamiento y del
Presidente o Presidenta de la República por decreto ejecutivo." -/
def puedePrestarAPrivados (entidadCrediticia esAnticipo autorizaElComite decretoEjecutivo : Bool) :
    Bool :=
  entidadCrediticia || esAnticipo || (autorizaElComite && decretoEjecutivo)

/-- Un ministerio con autorización del Comité y sin decreto no puede prestar. -/
example : puedePrestarAPrivados false false true false = false := by decide

/-! ## Pago con títulos (innumerado tras el Art. 127) -/

/-- `innumerado-tras-127-1`: los saldos del Gobierno Central "previa petición y aceptación de las
partes, podrán ser pagados con títulos de deuda pública y certificados de tesorería", y "Este
mecanismo de pago podrá utilizarse hasta por un monto máximo equivalente al tres por ciento (3%)
del Producto Interno Bruto (PIB)." -/
def pagoConTitulosPermitido (yaPagado nuevo pib : Nat) (acuerdoDeLasPartes : Bool) : Bool :=
  acuerdoDeLasPartes && decide ((yaPagado + nuevo) * 100 ≤ pib * 3)

example : pagoConTitulosPermitido 2900 100 100000 true = true := by decide
example : pagoConTitulosPermitido 2900 101 100000 true = false := by decide

/-- `innumerado-tras-127-1`: las entidades públicas negocian los títulos "a valor de mercado, aún si
su valor de mercado se ubique por encima o por debajo de valor par. No se podrán negociar estos
títulos por debajo del valor de mercado." -/
def precioDeVentaPermitido (precio valorDeMercado : Nat) : Bool := decide (valorDeMercado ≤ precio)

/-- Vender a 90 un título de valor par 100 que en el mercado vale 88 es válido. -/
example : precioDeVentaPermitido 90 88 = true := by decide

/-! ## Arts. 128, 130, 131, 133 y 137 -/

/-- Art. 128: "Todo contrato o convenio de deuda pública, celebrado por extranjeros domiciliados o no
en el país", "lleva implícito la condición de renuncia a toda reclamación por vía diplomática,
aunque se suscriban fuera del territorio ecuatoriano." -/
def contratoDeDeudaRenunciaAReclamar (conExtranjero : Bool) (_suscritoFuera : Bool) : Bool :=
  conExtranjero

/-- Es la regla del Art. 307 de la Constitución; un contrato de deuda no es del servicio
diplomático. -/
theorem renuncia_conforme_307 (e f : Bool) :
    contratoDeDeudaRenunciaAReclamar e f = renunciaReclamacionDiplomatica e false := by
  cases e <;> rfl

/-- Art. 130: "Ningún contrato u operación de endeudamiento público comprometerá rentas, activos o
bienes, de carácter específico del sector público." Se exceptúan "los proyectos que tienen
capacidad financiera de pago", sobre los flujos y activos que generen, y las estructuras "que
permitan al Estado obtener recursos usando sus activos con los sustentos adecuados." -/
def puedeComprometerRentas (soloFlujosDelProyecto proyectoConCapacidadDePago
    estructuraSustentadaConActivos : Bool) : Bool :=
  (proyectoConCapacidadDePago && soloFlujosDelProyecto) || estructuraSustentadaConActivos

/-- Un proyecto con capacidad de pago no puede dar en garantía rentas ajenas al proyecto. -/
example : puedeComprometerRentas false true false = false := by decide

/-- `innumerado-tras-130-1`: los pagos de la deuda "con entidades del Sector Financiero Público"
"estarán respaldados por la pignoración de rentas de la totalidad de ingresos de la entidad
deudora en el Banco Central del Ecuador". Ingresos que quedan pignorados. -/
def ingresosPignorados (acreedorFinancieroPublico : Bool) (ingresosTotales : Nat) : Nat :=
  if acreedorFinancieroPublico then ingresosTotales else 0

/-- Art. 131: "En ningún caso las entidades del sector público entregarán certificados, bonos y otros
títulos de deuda pública en pago de obligaciones por remuneración al trabajo, que no provengan de
dictámenes judiciales o las establecidas por ley." Para las demás obligaciones, "por acuerdo de
las partes." -/
def puedePagarseConTitulos (esRemuneracion dictamenJudicialOLey acuerdoDeLasPartes : Bool) : Bool :=
  if esRemuneracion then dictamenJudicialOLey else acuerdoDeLasPartes

/-- El trabajador no puede aceptar bonos en lugar de su sueldo. -/
theorem sueldo_no_se_paga_con_bonos (acuerdo : Bool) :
    puedePagarseConTitulos true false acuerdo = false := rfl

/-- Art. 133: el crédito para una empresa pública o entidad financiera pública requiere "programas y
proyectos de inversión en infraestructura o con capacidad de pago, calificados como prioritarios
por el Ente rector de la planificación nacional". -/
def creditoParaEmpresaPublicaProcede (d : DestinoDeuda) (prioritario : Bool) : Bool :=
  destinoPermitido d && prioritario

example : creditoParaEmpresaPublicaProcede .infraestructura false = false := by decide

/-- Art. 137: los contratos que "sin ser de deuda pública, fueren indispensables para coadyuvar a los
señalados propósitos", "estarán exceptuados del trámite previsto por la Ley Orgánica del Sistema
Nacional de Contratación Pública". -/
def exentoDeContratacionPublica (esDeDeuda indispensableParaLaOperacion : Bool) : Bool :=
  !esDeDeuda && indispensableParaLaOperacion

/-- Art. 137: la información declarada secreta conserva ese carácter "hasta que se proporcione la
información previa a la subasta o transacción respectiva en el mercado de valores en el caso de
colocación y recompra, o hasta que culmine la operación respectiva. Inmediatamente después, toda la
información será publicada." -/
def informacionReservada (declaradaSecreta esColocacionORecompra informacionPreviaEntregada
    operacionCulminada : Bool) : Bool :=
  declaradaSecreta && !operacionCulminada && !(esColocacionORecompra && informacionPreviaEntregada)

/-- Terminada la operación no queda nada reservado. -/
theorem reserva_termina (d e i : Bool) : informacionReservada d e i true = false := by
  simp [informacionReservada]

end LeyesEcuador.Coplafip
