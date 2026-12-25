import LeyesEcuador.ContratacionPublica.ContratacionProcedimientos

/-!
# Garantías y anticipos (LOSNCP, Arts. 84 a 87 y 89)

Autor: Daniel Sánchez

Cuánto debe garantizar el contratista y cuándo no garantiza nada. La garantía de fiel cumplimiento es el
5 % del contrato; si la oferta fue mucho más baja que el presupuesto referencial, se suma el 20 % de la
diferencia.
-/

namespace LeyesEcuador.ContratacionPublica

/-! ## Art. 84: formas de garantía -/

/-- Garantías que admite la Ley (Art. 84, numerales 1 a 3). -/
inductive FormaDeGarantia where
  /-- Garantía bancaria. -/
  | bancaria (incondicionalIrrevocableYDeCobroInmediato : Bool)
  /-- Póliza de una compañía de seguros. -/
  | poliza (incondicionalIrrevocableYDeCobroInmediato : Bool)
  /-- Certificado de depósito endosado en garantía, con su plazo en días. -/
  | certificadoDeDeposito (endosadoALaEntidad : Bool) (plazoDeVigencia : Nat)
  deriving Repr, DecidableEq

/-- Art. 84: la garantía bancaria es "incondicional, irrevocable y de cobro inmediato"; el certificado de
depósito va endosado "a la orden de la Entidad Contratante y cuyo plazo de vigencia sea mayor al estimado
para la ejecución del contrato." El emisor debe estar establecido en el país; una garantía bancaria del
exterior vale por intermedio de un banco que lo esté. -/
def garantiaAdmisible (g : FormaDeGarantia) (emisorEstablecidoEnElPais : Bool)
    (plazoDeEjecucion : Nat) : Bool :=
  emisorEstablecidoEnElPais &&
    match g with
    | .bancaria c => c
    | .poliza c => c
    | .certificadoDeDeposito e v => e && decide (plazoDeEjecucion < v)

/-- Un certificado que vence el mismo día que el contrato no sirve. -/
example : garantiaAdmisible (.certificadoDeDeposito true 180) true 180 = false ∧
    garantiaAdmisible (.certificadoDeDeposito true 181) true 180 = true := by decide

/-- Art. 84: el banco o la aseguradora que no paga queda inhabilitado "hasta el cumplimiento de su
obligación. En caso de reincidencia será inhabilitada por dos (2) años." -/
inductive InhabilitacionDelGarante where
  | hastaCumplir
  | dosAnios
  deriving Repr, DecidableEq

def inhabilitacionPorNoPagar (incumplimientosPrevios : Nat) : InhabilitacionDelGarante :=
  if incumplimientosPrevios = 0 then .hastaCumplir else .dosAnios

/-! ## Art. 85: fiel cumplimiento -/

/-- Contrato que se va a garantizar. -/
structure ContratoAGarantizar where
  presupuestoReferencial : Centavos
  cuantia : Centavos
  /-- Es de obra, o de un servicio que el Reglamento somete al aumento por oferta baja. -/
  obraOServicioReglamentado : Bool
  compraventaDeInmueble : Bool
  /-- Bienes muebles que se entregan al momento del pago. -/
  mueblesEntregadosAlPago : Bool
  deriving Repr, DecidableEq

/-- Art. 85: "si la oferta económica adjudicada fuese inferior al presupuesto referencial en un porcentaje
igual o superior al diez (10%) por ciento de éste". El 10 % exacto ya cuenta. -/
def ofertaMuyBaja (c : ContratoAGarantizar) : Bool :=
  c.obraOServicioReglamentado &&
    decide (100 * c.cuantia ≤ 90 * c.presupuestoReferencial) &&
    decide (c.cuantia < c.presupuestoReferencial)

/-- Art. 85: no se exige esta garantía "en los contratos de compraventa de bienes inmuebles y de
adquisición de bienes muebles que se entreguen al momento de efectuarse el pago", ni "en los contratos
cuya cuantía sea menor a multiplicar el coeficiente 0,000002 por el Presupuesto Inicial del Estado". La
exención alcanza a toda la garantía, también al aumento por oferta baja (I-2115). -/
def exentoDeFielCumplimiento (c : ContratoAGarantizar) (presupuestoInicial : Centavos) : Bool :=
  c.compraventaDeInmueble || c.mueblesEntregadosAlPago || bajoElCoeficiente 2 c.cuantia presupuestoInicial

/-- Art. 85: garantía "por un monto equivalente al cinco (5%) por ciento del valor de aquel", que con
oferta muy baja "deberá incrementarse en un monto equivalente al veinte (20%) por ciento de la diferencia
entre el presupuesto referencial y la cuantía del contrato." -/
def garantiaDeFielCumplimiento (c : ContratoAGarantizar) (presupuestoInicial : Centavos) : Centavos :=
  if exentoDeFielCumplimiento c presupuestoInicial then 0
  else porcentaje 5 c.cuantia +
    (if ofertaMuyBaja c then porcentaje 20 (c.presupuestoReferencial - c.cuantia) else 0)

/-- Obra de US$ 1 000 000 con un presupuesto inicial del Estado de US$ 40 000 millones. Ofertar US$ 900 000
exige garantizar US$ 65 000; ofertar cien dólares más, US$ 45 005. -/
example : garantiaDeFielCumplimiento ⟨usd 1000000, usd 900000, true, false, false⟩ (usd 40000000000)
      = usd 65000 ∧
    garantiaDeFielCumplimiento ⟨usd 1000000, usd 900100, true, false, false⟩ (usd 40000000000)
      = usd 45005 := by decide

/-- Una obra por debajo del umbral no garantiza el fiel cumplimiento, aunque la oferta sea muy baja. -/
example : garantiaDeFielCumplimiento ⟨usd 100000, usd 79999, true, false, false⟩ (usd 40000000000) = 0 ∧
    garantiaDeFielCumplimiento ⟨usd 100000, usd 80000, true, false, false⟩ (usd 40000000000)
      = usd 8000 := by decide

/-- Quien garantiza algo garantiza al menos el 5 % del contrato. -/
theorem garantia_al_menos_cinco (c : ContratoAGarantizar) (pie : Centavos)
    (h : exentoDeFielCumplimiento c pie = false) :
    porcentaje 5 c.cuantia ≤ garantiaDeFielCumplimiento c pie := by
  simp only [garantiaDeFielCumplimiento, h, Bool.false_eq_true, ↓reduceIte]
  exact Nat.le_add_right _ _

/-- Dentro de las ofertas muy bajas, bajar más el precio nunca reduce la garantía: por cada dólar menos
baja cinco centavos por un lado y sube veinte por el otro. Se prueba sin el redondeo al centavo, en
centésimas de centavo. -/
theorem bajar_el_precio_encarece_la_garantia (pr q q' : Nat) (h : q' ≤ q) (hq : q ≤ pr) :
    5 * q + 20 * (pr - q) ≤ 5 * q' + 20 * (pr - q') := by omega

/-! ## Art. 86: anticipo -/

/-- Art. 86: el contratista "para recibir el anticipo deberá rendir previamente garantías por igual valor
del anticipo, que se reducirán en la proporción que determine el Reglamento." Quien renuncia al anticipo
"no deberá rendir la garantía correspondiente." Garantía por la parte que falta amortizar. -/
def garantiaPorAnticipo (anticipo amortizado : Centavos) (renuncia : Bool) : Centavos :=
  if renuncia then 0 else anticipo - amortizado

/-- Al inicio la garantía cubre todo el anticipo y al final no queda nada por garantizar. -/
theorem garantia_del_anticipo_extremos (a : Centavos) :
    garantiaPorAnticipo a 0 false = a ∧ garantiaPorAnticipo a a false = 0 := by
  simp [garantiaPorAnticipo]

/-- Art. 86: en los contratos de tracto sucesivo el anticipo se amortiza en cada planilla, "descontando de
ellas, el porcentaje de anticipo contractual que haya sido entregado." Descuento de una planilla. -/
def descuentoDeLaPlanilla (porcentajeDeAnticipo : Nat) (planilla : Centavos) : Centavos :=
  porcentaje porcentajeDeAnticipo planilla

/-- Lo descontado en las planillas nunca pasa del anticipo cuando las planillas suman el contrato. El
redondeo puede dejar centavos sin amortizar. -/
theorem planillas_no_descuentan_de_mas (p : Nat) (planillas : List Centavos) :
    (planillas.map (descuentoDeLaPlanilla p)).sum ≤ porcentaje p planillas.sum := by
  induction planillas with
  | nil => simp [porcentaje]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Nat.le_trans (Nat.add_le_add_left ih _) ?_
    simp only [descuentoDeLaPlanilla, porcentaje, Nat.add_mul]
    exact div_add_div_le _ _ _

/-- Art. 86: "Las cartas de crédito no se considerarán anticipo si su pago está condicionado a la entrega -
recepción de los bienes u obras materia del contrato." -/
def cartaDeCreditoEsAnticipo (pagoCondicionadoALaEntrega : Bool) : Bool := !pagoCondicionadoALaEntrega

/-! ## Art. 87: garantía técnica -/

/-- Art. 87: si no se presenta la garantía técnica del fabricante o distribuidor, "el contratista entregará
una de las previstas en esta Ley, por igual valor del bien a suministrarse". Monto de la garantía
sustituta. -/
def garantiaSustitutaDeLaTecnica (presentoGarantiaTecnica : Bool) (valorDelBien : Centavos) : Centavos :=
  if presentoGarantiaTecnica then 0 else valorDelBien

/-- En una compra de equipos, no traer la garantía del fabricante cuesta veinte veces la garantía de fiel
cumplimiento del 5 %. -/
example : garantiaSustitutaDeLaTecnica false (usd 100000) = 20 * porcentaje 5 (usd 100000) := by decide

/-! ## Art. 89: devolución -/

inductive ClaseDeGarantia where
  | buenUsoDelAnticipo
  | fielCumplimiento
  | tecnica
  deriving Repr, DecidableEq

/-- Avance del contrato que mira la devolución (Art. 89). -/
structure AvanceDelContrato where
  anticipoAmortizado : Bool
  recepcionDefinitivaRealOPresunta : Bool
  vencioLaGarantiaTecnica : Bool
  deriving Repr, DecidableEq

/-- Art. 89: "La garantía de fiel cumplimiento se mantendrá vigente hasta la recepción definitiva, real o
presunta." La del anticipo "se reducirá en la proporción que se vaya amortizando" y la técnica "subsistirá
luego de cumplida la obligación principal". -/
def puedeDevolverse (g : ClaseDeGarantia) (a : AvanceDelContrato) : Bool :=
  match g with
  | .buenUsoDelAnticipo => a.anticipoAmortizado
  | .fielCumplimiento => a.recepcionDefinitivaRealOPresunta
  | .tecnica => a.vencioLaGarantiaTecnica

/-- La recepción definitiva libera la garantía de fiel cumplimiento y no la técnica. -/
example : puedeDevolverse .fielCumplimiento ⟨true, true, false⟩ = true ∧
    puedeDevolverse .tecnica ⟨true, true, false⟩ = false := by decide

end LeyesEcuador.ContratacionPublica
