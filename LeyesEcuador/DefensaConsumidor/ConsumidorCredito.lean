import LeyesEcuador.DefensaConsumidor.ConsumidorServiciosPublicos

/-!
# Crédito, cobranza y pagos con tarjeta (Ley Orgánica de Defensa del Consumidor, Arts. 47, 48, 50 y 55)

Autor: Daniel Sánchez

Lo que se informa antes de vender a crédito, el interés calculado solo sobre
el saldo de capital impago, los cargos de cobranza extrajudicial (Art. 47,
reformado en 2014 y 2022), el pago anticipado (Art. 48), el precio con tarjeta
(Art. 50) y la prohibición de redondear tiempos para cobrar intereses
(Art. 55, numeral 8).

El interés de cada período es el saldo de capital por la tasa del período,
en puntos básicos, redondeado hacia abajo; los abonos a capital reducen el
saldo (I-1311). El modelo prueba que este interés nunca supera al que se
cobraría sobre el capital inicial, que es lo que el Art. 47 prohíbe.
-/

namespace LeyesEcuador.DefensaConsumidor

/-! ## Art. 47: información previa -/

/-- Lo que se informa antes de vender a crédito. -/
inductive DatoCredito where
  | precioAlContado
  | montoTotalDeIntereses
  | tasaDeInteres
  | tasaDeInteresMoratoria
  | recargosAdicionales
  | numeroDePagos
  | montoDeLosPagos
  | periodicidadDeLosPagos
  | sumaTotalAPagar
  deriving DecidableEq, Repr

/-- Art. 47: el proveedor "estará obligado a informarle en forma previa, clara
y precisa:"

> 1. El precio al contado del bien o servicio materia de la transacción;
> 2. El monto total correspondiente a intereses, la tasa a la que serán calculados; así como la tasa de interés moratoria y todos los demás recargos adicionales;
> 3. El número, monto y periodicidad de los pagos a efectuar; y,
> 4. La suma total a pagar por el referido bien o servicio.
-/
def datosDelCredito : List DatoCredito :=
  [.precioAlContado, .montoTotalDeIntereses, .tasaDeInteres, .tasaDeInteresMoratoria,
    .recargosAdicionales, .numeroDePagos, .montoDeLosPagos, .periodicidadDeLosPagos,
    .sumaTotalAPagar]

/-- Nueve datos en cuatro numerales, sin repetir. -/
example : datosDelCredito.length = 9 ∧ datosDelCredito.Nodup := by decide

/-! ## Art. 47: interés sobre el saldo de capital impago -/

/-- El interés de un período sobre un saldo, con la tasa del período en
puntos básicos (I-1311). -/
def interesDelPeriodo (saldo tasaPuntosBasicos : Nat) : Nat := saldo * tasaPuntosBasicos / 10000

/-- Art. 47: "Se prohíbe el establecimiento y cobro de intereses sobre
intereses. El cálculo de los intereses en las compras a crédito debe hacerse
exclusivamente sobre el saldo de capital impago." Los intereses de todos los
períodos, dados los abonos a capital de cada uno. La base es solo el capital:
el interés no se capitaliza. -/
def interesesSobreSaldo (saldo tasa : Nat) : List Nat → Nat
  | [] => 0
  | abono :: resto => interesDelPeriodo saldo tasa + interesesSobreSaldo (saldo - abono) tasa resto

/-- Lo prohibido: cobrar cada período sobre el capital inicial. -/
def interesesSobreCapitalInicial (capital tasa periodos : Nat) : Nat :=
  periodos * interesDelPeriodo capital tasa

theorem interesDelPeriodo_mono {a b : Nat} (h : a ≤ b) (t : Nat) :
    interesDelPeriodo a t ≤ interesDelPeriodo b t :=
  Nat.div_le_div_right (Nat.mul_le_mul_right t h)

/-- Un saldo menor nunca da más intereses. -/
theorem interesesSobreSaldo_mono (t : Nat) (l : List Nat) :
    ∀ {a b : Nat}, a ≤ b → interesesSobreSaldo a t l ≤ interesesSobreSaldo b t l := by
  induction l with
  | nil => intro a b _; simp [interesesSobreSaldo]
  | cons x xs ih =>
    intro a b h
    simp only [interesesSobreSaldo]
    exact Nat.add_le_add (interesDelPeriodo_mono h t) (ih (Nat.sub_le_sub_right h x))

/-- Calcular sobre el saldo nunca cobra más que calcular sobre el capital
inicial. -/
theorem saldo_le_capital_inicial (t : Nat) (l : List Nat) :
    ∀ c : Nat, interesesSobreSaldo c t l ≤ interesesSobreCapitalInicial c t l.length := by
  induction l with
  | nil => intro c; simp [interesesSobreSaldo, interesesSobreCapitalInicial]
  | cons x xs ih =>
    intro c
    have h1 := interesesSobreSaldo_mono t xs (Nat.sub_le c x)
    have h2 := ih c
    simp only [interesesSobreSaldo, interesesSobreCapitalInicial, List.length_cons,
      Nat.add_mul, Nat.one_mul] at h2 ⊢
    omega

/-- US$ 1.200 a tres meses, con 1 % mensual y abonos de US$ 400: US$ 24 de
interés sobre el saldo, frente a US$ 36 sobre el capital inicial. -/
example : interesesSobreSaldo (usd 1200) 100 [usd 400, usd 400, usd 400] = usd 24 ∧
    interesesSobreCapitalInicial (usd 1200) 100 3 = usd 36 := by decide

/-! ## Art. 48: pago anticipado -/

/-- Art. 48: "el consumidor siempre tendrá derecho a pagar anticipadamente la
totalidad de lo adeudado, o a realizar pre-pagos parciales en cantidades
mayores a una cuota. En estos casos, los intereses se pagarán únicamente sobre
el saldo pendiente." -/
def prepagoParcialAdmisible (monto cuota : Centavos) : Bool := decide (cuota < monto)

/-- Pagar todo deja sin intereses los períodos que faltan. -/
theorem prepago_total_sin_intereses (t : Nat) (l : List Nat) : interesesSobreSaldo 0 t l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [interesesSobreSaldo, interesDelPeriodo, ih]

/-- Un prepago nunca aumenta los intereses que faltan. -/
theorem prepago_no_aumenta (s p t : Nat) (l : List Nat) :
    interesesSobreSaldo (s - p) t l ≤ interesesSobreSaldo s t l :=
  interesesSobreSaldo_mono t l (Nat.sub_le s p)

/-! ## Art. 47: cobranza extrajudicial -/

/-- Los hechos de una gestión de cobranza extrajudicial. -/
structure GestionDeCobranza where
  creditoVencido : Bool
  generaInteresDeMora : Bool
  enProcesoJudicial : Bool
  gestionDocumentada : Bool
  cargoPactadoEnElContrato : Bool
  deriving DecidableEq, Repr

/-- Art. 47: "Los cargos por el servicio financiero de cobranza extrajudicial
se aplicarán a los créditos que se encuentren vencidos, que generen intereses
de mora y que aún no se encuentren en proceso judicial de recuperación de
cartera." Además, deben constar en el contrato y "se aplicarán
exclusivamente cuando se hayan realizado gestiones de cobro, debidamente
documentadas." -/
def procedeCargoDeCobranza (g : GestionDeCobranza) : Bool :=
  g.creditoVencido && g.generaInteresDeMora && !g.enProcesoJudicial && g.gestionDocumentada &&
    g.cargoPactadoEnElContrato

/-- Art. 47: "En el caso de la gestión preventiva de recuperación de cartera
realizada antes de la fecha de vencimiento no se cobrará valor alguno." -/
theorem gestion_preventiva_gratuita (g : GestionDeCobranza) (h : g.creditoVencido = false) :
    procedeCargoDeCobranza g = false := by
  simp [procedeCargoDeCobranza, h]

/-- Art. 47: "Los gastos de cobranzas se aplicarán únicamente sobre la cuota
vencida más antigua en caso de existir más de cuota vencida en una misma
operación de crédito." Las cuotas vencidas, por su número; la más antigua es
la de número menor. -/
def cuotaConCargo (cuotasVencidas : List Nat) : Option Nat := cuotasVencidas.min?

/-- Con tres cuotas vencidas, el cargo va solo sobre la primera. -/
example : cuotaConCargo [5, 3, 4] = some 3 := by decide

/-- Art. 47: "Los cargos por gestión de cobranza extrajudicial, no se sumarán
a la deuda pendiente ni se aplicarán costos financieros sobre ellos." -/
def deudaPendienteTrasCobranza (deuda _cargoDeCobranza : Centavos) : Centavos := deuda

/-- El cargo no genera intereses: los intereses de la deuda no cambian. -/
theorem cargo_sin_costo_financiero (d c t : Nat) (l : List Nat) :
    interesesSobreSaldo (deudaPendienteTrasCobranza d c) t l = interesesSobreSaldo d t l := rfl

/-- Art. 47: "Las tarifas por la cobranza judicial o extrajudicial no podrán
superar anualmente el porcentaje determinado por la Junta de Política y
Regulación Monetaria y Financiera, que se calculará sobre el valor remanente
del capital original del crédito". El porcentaje de la Junta llega en puntos
básicos. -/
def tarifaDeCobranzaPermitida (tarifaAnual remanenteDeCapital porcentajeJuntaPuntosBasicos : Nat) :
    Bool :=
  decide (tarifaAnual * 10000 ≤ remanenteDeCapital * porcentajeJuntaPuntosBasicos)

/-! ## Art. 50: precio con tarjeta de crédito -/

/-- Art. 50: "El precio para el pago con tarjeta de crédito, será el mismo
precio que al contado." Y: "Toda oferta, promoción, rebaja o descuento
exigible respecto a la modalidad de pago al contado, será también exigible
por el consumidor que efectúa pagos mediante el uso de tarjetas de crédito,
salvo que se ponga en su conocimiento oportuna y adecuadamente, en la
publicidad o información respectiva y de manera expresa, lo contrario." -/
def precioExigibleConTarjeta (precioDeContado descuentoDeContado : Centavos)
    (exclusionInformadaExpresamente : Bool) : Centavos :=
  if exclusionInformadaExpresamente then precioDeContado
  else precioDeContado - descuentoDeContado

/-- Con tarjeta nunca se paga más que el precio de contado. -/
theorem tarjeta_no_supera_contado (p d : Centavos) (e : Bool) :
    precioExigibleConTarjeta p d e ≤ p := by
  cases e <;> simp [precioExigibleConTarjeta]

/-- Un descuento de contado de US$ 10 vale también con tarjeta, salvo aviso
expreso. -/
example : precioExigibleConTarjeta (usd 100) (usd 10) false = usd 90 := by decide

/-! ## Art. 55, numeral 8: redondeo de tiempos -/

/-- Los días de mora redondeados al mes siguiente, que el numeral 8 prohíbe. -/
def diasRedondeadosAlMes (dias : Nat) : Nat := (dias + 29) / 30 * 30

/-- Art. 55: "Constituyen prácticas abusivas de mercado, y están
absolutamente prohibidas al proveedor, entre otras, las siguientes:" Numeral
8: "El redondeo de tiempos para efectivizar el cobro de intereses, multas u
otras sanciones económicas en tarjetas de crédito, préstamos bancarios y otros
similares." Redondear nunca cobra menos interés que contar los días reales. -/
theorem redondeo_de_tiempos_cobra_mas (m : Centavos) (t d : Nat) :
    interesPorMora m t d ≤ interesPorMora m t (diasRedondeadosAlMes d) :=
  interes_monotono m t (by unfold diasRedondeadosAlMes; omega)

/-- Un día de atraso no puede cobrarse como treinta. -/
example : diasRedondeadosAlMes 1 = 30 := by decide

end LeyesEcuador.DefensaConsumidor
