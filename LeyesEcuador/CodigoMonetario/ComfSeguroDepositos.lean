import LeyesEcuador.Basico
import LeyesEcuador.CodigoCivil.Plazos
import LeyesEcuador.CodigoMonetario.ComfLimitesCredito
import LeyesEcuador.CodigoMonetario.ComfSolvencia

/-!
# Prelación de pagos, seguro de depósitos y Fondo de Liquidez (Código Orgánico Monetario y Financiero, Arts. 315, 317, 322 a 324, 328 a 334, 338 a 340, 343 y 344)

Autor: Daniel Sánchez

El orden en que se paga a los acreedores de una entidad financiera en
liquidación forzosa, qué depósitos cubre el seguro y hasta qué monto, desde
cuándo se cobra, qué derechos pasan a la Corporación que paga, y las
condiciones, plazos y garantías de los créditos del Fondo de Liquidez.

Los montos van en centavos de dólar como `Nat`.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Art. 328: monto protegido -/

/-- Art. 328: el monto asegurado en las entidades privadas y en las populares y
solidarias del segmento 1 "será igual a dos veces la fracción básica exenta
vigente del impuesto a la renta, pero en ningún caso inferior a USD 32.000,00
(treinta y dos mil dólares de los Estados Unidos de América)". La fracción
vigente es un dato. -/
def montoAsegurado (fraccionBasica : Nat) : Nat := max (2 * fraccionBasica) (usd 32000)

/-- Mientras la fracción básica no pase de US$ 16.000, rige el piso. -/
theorem rige_el_piso {f : Nat} (h : f ≤ usd 16000) : montoAsegurado f = usd 32000 := by
  simp only [montoAsegurado, usd] at *
  omega

example : montoAsegurado (usd 12081) = usd 32000 := by decide
example : montoAsegurado (usd 17000) = usd 34000 := by decide

/-- Art. 328: los montos que fija la Junta para el resto de segmentos "en ningún
caso podrán ser superiores al monto asegurado de los depósitos en las entidades
financieras privadas y las del segmento uno (1)". -/
def montoOtrosSegmentosValido (fraccionBasica montoJunta : Nat) : Bool :=
  decide (montoJunta ≤ montoAsegurado fraccionBasica)

/-! ## Arts. 322 y 323: qué depósitos cubre -/

/-- Sector de una entidad financiera (Art. 322). -/
inductive SectorFinanciero where
  | publico
  | privado
  | popularYSolidario
  deriving Repr, DecidableEq

/-- Un depósito, con los hechos que miran los Arts. 322 y 323. -/
structure Deposito where
  monto : Nat
  /-- Art. 323, numeral 1: el depositante es persona vinculada (Art. 216). -/
  deVinculado : Bool
  /-- Art. 323, numeral 2: es accionista, administrador o miembro del consejo de
  vigilancia de la entidad popular o solidaria. -/
  deAdministradorPopular : Bool
  /-- Art. 323, numeral 4: hecho en una oficina en el exterior. -/
  enElExterior : Bool
  /-- Art. 323, numeral 5: es una obligación emitida según la Ley de Mercado de
  Valores. -/
  esObligacion : Bool
  /-- Art. 323, numeral 6: cumple las condiciones del Código. -/
  cumpleCondiciones : Bool
  deriving Repr

/-- Art. 322: el seguro protege "los depósitos efectuados en las entidades de los
sectores financieros privado y popular y solidario autorizadas por los
respectivos organismos de control". Art. 323: "No estarán protegidos por el
Seguro de Depósitos" los de los numerales 1, 2, 4, 5 y 6. El numeral 2 solo
nombra a la "entidad financiera popular o solidaria". -/
def depositoProtegido (s : SectorFinanciero) (autorizada : Bool) (d : Deposito) : Bool :=
  s != .publico && autorizada && !d.deVinculado &&
    !(d.deAdministradorPopular && s == .popularYSolidario) &&
    !d.enElExterior && !d.esObligacion && d.cumpleCondiciones

/-- Cobertura de una persona en una entidad. Art. 328: el monto protegido es
"para cada persona natural o jurídica". Art. 323, numeral 3: no se protege "El
exceso del monto protegido". Se suman los depósitos protegidos de la persona en
la entidad y se aplica un solo tope (I-1423). -/
def coberturaDePersona (tope : Nat) (s : SectorFinanciero) (autorizada : Bool)
    (ds : List Deposito) : Nat :=
  min tope ((ds.filter (depositoProtegido s autorizada)).map (·.monto)).sum

/-- La cobertura nunca pasa del tope, por muchas cuentas que tenga. -/
theorem cobertura_hasta_el_tope (t : Nat) (s : SectorFinanciero) (a : Bool) (ds : List Deposito) :
    coberturaDePersona t s a ds ≤ t := Nat.min_le_left _ _

/-- En una entidad pública el seguro no cubre nada. -/
theorem sin_seguro_en_banca_publica (t : Nat) (a : Bool) (ds : List Deposito) :
    coberturaDePersona t .publico a ds = 0 := by
  have h : ds.filter (depositoProtegido .publico a) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d _
    simp [depositoProtegido]
  simp [coberturaDePersona, h]

/-- US$ 20.000 en ahorros y US$ 30.000 a plazo en el mismo banco: cubiertos
US$ 32.000. -/
example :
    coberturaDePersona (usd 32000) .privado true
      [⟨usd 20000, false, false, false, false, true⟩,
        ⟨usd 30000, false, false, false, false, true⟩] = usd 32000 := by decide

/-- El depósito en una oficina del exterior no suma. -/
example :
    coberturaDePersona (usd 32000) .privado true
      [⟨usd 20000, false, false, false, false, true⟩,
        ⟨usd 30000, false, false, true, false, true⟩] = usd 20000 := by decide

/-- Art. 328: "El monto total a pagar por el Seguro de Depósitos en cada sector
no podrá superar el total de patrimonio del respectivo fideicomiso." -/
def pagoTotalDelSector (patrimonioFideicomiso : Nat) (coberturas : List Nat) : Nat :=
  min patrimonioFideicomiso coberturas.sum

/-! ## Arts. 324, 332 y 334: un fideicomiso por sector -/

/-- Organismos que controlan los fideicomisos. -/
inductive OrganismoDeControl where
  | superintendenciaDeBancos
  | superintendenciaDeEconomiaPopularYSolidaria
  deriving Repr, DecidableEq

/-- Art. 324: "Fideicomiso del Seguro de Depósitos de las entidades del Sector
Financiero Privado" y otro para el sector popular y solidario. Art. 334:
"Fideicomiso del Fondo de Liquidez de las entidades del Sector Financiero
Popular y Solidario" y otro para el sector privado. Art. 332:
el del sector privado "estará sujeto al control de la Superintendencia de
Bancos" y el del popular y solidario, "al control de la Superintendencia de
Economía Popular y Solidaria". El sector público no tiene fideicomiso. -/
def controlDelFideicomiso : SectorFinanciero → Option OrganismoDeControl
  | .publico => none
  | .privado => some .superintendenciaDeBancos
  | .popularYSolidario => some .superintendenciaDeEconomiaPopularYSolidaria

/-- Los dos fideicomisos tienen controles distintos. -/
theorem fideicomisos_con_control_propio {s t : SectorFinanciero} {o : OrganismoDeControl}
    (hs : controlDelFideicomiso s = some o) (ht : controlDelFideicomiso t = some o) : s = t := by
  cases s <;> cases t <;> simp_all [controlDelFideicomiso] <;> (subst hs; cases ht)

/-! ## Arts. 329 a 331: cobro y subrogación -/

/-- Art. 329: "El derecho al pago del Seguro de Depósitos se hará efectivo a
partir de la fecha de notificación de la resolución con la declaratoria de
liquidación forzosa". `none` si no se ha notificado. -/
def seguroExigible (notificacion : Option CodigoCivil.Fecha) (hoy : CodigoCivil.Fecha) : Bool :=
  match notificacion with
  | none => false
  | some f => decide (f.ordinal ≤ hoy.ordinal)

example : seguroExigible (some ⟨2026, 5, 4⟩) ⟨2026, 5, 4⟩ = true := by decide
example : seguroExigible none ⟨2026, 5, 4⟩ = false := by decide

/-- Art. 331: la Corporación "se subrogará en los derechos de cobro respecto de
los valores cubiertos por el Seguro de Depósitos". Lo que sigue debiendo la
entidad al depositante y lo que pasa a deber a la Corporación. Art. 330: esta
"adquiere, en lugar del acreedor, el derecho de cobro de la acreencia por el
valor pagado". -/
def trasElPagoDelSeguro (deposito pagadoPorElSeguro : Nat) : Nat × Nat :=
  (deposito - pagadoPorElSeguro, min pagadoPorElSeguro deposito)

/-- El pago del seguro cambia de acreedor, no de monto: la entidad debe lo
mismo. -/
theorem subrogacion_no_cambia_la_deuda (d p : Nat) :
    (trasElPagoDelSeguro d p).1 + (trasElPagoDelSeguro d p).2 = d := by
  simp only [trasElPagoDelSeguro]
  omega

/-! ## Art. 315: prelación de pagos -/

/-- Art. 315: "Los pagos derivados de la liquidación forzosa de una entidad
financiera se efectuarán en el siguiente orden". Los once numerales. -/
inductive AcreenciaEnLiquidacion where
  /-- Numeral 1: depósitos hasta el monto asegurado. -/
  | depositoAsegurado
  /-- Numeral 2: trabajadores y obligaciones con el IESS. -/
  | laboral
  /-- Numeral 3: exceso de los grupos de atención prioritaria. -/
  | excesoPrioritario
  /-- Numeral 4: exceso de los demás depositantes, en proporción. -/
  | excesoDeDepositos
  /-- Numeral 5: ventanilla de redescuento e inversión doméstica. -/
  | redescuentoEInversion
  /-- Numeral 6: impuestos, tasas y contribuciones. -/
  | tributos
  /-- Numeral 7: contribución al seguro y costos de pagarlo. -/
  | contribucionAlSeguro
  /-- Numeral 8: otros fondos recibidos. -/
  | otrosFondosRecibidos
  /-- Numeral 9: costas judiciales. -/
  | costas
  /-- Numeral 10: proveedores, hasta el monto del seguro. -/
  | proveedores
  /-- Numeral 11: otros pasivos y valores no reclamados. -/
  | otrosPasivos
  deriving Repr, DecidableEq

/-- Número de orden en el Art. 315. -/
def ordenDePago : AcreenciaEnLiquidacion → Nat
  | .depositoAsegurado => 1
  | .laboral => 2
  | .excesoPrioritario => 3
  | .excesoDeDepositos => 4
  | .redescuentoEInversion => 5
  | .tributos => 6
  | .contribucionAlSeguro => 7
  | .otrosFondosRecibidos => 8
  | .costas => 9
  | .proveedores => 10
  | .otrosPasivos => 11

/-- Ningún numeral comparte lugar con otro. -/
theorem orden_sin_empates {a b : AcreenciaEnLiquidacion} (h : ordenDePago a = ordenDePago b) :
    a = b := by
  cases a <;> cases b <;> simp_all [ordenDePago]

/-- Los trabajadores cobran antes que el fisco. -/
example : ordenDePago .laboral < ordenDePago .tributos := by decide

/-- Un depósito se parte en dos acreencias. Numeral 1: "Los depósitos hasta por
el monto legalmente asegurado". Numeral 3: "Depósitos en exceso del valor
asegurado de los grupos de atención prioritaria definidos en el artículo 35 de
la Constitución de la República". Numeral 4: "los depósitos por los montos que
excedan el valor asegurado". -/
def acreenciasDeDeposito (asegurado deposito : Nat) (atencionPrioritaria : Bool) :
    List (AcreenciaEnLiquidacion × Nat) :=
  [(.depositoAsegurado, min deposito asegurado),
    (if atencionPrioritaria then .excesoPrioritario else .excesoDeDepositos, deposito - asegurado)]

/-- Numeral 10: "Los proveedores de la entidad financiera, hasta por el monto
equivalente al seguro de depósito". El resto va a los otros pasivos del numeral
11 (I-1424). -/
def acreenciasDeProveedor (asegurado deuda : Nat) : List (AcreenciaEnLiquidacion × Nat) :=
  [(.proveedores, min deuda asegurado), (.otrosPasivos, deuda - asegurado)]

/-- Partir la acreencia no cambia su total. -/
theorem partir_conserva_el_total (s d : Nat) (p : Bool) :
    ((acreenciasDeDeposito s d p).map (·.2)).sum = d ∧
      ((acreenciasDeProveedor s d).map (·.2)).sum = d := by
  simp only [acreenciasDeDeposito, acreenciasDeProveedor, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-- Numeral 11: "los valores no reclamados de los numerales anteriores, dentro
de los tres meses de notificado el llamado a cobro". Lugar en que se paga una
acreencia según la fecha en que se reclama. -/
def lugarSegunReclamo (a : AcreenciaEnLiquidacion) (llamado : CodigoCivil.Fecha)
    (reclamo : Option CodigoCivil.Fecha) : AcreenciaEnLiquidacion :=
  match reclamo with
  | none => .otrosPasivos
  | some r =>
    if CodigoCivil.actoEnPlazo (CodigoCivil.finPlazoMeses llamado 3) r then a else .otrosPasivos

example : lugarSegunReclamo .laboral ⟨2026, 1, 15⟩ (some ⟨2026, 4, 15⟩) = .laboral := by decide
example : lugarSegunReclamo .laboral ⟨2026, 1, 15⟩ (some ⟨2026, 4, 16⟩) = .otrosPasivos := by decide

/-- Paga los numerales en orden con los recursos que hay: a cada uno, lo que
debe o lo que queda. `deudas` va en el orden del Art. 315. -/
def pagarEnOrden : Nat → List Nat → List Nat
  | _, [] => []
  | recursos, d :: ds => min recursos d :: pagarEnOrden (recursos - d) ds

/-- Se paga todo lo que hay, sin pasar de la deuda total. -/
theorem pagar_en_orden_total (r : Nat) (ds : List Nat) :
    (pagarEnOrden r ds).sum = min r ds.sum := by
  induction ds generalizing r with
  | nil => simp [pagarEnOrden]
  | cons d ds ih =>
    simp only [pagarEnOrden, List.sum_cons, ih]
    omega

/-- Si un numeral no se paga entero, los que siguen no cobran nada. -/
theorem numeral_incompleto_cierra {r d : Nat} (h : r < d) (ds : List Nat) :
    (pagarEnOrden r (d :: ds)).tail.sum = 0 := by
  simp only [pagarEnOrden, List.tail_cons, pagar_en_orden_total]
  omega

/-- Con US$ 100 y deudas de 60, 30, 40 y 20: 60, 30, 10 y nada. -/
example : pagarEnOrden (usd 100) [usd 60, usd 30, usd 40, usd 20] =
    [usd 60, usd 30, usd 10, usd 0] := by decide

/-- Numeral 4: los depósitos en exceso se pagan "Proporcionalmente". Los demás
numerales no dicen cómo se reparte dentro de ellos (I-1425). -/
def pagoDeExcesos (recursos : Nat) (excesos : List Nat) : List Nat :=
  repartir (min recursos excesos.sum) excesos

/-- El reparto no pasa de los recursos ni de los excesos. -/
theorem pago_de_excesos_acotado (r : Nat) (es : List Nat) :
    (pagoDeExcesos r es).sum ≤ r ∧ (pagoDeExcesos r es).sum ≤ es.sum := by
  have h := repartir_sum_le (min r es.sum) es
  exact ⟨Nat.le_trans h (Nat.min_le_left _ _), Nat.le_trans h (Nat.min_le_right _ _)⟩

/-- US$ 3.000 para excesos de 10.000 y 20.000: 1.000 y 2.000. -/
example : pagoDeExcesos (usd 3000) [usd 10000, usd 20000] = [usd 1000, usd 2000] := by decide

/-- Numeral 4: si el monto cubierto por el seguro "supere el valor pagado por
este mismo concepto", luego del plazo "se deberá restituir la diferencia a la
entidad financiera en liquidación forzosa". -/
def restitucionDelSeguro (cubierto pagado : Nat) : Nat := cubierto - pagado

/-! ## Art. 317: valores no reclamados al final -/

/-- Quién recibe lo no reclamado cuando termina la liquidación. -/
inductive DestinoNoReclamado where
  | cuentaUnicaDelTesoro
  | entidadDeGestionInmobiliaria
  deriving Repr, DecidableEq

/-- Art. 317: los valores monetarios no reclamados "deberán ser depositados por
el liquidador en la Cuenta Única del Tesoro Nacional. El resto de activos se
transferirán a la entidad que se encarga de la gestión inmobiliaria del
Estado". -/
def destinoNoReclamado (esDinero : Bool) : DestinoNoReclamado :=
  if esDinero then .cuentaUnicaDelTesoro else .entidadDeGestionInmobiliaria

/-! ## Arts. 333, 338, 339 y 340: créditos del Fondo de Liquidez -/

/-- Art. 333: el Fondo presta a las entidades "Que mantengan su patrimonio
técnico dentro de los niveles mínimos exigidos por el artículo 190" y "Que hayan
administrado su liquidez de conformidad con las regulaciones dictadas para el
efecto". El primer requisito es la solvencia del 9 % y, donde se aplica, el 4 %
sobre activos y contingentes. -/
def puedeRecibirCreditoDelFondo (patrimonioTecnico activosPonderados activosYContingentes : Nat)
    (sujetaAlCuatroPorCiento liquidezEnRegla : Bool) : Bool :=
  solvenciaSuficiente patrimonioTecnico activosPonderados &&
    (!sujetaAlCuatroPorCiento || apalancamientoSuficiente patrimonioTecnico activosYContingentes) &&
    liquidezEnRegla

/-- Una entidad con solvencia del 8 % no accede. -/
example : puedeRecibirCreditoDelFondo 8 100 100 false true = false := by decide

/-- Clases de crédito del Fondo de Liquidez (Art. 338, numeral 1). -/
inductive CreditoDelFondo where
  | ordinario
  | extraordinario
  deriving Repr, DecidableEq

/-- Art. 338: los "Créditos ordinarios, cuyo plazo será de un día hábil
renovable" y los "Créditos extraordinarios, que no podrán exceder del plazo de
trescientos sesenta y cinco días a partir de su concesión". Días hábiles para el
ordinario (cada renovación es otro día) y corridos para el extraordinario. -/
def plazoCreditoFondoValido (c : CreditoDelFondo) (dias : Nat) : Bool :=
  match c with
  | .ordinario => dias == 1
  | .extraordinario => decide (dias ≤ 365)

/-- Art. 339, numeral 1: "Los créditos ordinarios podrán concederse hasta por el
monto equivalente al aporte que cada una de las entidades financieras hubiere
efectuado al Fondo de Liquidez". Numeral 2: los extraordinarios se conceden
"siempre que mantengan el nivel mínimo de solvencia". Art. 340: para cada crédito
extraordinario, "garantías adecuadas por un monto no inferior al 140% del monto
del crédito extraordinario". -/
def creditoDelFondoPermitido (c : CreditoDelFondo) (monto aporte garantia : Nat)
    (solvenciaMinima : Bool) : Bool :=
  match c with
  | .ordinario => decide (monto ≤ aporte)
  | .extraordinario => solvenciaMinima && decide (monto * 140 ≤ garantia * 100)

/-- Un crédito extraordinario de US$ 1 millón pide US$ 1,4 millones de
garantía, el mismo 140 % que el Art. 190.1 pide a los accionistas. -/
example : creditoDelFondoPermitido .extraordinario (usd 1000000) 0 (usd 1400000) true = true := by
  decide

theorem garantia_como_190_1 (m g : Nat) :
    creditoDelFondoPermitido .extraordinario m 0 g true = garantiaPorDeficienciaSuficiente m g 6 := by
  simp [creditoDelFondoPermitido, garantiaPorDeficienciaSuficiente]

/-- Con el límite del Art. 341, lo que el Fondo tiene prestado a una entidad
sumado al crédito nuevo no pasa del 30 % de sus activos ni del patrimonio
técnico de la entidad. -/
def creditoDelFondoViable (c : CreditoDelFondo) (monto aporte garantia : Nat)
    (solvenciaMinima : Bool) (vigentes activosDelFondo patrimonioTecnico : Nat) : Bool :=
  creditoDelFondoPermitido c monto aporte garantia solvenciaMinima &&
    exposicionFondoLiquidezPermitida activosDelFondo patrimonioTecnico (vigentes + monto)

/-- Art. 340: "El aporte inicial mínimo a este fideicomiso será de al menos
cincuenta mil dólares de los Estados Unidos de América USD 50.000,00 (cincuenta
mil dólares de los Estados Unidos de América) para las entidades del sector
financiero privado". El de las populares y solidarias lo determina la Junta. -/
def aporteInicialSuficiente (s : SectorFinanciero) (minimoJunta aporte : Nat) : Bool :=
  match s with
  | .privado => decide (usd 50000 ≤ aporte)
  | .popularYSolidario => decide (minimoJunta ≤ aporte)
  | .publico => true

/-! ## Art. 343: devolución de aportes -/

/-- Casos en que el Fondo de Liquidez devuelve aportes. -/
inductive CasoDeDevolucion where
  /-- Numeral 1. -/
  | exclusionYTransferencia
  /-- Numeral 2. -/
  | liquidacion
  /-- Numeral 3. -/
  | fusion
  deriving Repr, DecidableEq

/-- Art. 343: los recursos aportados "serán restituidos en los siguientes casos":
"Exclusión y transferencia de activos y pasivos"; "Liquidación voluntaria o
forzosa de la entidad"; y "El exceso del aporte en caso de fusiones". En los dos
primeros se restituye todo; en la fusión, lo que pasa del aporte requerido a la
entidad que resulta. -/
def devolucionDeAportes (c : CasoDeDevolucion) (aportado requeridoTrasFusion : Nat) : Nat :=
  match c with
  | .exclusionYTransferencia | .liquidacion => aportado
  | .fusion => aportado - requeridoTrasFusion

example : devolucionDeAportes .fusion (usd 500) (usd 420) = usd 80 := by decide

/-! ## Art. 344: Fondo de Seguros Privados -/

/-- Art. 344: "Estarán protegidos" los asegurados "que tengan pólizas vigentes,
con la totalidad de la prima cancelada". El Fondo "cubrirá dentro del monto
establecido por la Junta el valor de los siniestros pendientes de pago a la
fecha de la liquidación forzosa." -/
def coberturaSegurosPrivados (polizaVigente : Bool) (primaTotal primaPagada : Nat)
    (montoJunta siniestrosPendientes : Nat) : Nat :=
  if polizaVigente && decide (primaTotal ≤ primaPagada) then min montoJunta siniestrosPendientes
  else 0

/-- Una cuota de la prima sin pagar deja sin cobertura. -/
example : coberturaSegurosPrivados true (usd 600) (usd 599) (usd 3000) (usd 2000) = 0 := by decide
example : coberturaSegurosPrivados true (usd 600) (usd 600) (usd 3000) (usd 5000) = usd 3000 := by
  decide

end LeyesEcuador.CodigoMonetario
