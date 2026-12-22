import LeyesEcuador.Constitucion.FinanzasPublicas

/-!
# Recursos públicos: ingresos, egresos y pisos constitucionales (COPLAFIP, Arts. 74, 76 a 80.4, 90.1, 91 y 94)

Autor: Daniel Sánchez

Qué entra en el Presupuesto General del Estado, qué ingresos y egresos son
permanentes, cómo se calculan los pisos de educación y salud, y qué recibe el
presupuesto de las empresas públicas.

Los montos se comparan sin redondear: "0,5 % del PIB" se escribe
`pib * 5 ≤ monto * 1000`.
-/

namespace LeyesEcuador.Coplafip

open Constitucion

/-! ## Art. 74: algunas atribuciones del ente rector -/

/-- Quién modifica el Presupuesto General. -/
inductive ViaDeModificacion where
  /-- El ente rector de las finanzas públicas, por sí solo. -/
  | enteRector
  /-- El procedimiento que el Código fija para superar el 5 %. -/
  | procedimientoEspecial
  deriving Repr, DecidableEq

/-- Art. 74, numeral 10: "Para las modificaciones que impliquen un incremento que supere el 5%
respecto de las cifras aprobadas por la Asamblea Nacional, el ente rector de las finanzas
públicas se sujetará al procedimiento previsto en este Código y su Reglamento." El límite es
la suma de los incrementos del año (I-1706). -/
def viaDeModificacion (aprobado incrementoAcumulado : Nat) : ViaDeModificacion :=
  if incrementoAcumulado * 100 ≤ aprobado * 5 then .enteRector else .procedimientoEspecial

/-- Con US$ 36.000 millones aprobados, el ente rector llega solo hasta US$ 1.800 millones. -/
example : viaDeModificacion 36000 1800 = .enteRector := by decide
example : viaDeModificacion 36000 1801 = .procedimientoEspecial := by decide

/-- Art. 74, numeral 15: el dictamen es previo, obligatorio y vinculante "exceptuando a los
Gobiernos Autónomos Descentralizados", y "Las Leyes a las que hace referencia este numeral serán
únicamente las que provengan de la iniciativa del Ejecutivo". -/
def requiereDictamenFiscal (impactaRecursosPublicos esDeUnGad esLey iniciativaDelEjecutivo :
    Bool) : Bool :=
  impactaRecursosPublicos && !esDeUnGad && (!esLey || iniciativaDelEjecutivo)

/-- Una ley que proponen los asambleístas no necesita el dictamen, aunque cueste. -/
example : requiereDictamenFiscal true false true false = false := by decide

/-- Un acuerdo ministerial con impacto fiscal sí. -/
example : requiereDictamenFiscal true false false false = true := by decide

/-- Art. 74, numeral 15: "Cualquier decisión de autoridad u órgano colegiado que implique renuncia
a ingresos contemplados en el Presupuesto General del Estado, que se haya adoptado sin contar
con el dictamen favorable del ente rector de las Finanzas Públicas, se considerará lesiva para
el interés del Estado y nula". -/
def renunciaDeIngresosNula (renunciaAIngresos dictamenFavorable : Bool) : Bool :=
  renunciaAIngresos && !dictamenFavorable

/-- Art. 74, numeral 36: los pagos se hacen a proveedores que "no mantengan obligaciones
pendientes con el Servicio de Rentas Internas, salvo que los mismos soliciten acogerse a lo
establecido en el artículo 13 de la Ley Orgánica para la Optimización y Eficiencia de Trámites
Administrativos". -/
def puedePagarseAlProveedor (hayProgramacionYCaja debeAlSri pideAcogerse : Bool) : Bool :=
  hayProgramacionYCaja && (!debeAlSri || pideAcogerse)

example : puedePagarseAlProveedor true true false = false := by decide
example : puedePagarseAlProveedor true true true = true := by decide

/-! ## Arts. 76 y 77: recursos públicos y Presupuesto General -/

/-- Art. 76: los anticipos de la contratación pública "no pierden su calidad de recursos públicos,
hasta el momento de ser devengados". -/
def anticipoEsRecursoPublico (devengado : Bool) : Bool := !devengado

/-- Art. 77: "No se consideran parte del Presupuesto General del Estado, los ingresos y egresos
pertenecientes a la Seguridad Social, la banca pública, las empresas públicas y los gobiernos
autónomos descentralizados." -/
def formaParteDelPresupuestoGeneral (seguridadSocial bancaPublica empresaPublica
    gobiernoAutonomo : Bool) : Bool :=
  !seguridadSocial && !bancaPublica && !empresaPublica && !gobiernoAutonomo

/-- Es la regla del Art. 292 de la Constitución. -/
theorem presupuesto_general_conforme_292 (s b e g : Bool) :
    formaParteDelPresupuestoGeneral s b e g = enPresupuestoGeneral s b e g := by
  cases s <;> cases b <;> cases e <;> cases g <;> rfl

/-- `innumerado-tras-77-1`: "No podrán establecerse beneficios adicionales para territorios
específicos que impliquen la redistribución de ingresos del Presupuesto General del Estado por
un monto mayor al 2% del PIB sin contar con dictamen favorable del ente rector de las finanzas
públicas." -/
def beneficioTerritorialPermitido (monto pib : Nat) (dictamenFavorable : Bool) : Bool :=
  decide (monto * 100 ≤ pib * 2) || dictamenFavorable

/-- `innumerado-tras-77-1`: los beneficios ya dados "perderán vigencia en forma inmediata ante la
emisión de un dictamen desfavorable de parte de esta autoridad, con excepción de lo establecido
en las leyes vigentes." -/
def beneficioTerritorialVigente (dictamenDesfavorable establecidoEnLey : Bool) : Bool :=
  !dictamenDesfavorable || establecidoEnLey

example : beneficioTerritorialPermitido 2000 100000 false = true := by decide
example : beneficioTerritorialPermitido 2001 100000 false = false := by decide

/-! ## Arts. 78 y 79: clasificación de ingresos y egresos -/

inductive OrigenDelIngreso where
  /-- Continuo, periódico y previsible. -/
  | recurrente
  /-- Temporal, por una situación específica o extraordinaria. -/
  | extraordinario
  | ventaDeActivos
  | endeudamiento
  deriving Repr, DecidableEq

inductive Caracter where
  | permanente
  | noPermanente
  deriving Repr, DecidableEq

/-- Art. 78: son permanentes los ingresos que se "reciben de manera continua, periódica y
previsible", y "los ingresos permanentes no pueden provenir de la enajenación, degradación o
venta de activos públicos de ningún tipo o del endeudamiento público." -/
def caracterDelIngreso : OrigenDelIngreso → Caracter
  | .recurrente => .permanente
  | _ => .noPermanente

/-- Art. 79: los egresos permanentes son de "carácter operativo que requieren repetición
permanente"; los no permanentes, los de una situación "que no requiere repetición permanente", y
"incluyen los gastos de mantenimiento realizados exclusivamente para reponer el desgaste del
capital." -/
def caracterDelEgreso (requiereRepeticion soloReponeCapital : Bool) : Caracter :=
  if requiereRepeticion && !soloReponeCapital then .permanente else .noPermanente

/-- El mantenimiento se repite todos los años y aun así es egreso no permanente. -/
theorem mantenimiento_no_permanente (r : Bool) :
    caracterDelEgreso r true = .noPermanente := by simp [caracterDelEgreso]

/-- Si todo el ingreso de un presupuesto es deuda o venta de activos, no puede pagar ningún
egreso permanente fuera de salud, educación y justicia (Art. 286 de la Constitución, al que
remite el Art. 80). -/
theorem sin_ingreso_permanente_no_hay_gasto_corriente (egresos prioritarios : Nat)
    (h : prioritarios < egresos) :
    cumpleArt286 ⟨0, egresos, prioritarios⟩ = false := by
  simp [cumpleArt286]; omega

/-! ## Art. 80: ingresos que no cuentan para las preasignaciones -/

inductive RecursoDelPresupuesto where
  | permanenteONoPermanenteOrdinario
  | financiamiento
  | donacionOCooperacion
  | autogestionOPreasignacion
  | ivaPagadoPorElEstadoCentral
  | impuestoSinIngresoEfectivo
  deriving Repr, DecidableEq

/-- Art. 80: "no se consideran parte de los ingresos permanentes y no permanentes del Estado
Central, pero sí del Presupuesto General del Estado", los "provenientes del financiamiento;
donaciones y cooperación no reembolsable; autogestión y otras preasignaciones de ingreso; el IVA
pagado por las entidades que conforman el Estado Central en la compra de bienes y servicios; y,
los impuestos recaudados mediante cualquier mecanismo de pago que no constituyen ingresos
efectivos." -/
def cuentaParaPreasignaciones : RecursoDelPresupuesto → Bool
  | .permanenteONoPermanenteOrdinario => true
  | _ => false

/-- Base de las preasignaciones de una lista de recursos con su monto. -/
def baseDePreasignaciones (recursos : List (RecursoDelPresupuesto × Nat)) : Nat :=
  ((recursos.filter (cuentaParaPreasignaciones ·.1)).map (·.2)).sum

/-- Endeudarse más no aumenta la base de las transferencias. -/
theorem deuda_no_aumenta_la_base (rs : List (RecursoDelPresupuesto × Nat)) (m : Nat) :
    baseDePreasignaciones ((.financiamiento, m) :: rs) = baseDePreasignaciones rs := by
  simp [baseDePreasignaciones, cuentaParaPreasignaciones]

example : baseDePreasignaciones [(.permanenteONoPermanenteOrdinario, 200), (.financiamiento, 80),
    (.ivaPagadoPorElEstadoCentral, 15)] = 200 := by decide

/-! ## Arts. 80.1 a 80.4: pisos de educación y salud -/

/-- Art. 80.1: la base es "el valor más alto de entre el presupuesto inicial del año en curso o el
codificado del mes anterior a la elaboración de la proforma". -/
def baseIncremental (inicial codificado : Nat) : Nat := max inicial codificado

/-- Art. 80.1: "El incremento resultante, no será inferior al cero punto cinco (0.5%) del Producto
Interno Bruto nominal estimado para dicha proforma." -/
def cumpleIncrementoAnual (inicial codificado asignacion pib : Nat) : Bool :=
  decide (baseIncremental inicial codificado * 1000 + pib * 5 ≤ asignacion * 1000)

/-- Recortar el presupuesto durante el año no baja la base del siguiente: se toma el inicial. -/
theorem recorte_no_baja_la_base (inicial codificado : Nat) :
    inicial ≤ baseIncremental inicial codificado := Nat.le_max_left _ _

/-- La asignación que cumple es mayor que las dos cifras de partida si el PIB no es cero. -/
theorem incremento_supera_las_dos (i c a p : Nat) (hp : 0 < p)
    (h : cumpleIncrementoAnual i c a p = true) : i < a ∧ c < a := by
  unfold cumpleIncrementoAnual baseIncremental at h
  have h := of_decide_eq_true h
  omega

/-- PIB de 120.000 millones: desde una base de 4.000 hay que llegar a 4.600. -/
example : cumpleIncrementoAnual 4000 3800 4600 120000 = true := by decide
example : cumpleIncrementoAnual 4000 3800 4599 120000 = false := by decide

/-- Qué se sabe de una entidad para sumarla al cómputo sectorial. -/
structure EntidadDelSector where
  enPresupuestoGeneral : Bool
  /-- Es la entidad rectora, o está bajo su rectoría, o es un instituto u organismo de
  regulación y control del sector. -/
  delSector : Bool
  /-- Otra entidad cuyo único fin es la atención del sector. -/
  unicoFinDelSector : Bool
  /-- Entidad de educación superior. -/
  educacionSuperior : Bool
  deriving Repr, DecidableEq

/-- Art. 80.2: se incluyen también "las asignaciones de entidades que tengan como único fin la
atención en educación inicial, básica y bachillerato". "No se podrá incluir a entidades y
organismos de educación superior ni otros organismos que no tengan como su objetivo principal la
educación inicial, básica y bachillerato, ni tampoco aquellos que no formen parte del
Presupuesto General del Estado." -/
def computaEnEducacion (e : EntidadDelSector) : Bool :=
  e.enPresupuestoGeneral && (e.delSector || e.unicoFinDelSector) && !e.educacionSuperior

/-- Art. 80.3: se incluyen "las asignaciones de entidades que tengan como único fin la atención en
salud", y "No se podrá incluir entidades del sistema de salud que no formen parte del
Presupuesto General del Estado." -/
def computaEnSalud (e : EntidadDelSector) : Bool :=
  e.enPresupuestoGeneral && (e.delSector || e.unicoFinDelSector)

/-- El gasto de salud del seguro social no cuenta para el piso: el seguro está fuera del
Presupuesto General (Art. 77). -/
theorem seguro_social_no_computa (e : EntidadDelSector)
    (h : e.enPresupuestoGeneral = formaParteDelPresupuestoGeneral true false false false) :
    computaEnSalud e = false := by
  simp [computaEnSalud, h, formaParteDelPresupuestoGeneral]

/-- Una universidad no suma en el piso de educación. -/
example : computaEnEducacion ⟨true, true, false, true⟩ = false := by decide

inductive SectorProtegido where
  | educacion
  | salud
  deriving Repr, DecidableEq

/-- Art. 80.4: la asignación constitucional es de "mínimo seis por ciento (6%) del Producto
Interno Bruto para la educación inicial, básica y bachillerato; o, mínimo cuatro por ciento (4%)
del Producto Interno Bruto para el Sistema Nacional de Salud". -/
def metaPorcentual : SectorProtegido → Nat
  | .educacion => 6
  | .salud => 4

def alcanzaLaMeta (s : SectorProtegido) (asignacion pib : Nat) : Bool :=
  decide (pib * metaPorcentual s ≤ asignacion * 100)

/-- Art. 80.4: alcanzada la meta, la proforma siguiente permite "conservar al menos dicho
porcentaje en el año siguiente", y las asignaciones "sólo podrán reducirse nominalmente si en la
proforma del Presupuesto General del Estado presentada se prevé una caída del PIB nominal". Son
dos condiciones a la vez (I-1707). -/
def cumpleNoRegresion (s : SectorProtegido) (asignacionPrevia pibPrevio asignacion pib : Nat) :
    Bool :=
  alcanzaLaMeta s asignacion pib && (decide (asignacionPrevia ≤ asignacion) || decide (pib < pibPrevio))

/-- Con el PIB estable no hay reducción nominal, aunque la asignación quede sobre la meta. -/
example : cumpleNoRegresion .educacion 6500 100000 6200 100000 = false := by decide

/-- Si el PIB cae, la asignación puede bajar hasta el 6 % del nuevo PIB. -/
example : cumpleNoRegresion .educacion 6000 100000 5700 95000 = true := by decide
example : cumpleNoRegresion .educacion 6000 100000 5699 95000 = false := by decide

/-- La no regresión nunca deja caer la asignación bajo la meta. -/
theorem no_regresion_conserva_la_meta (s : SectorProtegido) (ap pp a p : Nat)
    (h : cumpleNoRegresion s ap pp a p = true) : alcanzaLaMeta s a p = true := by
  simp only [cumpleNoRegresion, Bool.and_eq_true] at h
  exact h.1

/-! ## Arts. 90.1 y 91: empresas públicas -/

inductive EntidadQueCubre where
  | empresaPublicaNacional
  | bancoCentral
  | empresaPublicaDeGad
  | otraEntidad
  deriving Repr, DecidableEq

/-- Art. 90.1: "Las empresas públicas nacionales y el Banco Central del Ecuador, podrán realizar
operaciones de hedging o cobertura sobre el precio de commodities". Nadie más está facultado. -/
def puedeContratarCobertura : EntidadQueCubre → Bool
  | .empresaPublicaNacional | .bancoCentral => true
  | _ => false

/-- Art. 90.1: "La no ejecución de una cobertura no supondrá un perjuicio para el estado por el
valor pagado para su contratación." Perjuicio que se puede imputar por una prima pagada. -/
def perjuicioPorCobertura (_primaPagada : Nat) (_seEjecuto : Bool) : Nat := 0

/-- Art. 91: los recursos de las empresas públicas nacionales entran al Presupuesto General "una
vez descontados los costos inherentes a cada actividad y las inversiones y reinversiones
necesarias para el cumplimiento de la finalidad de cada empresa." -/
def aporteAlPresupuestoGeneral (ingresos costos inversiones : Nat) : Nat :=
  ingresos - (costos + inversiones)

/-- `innumerado-tras-91-1`: son excedentes los valores generados "como superávit una vez que se
encuentren cubiertos todos los costos y gastos de la empresa, así como las obligaciones por
pagar". -/
def excedente (ingresos costosYGastos obligacionesPorPagar : Nat) : Nat :=
  ingresos - (costosYGastos + obligacionesPorPagar)

/-- `innumerado-tras-91-1`: "Los excedentes que no hayan sido invertidos o reinvertidos, o que no
se estime hacerlos se transferirán al Presupuesto General del Estado." -/
def excedenteTransferible (excedenteTotal invertidoOPorInvertir : Nat) : Nat :=
  excedenteTotal - invertidoOPorInvertir

/-- Lo que se transfiere y lo que se reinvierte suman el excedente. -/
theorem excedente_se_reparte (e i : Nat) (h : i ≤ e) : excedenteTransferible e i + i = e :=
  Nat.sub_add_cancel h

/-- Sin obligaciones por pagar, el excedente transferible es el aporte del Art. 91. -/
theorem excedente_conforme_art91 (ing c inv : Nat) :
    excedenteTransferible (excedente ing c 0) inv = aporteAlPresupuestoGeneral ing c inv := by
  simp only [excedenteTransferible, excedente, aporteAlPresupuestoGeneral]
  omega

/-- Una fecha del calendario, como mes y día, no pasa de otra. -/
def noDespuesDe (mes dia mesLimite diaLimite : Nat) : Bool :=
  decide (mes * 100 + dia ≤ mesLimite * 100 + diaLimite)

/-- `innumerado-tras-91-1`: las empresas de la Función Ejecutiva reportan la información del
ejercicio anterior "al ente rector de las finanzas públicas hasta el 31 de marzo del año en
curso." -/
def reporteDeExcedentesEnPlazo (mes dia : Nat) : Bool := noDespuesDe mes dia 3 31

example : reporteDeExcedentesEnPlazo 3 31 = true := by decide
example : reporteDeExcedentesEnPlazo 4 1 = false := by decide

/-! ## Art. 94: gasto tributario -/

/-- Art. 94: gasto tributario son los recursos que el Estado "deja de percibir debido a la
deducción, exención, entre otros mecanismos, de tributos directos o indirectos". Diferencia
entre el tributo sin el beneficio y el tributo con él. -/
def gastoTributario (sinBeneficio conBeneficio : Nat) : Nat := sinBeneficio - conBeneficio

/-- Art. 94: "Para la creación de nuevos gastos tributarios se deberá contar con la proyección de
la cuantificación de dichos gastos." -/
def puedeCrearseGastoTributario (hayProyeccion : Bool) : Bool := hayProyeccion

example : gastoTributario 1500 1200 = 300 := by decide

end LeyesEcuador.Coplafip
