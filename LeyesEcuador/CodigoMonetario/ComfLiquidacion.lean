import LeyesEcuador.CodigoMonetario.ComfChequesAcciones
import LeyesEcuador.CodigoMonetario.ComfSeguroDepositos
import LeyesEcuador.CodigoMonetario.ComfSupervision

/-!
# Exclusión de activos y liquidación (Código Orgánico Monetario y Financiero, Arts. 291, 292, 294, 296 a 298, 300 a 302, 304, 307, 308, 310, 312 a 314 y 364)

Autor: Daniel Sánchez

El camino de una entidad inviable: la suspensión de operaciones, los quince días
para pasar activos y pasivos a otra entidad y la liquidación. También quién puede
pedir una liquidación voluntaria, cuánto dura, qué acciones se paran y desde cuándo
dejan de correr los intereses.

El orden de pago a los acreedores está en `ComfSeguroDepositos.lean` (Art. 315) y las
causales con número, en `ComfSolvencia.lean` (Art. 303).
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Arts. 291, 292 y 304: inviabilidad y resolución -/

/-- Art. 291: "Es la entidad del sistema financiero nacional que incurre en una o varias
causales de liquidación forzosa." Se recibe si cada causal del Art. 303 se cumple. -/
def entidadInviable (causales : List Bool) : Bool := causales.any id

/-- Una sola causal basta: solvencia del 4 % frente a un mínimo del 9 %. -/
example : entidadInviable [causalSolvencia 400 900, causalAportesImpagos 0] = true := by decide

/-- Resolución que corresponde a una entidad. -/
inductive ResolucionDeControl where
  | ninguna
  /-- Art. 292: "la suspensión de operaciones, la exclusión y transferencia de activos y
  pasivos". -/
  | suspensionYExclusion
  | liquidacionForzosa
  deriving Repr, DecidableEq

/-- Art. 292: "en forma previa a declarar la liquidación forzosa de una entidad financiera
inviable" se dispone la suspensión y la exclusión. Art. 304: si "no fuera posible o factible
implementar un proceso de exclusión y transferencia de activos y pasivos", se emite "la
resolución de liquidación forzosa de la entidad". -/
def resolucionQueCorresponde (causales : List Bool) (exclusionFactible : Bool) :
    ResolucionDeControl :=
  if !entidadInviable causales then .ninguna
  else if exclusionFactible then .suspensionYExclusion
  else .liquidacionForzosa

/-- Sin causal no hay suspensión ni liquidación forzosa. -/
theorem sin_causal_sin_resolucion {cs : List Bool} (h : entidadInviable cs = false) (f : Bool) :
    resolucionQueCorresponde cs f = .ninguna := by
  simp [resolucionQueCorresponde, h]

/-- Art. 292: la suspensión "entrará en vigencia a partir de la fecha de su expedición". Art.
308: "La resolución de liquidación regirá a partir de la fecha de su expedición, sin perjuicio
de su publicación en el Registro Oficial." La publicación no cambia nada. -/
def resolucionRige (expedicion : CodigoCivil.Fecha) (_publicacion : Option CodigoCivil.Fecha)
    (hoy : CodigoCivil.Fecha) : Bool :=
  decide (expedicion.ordinal ≤ hoy.ordinal)

/-- Rige el mismo día, aunque no se haya publicado. -/
theorem rige_sin_publicar (e : CodigoCivil.Fecha) (p : Option CodigoCivil.Fecha) :
    resolucionRige e p e = true := by simp [resolucionRige]

/-- Art. 294: desde la fecha de la resolución de suspensión "se pierden los derechos de sus
accionistas o socios y cesan automáticamente en sus funciones los administradores, sin lugar
a reclamo e indemnización alguna". Si conservan sus derechos y cargos. -/
def accionistasYAdministradoresEnFunciones (suspension : Option CodigoCivil.Fecha)
    (hoy : CodigoCivil.Fecha) : Bool :=
  match suspension with
  | none => true
  | some f => !resolucionRige f none hoy

example : accionistasYAdministradoresEnFunciones (some ⟨2026, 9, 4⟩) ⟨2026, 9, 4⟩ = false := by decide

/-- Indemnización por la cesación (Art. 294): ninguna, aunque haya relación de
dependencia. -/
def indemnizacionPorCesacion (_enRelacionDeDependencia : Bool) : Nat := 0

/-! ## Arts. 296 y 298: exclusión y transferencia -/

/-- Balance de una entidad. -/
structure BalanceDeEntidad where
  activos : Nat
  pasivos : Nat
  deriving Repr, DecidableEq

/-- Art. 296, numeral 3: "La transferencia de los activos excluidos a otra entidad financiera
viable, junto con pasivos por igual valor." Lo que queda en la entidad inviable. -/
def trasLaTransferencia (b : BalanceDeEntidad) (monto : Nat) : BalanceDeEntidad :=
  { activos := b.activos - monto, pasivos := b.pasivos - monto }

/-- Como salen activos y pasivos por el mismo valor, el déficit de la entidad no cambia. -/
theorem transferencia_conserva_deficit (b : BalanceDeEntidad) {m : Nat} (ha : m ≤ b.activos)
    (hp : m ≤ b.pasivos) :
    (trasLaTransferencia b m).activos + b.pasivos = (trasLaTransferencia b m).pasivos + b.activos := by
  simp only [trasLaTransferencia]
  omega

/-- Qué sigue al proceso de exclusión. -/
inductive TrasLaExclusion where
  | enCurso
  /-- Art. 298: liquidación "así como de sus activos y pasivos no transferidos". -/
  | liquidacionDelResto
  /-- Art. 298: liquidación "así como de la totalidad de sus activos y pasivos". -/
  | liquidacionTotal
  deriving Repr, DecidableEq

/-- Art. 296: el proceso se implementa "dentro del plazo de quince días contados a partir de
la fecha de la resolución de suspensión de operaciones"; si no se concretan los acuerdos, "el
organismo de control dispondrá la liquidación forzosa". Art. 298: haya culminado
satisfactoriamente o no, "se procederá a la liquidación forzosa de la entidad financiera". -/
def trasLaExclusion (culminoConExito : Bool) (diasDesdeLaSuspension : Nat) : TrasLaExclusion :=
  if culminoConExito then .liquidacionDelResto
  else if diasDesdeLaSuspension ≤ 15 then .enCurso
  else .liquidacionTotal

/-- Pasados los quince días, toda entidad suspendida se liquida. -/
theorem suspendida_siempre_se_liquida (e : Bool) {d : Nat} (h : 15 < d) :
    trasLaExclusion e d ≠ .enCurso := by
  have h' : ¬ d ≤ 15 := by omega
  cases e <;> simp [trasLaExclusion, h']

/-- Lo que entra a la liquidación: todo o lo que no se transfirió. -/
def balanceEnLiquidacion (b : BalanceDeEntidad) (transferido : Nat) : TrasLaExclusion → BalanceDeEntidad
  | .liquidacionDelResto => trasLaTransferencia b transferido
  | _ => b

/-- Una entidad con 100 de activos y 130 de pasivos que transfiere 80: a la liquidación pasan
20 y 50. El déficit sigue en 30. -/
example : balanceEnLiquidacion ⟨100, 130⟩ 80 (trasLaExclusion true 10) = ⟨20, 50⟩ := by decide

/-! ## Arts. 297 y 313: acciones contra la entidad -/

/-- Art. 313: resuelta la suspensión o la liquidación no se inician procesos ni ejecuciones "a
causa de las obligaciones contraídas con anterioridad a la fecha en que se resolvió la
suspensión de operaciones", "excepto las hipotecas constituidas por la institución financiera
a favor de terceros, en garantía de operaciones hasta por el monto, por persona natural o
jurídica, equivalente a doscientos salarios básicos unificados". Monto garantizado a esa persona. -/
def accionPermitida (suspendida obligacionAnterior esHipotecaDeTercero : Bool)
    (monto salarioBasico : Nat) : Bool :=
  !suspendida || !obligacionAnterior ||
    (esHipotecaDeTercero && decide (monto ≤ 200 * salarioBasico))

/-- Con el salario básico de 2026 (US$ 482), la excepción llega a US$ 96.400. -/
example : accionPermitida true true true (usd 96400) (usd 482) = true ∧
    accionPermitida true true true (usd 96401) (usd 482) = false := by decide

/-- Un acreedor común no puede demandar, por pequeña que sea la deuda. -/
theorem acreedor_comun_no_demanda (m s : Nat) : accionPermitida true true false m s = false := rfl

/-- Art. 297: "No podrán iniciarse o proseguirse acciones administrativas o judiciales sobre
los activos de la entidad financiera cuyas operaciones hayan sido suspendidas". No distingue la
fecha de la obligación. La excepción de las hipotecas del Art. 313 vale también aquí: ejecutar
una hipoteca es actuar sobre un activo (I-1461). -/
def accionSobreActivosPermitida (suspendida esHipotecaDeTercero : Bool)
    (monto salarioBasico : Nat) : Bool :=
  accionPermitida suspendida true esHipotecaDeTercero monto salarioBasico

/-- Lo que se permite sobre los activos también se permite contra la entidad. -/
theorem sobre_activos_es_mas_estricto (s o h : Bool) (m b : Nat)
    (hp : accionSobreActivosPermitida s h m b = true) : accionPermitida s o h m b = true := by
  cases o <;> simp_all [accionSobreActivosPermitida, accionPermitida]

/-- Una obligación posterior a la suspensión se puede demandar, pero no sobre los activos. -/
example : accionPermitida true false false 1 1 = true ∧
    accionSobreActivosPermitida true false 1 1 = false := by decide

/-- El tercero con una hipoteca de US$ 90.000 sí puede ejecutarla. -/
example : accionSobreActivosPermitida true true (usd 90000) (usd 482) = true := by decide

/-- Contra quién puede ir un acreedor de la entidad inviable. -/
inductive DemandadoPorAcreedor where
  | laLiquidacion
  | adquirenteDeActivos
  deriving Repr, DecidableEq

/-- Art. 297: "Los acreedores de la entidad financiera inviable no tendrán acción o derecho
alguno contra los adquirentes de los activos enajenados." Se cobra en la liquidación. -/
def acreedorTieneDerechoContra : DemandadoPorAcreedor → Bool
  | .laLiquidacion => true
  | .adquirenteDeActivos => false

/-- Art. 313: a pedido justificado del liquidador se puede cancelar la inscripción de las
ventas, daciones o aportes a patrimonios autónomos de bienes "de las empresas vinculadas a las
personas con propiedad patrimonial con influencia o administradores, celebrados con
posterioridad a la suspensión de operaciones". -/
def inscripcionCancelable (empresaVinculada pedidoJustificado : Bool)
    (suspension transferencia : CodigoCivil.Fecha) : Bool :=
  empresaVinculada && pedidoJustificado && decide (suspension.ordinal < transferencia.ordinal)

/-- La venta hecha antes de la suspensión no se toca. -/
example : inscripcionCancelable true true ⟨2026, 9, 4⟩ ⟨2026, 9, 3⟩ = false := by decide

/-! ## Art. 300: transferencia de activos -/

/-- Bien o derecho que se transfiere. -/
inductive ActivoTransferido where
  | bienRaiz
  | credito
  | otroBien
  deriving Repr, DecidableEq

/-- Art. 300: la tradición "operará de pleno derecho, sin necesidad de endosos, notificaciones
ni inscripciones, salvo en el caso de los bienes raíces". La transferencia de los activos de una
entidad que se liquida "se efectuará mediante escritura pública". -/
def activoTransferido (a : ActivoTransferido) (escrituraPublica inscrita : Bool) : Bool :=
  escrituraPublica && (a != .bienRaiz || inscrita)

example : activoTransferido .credito true false = true ∧
    activoTransferido .bienRaiz true false = false := by decide

/-! ## Arts. 301, 302 y 364: liquidación voluntaria -/

/-- Causas de una liquidación voluntaria. -/
inductive CausaVoluntaria where
  /-- Art. 301, numeral 1: "Por vencimiento del plazo de duración". -/
  | vencimientoDelPlazo
  /-- Art. 301, numeral 2: "Por fusión". -/
  | fusion
  /-- Art. 301, numeral 3: "Por conclusión de las actividades para las cuales se
  formaron". -/
  | conclusionDeActividades
  /-- Art. 301, numeral 4: "Por traslado del domicilio principal al extranjero". -/
  | trasladoAlExtranjero
  | acuerdoDeAccionistasOSocios
  /-- Art. 364: "El Presidente de la República mediante decreto ejecutivo, por razones de
  interés público, podrá disponer el cierre de las entidades del sector financiero
  público." -/
  | interesPublico
  deriving Repr, DecidableEq

/-- Art. 301: las cuatro causas numeradas sirven para todas; las privadas y las populares y
solidarias "también se liquidarán por acuerdo de los accionistas o socios"; las públicas,
"también por razones de interés público dispuestas por el Presidente de la República". -/
def causaVoluntariaAplica (s : SectorFinanciero) : CausaVoluntaria → Bool
  | .acuerdoDeAccionistasOSocios => s != .publico
  | .interesPublico => s == .publico
  | _ => true

/-- Art. 302: se aprueba si la entidad no está en causal forzosa, "que disponga de los recursos
necesarios para atender todas sus obligaciones financieras y no financieras" y si su
liquidación no afecta al sistema. Con causal forzosa o sin recursos "se negará la liquidación
voluntaria". -/
def liquidacionVoluntariaAprobable (s : SectorFinanciero) (causa : CausaVoluntaria)
    (causalesForzosas : List Bool) (recursos obligaciones : Nat) (afectaAlSistema : Bool) : Bool :=
  causaVoluntariaAplica s causa && !entidadInviable causalesForzosas &&
    decide (obligaciones ≤ recursos) && !afectaAlSistema

/-- Una entidad inviable no puede elegir la salida voluntaria. -/
theorem inviable_no_liquida_voluntariamente {cs : List Bool} (h : entidadInviable cs = true)
    (s : SectorFinanciero) (c : CausaVoluntaria) (r o : Nat) (a : Bool) :
    liquidacionVoluntariaAprobable s c cs r o a = false := by
  simp [liquidacionVoluntariaAprobable, h]

example : liquidacionVoluntariaAprobable .privado .acuerdoDeAccionistasOSocios [false] 100 90 false =
    true := by decide
example : liquidacionVoluntariaAprobable .privado .interesPublico [false] 100 90 false = false := by
  decide

/-! ## Arts. 307, 310 y 312: plazo, impugnación y liquidador -/

/-- Art. 307, numeral 4: el plazo de la liquidación "será de hasta tres (3) años, pudiendo ser
prorrogado por dos (2) años, previa solicitud debidamente sustentada por el liquidador y
autorizada por el Superintendente". Último día posible. -/
def finDeLaLiquidacion (resolucion : CodigoCivil.Fecha) (prorrogaAutorizada : Bool) :
    CodigoCivil.Fecha :=
  CodigoCivil.finPlazoAnios resolucion (if prorrogaAutorizada then 5 else 3)

/-- Art. 312: lo que no se liquidó pasa a un fideicomiso y "El fiduciario tendrá hasta dos (2)
años, contados desde la respectiva transferencia al fideicomiso, para enajenar los activos y
pagar los pasivos". -/
def finDelFideicomiso (transferencia : CodigoCivil.Fecha) : CodigoCivil.Fecha :=
  CodigoCivil.finPlazoAnios transferencia 2

/-- Si el traspaso ocurre el último día, una liquidación prorrogada puede tomar siete años. -/
example : finDelFideicomiso (finDeLaLiquidacion ⟨2026, 10, 1⟩ true) = ⟨2033, 10, 1⟩ := by decide

/-- Fiduciario de los remanentes. -/
inductive FiduciarioDeRemanentes where
  | corporacionFinancieraNacional
  | corporacionDeFinanzasPopularesYSolidarias
  deriving Repr, DecidableEq

/-- Art. 312: el fiduciario será "la Corporación Financiera Nacional B.P. o la Corporación de
Finanzas Populares y Solidarias, el primero para la banca privada y pública; y, el segundo para
la economía popular y solidaria". -/
def fiduciarioDeRemanentes : SectorFinanciero → FiduciarioDeRemanentes
  | .publico | .privado => .corporacionFinancieraNacional
  | .popularYSolidario => .corporacionDeFinanzasPopularesYSolidarias

/-- Art. 312: el liquidador no puede "adquirir, directa o indirectamente, los bienes de la
entidad financiera en liquidación. Esta prohibición se extiende al cónyuge, conviviente y
parientes dentro del cuarto grado de consanguinidad o segundo de afinidad." `none` es el propio
liquidador. -/
def puedeComprarBienesEnLiquidacion (esElLiquidador : Bool) (parentesco : Option Parentesco) :
    Bool :=
  !esElLiquidador &&
    match parentesco with
    | none => true
    | some p => !dentroDeGrados 4 2 p

example : puedeComprarBienesEnLiquidacion false (some (.consanguinidad 4)) = false := by decide
example : puedeComprarBienesEnLiquidacion false none = true := by decide

/-- Art. 310: "La interposición de un recurso o acción no suspenderá los efectos del acto de
liquidación de una entidad financiera." El acto deja de surtir efectos solo si la impugnación
se acepta en sede administrativa o en última instancia. -/
def liquidacionSurteEfectos (_impugnada aceptadaEnFirme : Bool) : Bool := !aceptadaEnFirme

/-- Art. 310: "Todos los actos celebrados por el liquidador en el ejercicio de sus funciones
serán válidos, excepto que se comprobase judicialmente dolo". Valen aunque se haya dejado sin
efecto la liquidación. -/
def actoDelLiquidadorValido (_liquidacionSinEfecto doloComprobado : Bool) : Bool := !doloComprobado

/-- Ganar el juicio contra la liquidación no deshace las ventas hechas de buena fe. -/
example : liquidacionSurteEfectos true true = false ∧ actoDelLiquidadorValido true false = true := by
  decide

/-! ## Art. 314: intereses y vencimientos -/

/-- Art. 314: los depósitos y deudas de la entidad, "a partir de la fecha de su liquidación
forzosa, no devengarán intereses frente a la masa de acreedores". Intereses simples (I-1420)
hasta el día que se mire; se cuentan los días anteriores a la liquidación. -/
def interesesFrenteALaMasa (capital tasaAnualPb diasHastaLaLiquidacion diasHastaHoy : Nat) : Nat :=
  interesPorDias capital tasaAnualPb (min diasHastaHoy diasHastaLaLiquidacion)

/-- Después de la liquidación el tiempo no suma. -/
theorem intereses_congelados (c t : Nat) {l h : Nat} (hh : l ≤ h) :
    interesesFrenteALaMasa c t l h = interesPorDias c t l := by
  simp [interesesFrenteALaMasa, Nat.min_eq_right hh]

/-- Art. 314: "Los créditos concedidos por una entidad financiera en proceso de liquidación
forzosa mantendrán los plazos y condiciones pactados originalmente. Sin embargo, los créditos
que tengan la calidad de vinculados se entenderán de plazo vencido." Días que faltan para
pagar. -/
def diasParaVencer (esVinculado : Bool) (pactados : Nat) : Nat := if esVinculado then 0 else pactados

/-- El crédito de un pariente cercano del administrador vence de inmediato. -/
example :
    diasParaVencer (vinculadoPorParentesco .conyugeOConviviente
      { administrador := true, apruebaCreditos := false, accionistaConInfluencia := false,
        participacionPb := 0 }) 720 = 0 := by decide

end LeyesEcuador.CodigoMonetario
