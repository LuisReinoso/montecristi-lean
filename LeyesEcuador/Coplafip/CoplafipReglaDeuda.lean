import LeyesEcuador.Constitucion.FinanzasPublicas
import LeyesEcuador.Coplafip.CoplafipDeuda

/-!
# Regla de deuda y gasto permanente (COPLAFIP, innumerados 2 a 6 tras el Art. 177)

Autor: Daniel Sánchez

El límite del 40 % del PIB y su camino de reducción, los límites de los
gobiernos autónomos, y las condiciones para que una empresa pública o la
seguridad social se endeuden. El financiamiento de los egresos permanentes se
prueba igual al del Art. 286 de la Constitución.

Las disposiciones transitorias no tienen fila en el ledger. En el texto
consolidado siguen al Art. 180.
-/

namespace LeyesEcuador.Coplafip

open Constitucion

/-! ## Egresos permanentes con ingresos permanentes -/

/-- `innumerado-tras-177-2`: "los egresos permanentes se financiarán única y exclusivamente con
ingresos permanentes. No obstante, los ingresos permanentes pueden también financiar egresos no
permanentes." Y se pueden financiar con ingresos no permanentes "en las situaciones excepcionales
que prevé la Constitución de la República, para salud, educación y justicia, previa calificación
de la situación excepcional". -/
def financiamientoPermanenteValido (p : Presupuesto) (situacionCalificada : Bool) : Bool :=
  if situacionCalificada then cumpleArt286 p else reglaGeneral286 p

/-- Con la calificación es la excepción del Art. 286 de la Constitución, y sin ella su regla
general. Lo que esta ley permite siempre cabe en la Constitución. -/
theorem financiamiento_dentro_del_286 (p : Presupuesto) (c : Bool)
    (h : financiamientoPermanenteValido p c = true) : cumpleArt286 p = true := by
  cases c
  · exact general_implica_286 p h
  · exact h

/-- Déficit permanente de 10 explicado por salud: necesita la calificación. -/
example : financiamientoPermanenteValido ⟨100, 110, 40⟩ false = false ∧
    financiamientoPermanenteValido ⟨100, 110, 40⟩ true = true := by decide

inductive AmbitoFiscal where
  | estadoCentral
  | gobiernoAutonomo
  | seguridadSocial
  deriving Repr, DecidableEq

inductive QuienCalifica where
  | presidencia
  | maximaAutoridadNormativa
  | consejoDirectivo
  deriving Repr, DecidableEq

/-- `innumerado-tras-177-2`: la calificación es "realizada por la o el Presidente de la República. Y por
las máximas autoridades normativas de los Gobiernos Autónomos Descentralizados o de las entidades
de la Seguridad Social; en el ámbito de su competencia. Y por los consejos directivos en el caso de
las entidades de la seguridad social." Cada autoridad califica en su ámbito (I-1719). -/
def quienCalificaLaExcepcion : AmbitoFiscal → QuienCalifica
  | .estadoCentral => .presidencia
  | .gobiernoAutonomo => .maximaAutoridadNormativa
  | .seguridadSocial => .consejoDirectivo

/-! ## Regla de deuda -/

/-- `innumerado-tras-177-3`: para esta regla cuentan, además del endeudamiento público, "Los títulos
valores con vencimientos menores a trescientos sesenta (360) días", "Los derechos contractuales
originados o vinculados a operaciones ordinarias" y "Las obligaciones pendientes de pago del
ejercicio fiscal en curso", entre otras. La obligación del año en curso cuenta mientras no se
paga. -/
def cuentaEnLaReglaDeDeuda (o : Operacion) : Bool :=
  esEndeudamientoPublico o ||
    match o with
    | .tituloValor _ | .derechoContractualOrdinario _ | .pagadaEnElMismoEjercicio => true
    | _ => false

/-- Todo endeudamiento público cuenta en la regla. -/
theorem endeudamiento_cuenta (o : Operacion) (h : esEndeudamientoPublico o = true) :
    cuentaEnLaReglaDeDeuda o = true := by simp [cuentaEnLaReglaDeDeuda, h]

/-- El indicador es más amplio que el endeudamiento del Art. 123: emitir a 359 días evita el
trámite de la deuda, pero no baja el indicador. -/
theorem plazo_corto_no_esconde_deuda :
    esEndeudamientoPublico (.tituloValor 359) = false ∧
      cuentaEnLaReglaDeDeuda (.tituloValor 359) = true := by decide

/-- `innumerado-tras-177-3`: "El indicador del saldo se calculará en términos consolidados, deduciendo la
deuda y otras obligaciones entre entidades del sector público no financiero y Seguridad
Social". -/
def saldoConsolidado (saldoTotal entreEntidades : Nat) : Nat := saldoTotal - entreEntidades

/-- `innumerado-tras-177-3`: "El saldo consolidado de la deuda pública y otras obligaciones no podrá superar
el equivalente al 40% del PIB." Porcentaje del límite como parámetro. -/
def cumpleLimiteDeDeuda (porcentajeLimite saldo pib : Nat) : Bool :=
  decide (saldo * 100 ≤ pib * porcentajeLimite)

/-- La deuda con el seguro social no cuenta: es entre entidades del mismo conjunto. -/
example : cumpleLimiteDeDeuda 40 (saldoConsolidado 58000 10000) 120000 = true ∧
    cumpleLimiteDeDeuda 40 58000 120000 = false := by decide

/-- `innumerado-tras-177-3`: el endeudamiento neto anual es "la diferencia entre desembolsos y
amortizaciones de deuda pública", y puede ser negativo. -/
def endeudamientoNeto (desembolsos amortizaciones : Nat) : Int :=
  (desembolsos : Int) - (amortizaciones : Int)

/-- El saldo baja justamente cuando el endeudamiento neto es negativo. -/
theorem neto_negativo_baja_el_saldo (saldo d a : Nat) (h : a ≤ saldo + d) :
    saldo + d - a < saldo ↔ endeudamientoNeto d a < 0 := by
  unfold endeudamientoNeto; omega

example : endeudamientoNeto 7000 7500 = -500 := by decide

/-! ## Camino de reducción (Disposición Transitoria Vigésima Sexta) -/

/-- Disposición Transitoria Vigésima Sexta (en el consolidado, después del Art. 180): hay que "reducir
progresivamente el indicador de deuda pública y otras obligaciones, hasta el límite establecido en
el artículo respectivo, considerando los siguientes límites: i. 57% del PIB hasta el año 2025; ii.
45% del PIB hasta el año 2030; y, iii. 40% del PIB hasta el año 2032 y en adelante." Cada año es la
fecha en que la meta tiene que estar cumplida, y la meta rige hasta la siguiente (I-1714). Antes de
2025 no hay porcentaje exigible. -/
def limiteDeDeudaEnElAnio (anio : Nat) : Option Nat :=
  if anio < 2025 then none
  else if anio < 2030 then some 57
  else if anio < 2032 then some 45
  else some 40

example : [2024, 2025, 2029, 2030, 2031, 2032, 2050].map limiteDeDeudaEnElAnio =
    [none, some 57, some 57, some 45, some 45, some 40, some 40] := by decide

/-- El límite nunca sube con los años. -/
theorem limite_no_sube (a b x y : Nat) (hab : a ≤ b) (ha : limiteDeDeudaEnElAnio a = some x)
    (hb : limiteDeDeudaEnElAnio b = some y) : y ≤ x := by
  unfold limiteDeDeudaEnElAnio at ha hb
  split at ha <;> split at hb <;> (try simp at ha) <;> (try simp at hb) <;>
    (try split at ha) <;> (try split at hb) <;> (try simp at ha) <;> (try simp at hb) <;>
    (try split at ha) <;> (try split at hb) <;> simp_all <;> omega

/-- Desde 2032 el camino llega al 40 % del innumerado y ahí se queda. -/
theorem camino_llega_al_cuarenta (a : Nat) (h : 2032 ≤ a) : limiteDeDeudaEnElAnio a = some 40 := by
  unfold limiteDeDeudaEnElAnio
  split
  · omega
  · split
    · omega
    · split
      · omega
      · rfl

def cumpleReglaDeDeuda (anio saldo pib : Nat) : Bool :=
  match limiteDeDeudaEnElAnio anio with
  | none => true
  | some p => cumpleLimiteDeDeuda p saldo pib

/-- Una deuda del 50 % del PIB cumple en 2029 y deja de cumplir en 2030. -/
example : cumpleReglaDeDeuda 2029 50 100 = true ∧ cumpleReglaDeDeuda 2030 50 100 = false := by
  decide

/-! ## Gobiernos autónomos -/

/-- Límites de un GAD en porcentaje de sus ingresos totales sin endeudamiento. -/
structure LimitesDeGad where
  saldo : Nat
  servicio : Nat
  deriving Repr, DecidableEq

/-- `innumerado-tras-177-4`: la relación entre el saldo de la deuda y los ingresos "no deberá ser superior al
doscientos por ciento (200%)", y el servicio anual "no deberá superar el veinte y cinco por ciento
(25%) de los ingresos totales anuales sin incluir endeudamiento." Si los recursos "se destinen a
proyectos de agua potable, alcantarillado y manejo integral de desechos sólidos, estos límites
podrán incrementarse en los numerales 1 y 2 a 300% y 40% respectivamente." (I-1715) -/
def limitesDeGad (paraAguaAlcantarilladoODesechos : Bool) : LimitesDeGad :=
  if paraAguaAlcantarilladoODesechos then ⟨300, 40⟩ else ⟨200, 25⟩

structure FinanzasDeGad where
  /-- Ingresos totales anuales, con endeudamiento incluido. -/
  ingresosTotales : Nat
  /-- Parte de esos ingresos que viene de endeudamiento. -/
  ingresosPorDeuda : Nat
  saldoDeDeuda : Nat
  /-- Amortización e intereses del año. -/
  amortizacion : Nat
  intereses : Nat
  deriving Repr, DecidableEq

def FinanzasDeGad.base (f : FinanzasDeGad) : Nat := f.ingresosTotales - f.ingresosPorDeuda

def FinanzasDeGad.cumple (f : FinanzasDeGad) (sanitario : Bool) : Bool :=
  decide (f.saldoDeDeuda * 100 ≤ f.base * (limitesDeGad sanitario).saldo) &&
    decide ((f.amortizacion + f.intereses) * 100 ≤ f.base * (limitesDeGad sanitario).servicio)

/-- Quien cumple los límites ordinarios cumple los ampliados. -/
theorem ordinario_implica_ampliado (f : FinanzasDeGad) (h : f.cumple false = true) :
    f.cumple true = true := by
  simp only [FinanzasDeGad.cumple, limitesDeGad, Bool.and_eq_true, decide_eq_true_eq] at *
  simp at *
  omega

/-- Los dos límites son independientes: una deuda pequeña con un servicio alto incumple. -/
example : (⟨100, 0, 50, 20, 6⟩ : FinanzasDeGad).cumple false = false := by decide

/-- Endeudarse no agranda la base: 100 de ingresos propios soportan 200 de deuda aunque el
presupuesto llegue a 180. -/
example : (⟨180, 80, 200, 15, 10⟩ : FinanzasDeGad).cumple false = true ∧
    (⟨180, 80, 201, 15, 10⟩ : FinanzasDeGad).cumple false = false := by decide

/-- `innumerado-tras-177-4`: "Se prohíbe a las instituciones públicas y privadas conceder créditos a los
Gobiernos Autónomos Descentralizados que sobrepasen estos límites o que por efecto del crédito que
se solicite los sobrepasen." `servicioNuevo` es lo que el crédito suma al servicio anual. -/
def puedeRecibirCredito (f : FinanzasDeGad) (credito servicioNuevo : Nat) (sanitario : Bool) : Bool :=
  f.cumple sanitario && FinanzasDeGad.cumple
    { f with saldoDeDeuda := f.saldoDeDeuda + credito, amortizacion := f.amortizacion + servicioNuevo }
    sanitario

/-- Un municipio en 190 % puede tomar 10 y no 11, salvo que sea para agua potable. -/
example :
    let f : FinanzasDeGad := ⟨100, 0, 190, 10, 5⟩
    puedeRecibirCredito f 10 1 false = true ∧ puedeRecibirCredito f 11 1 false = false ∧
      puedeRecibirCredito f 11 1 true = true := by decide

/-- `innumerado-tras-177-4`: los GAD "que sobrepasen los límites de este artículo deberán someterse a un plan
de fortalecimiento y sostenibilidad fiscal que será aprobado por el ente rector de las finanzas
públicas." -/
def gadRequierePlan (f : FinanzasDeGad) (sanitario : Bool) : Bool := !f.cumple sanitario

theorem con_plan_no_hay_credito (f : FinanzasDeGad) (c s : Nat) (b : Bool)
    (h : gadRequierePlan f b = true) : puedeRecibirCredito f c s b = false := by
  simp only [gadRequierePlan, Bool.not_eq_true'] at h
  simp [puedeRecibirCredito, h]

/-! ## Empresas públicas -/

inductive EmpresaSobreElLimite where
  | nacional
  | deUniversidadPublica
  | deGobiernoAutonomo
  | mancomunada
  deriving Repr, DecidableEq

inductive QuienApruebaElPlan where
  | enteRector
  | organoLegislativoDelGad
  /-- Cada uno de los órganos que crearon la empresa. -/
  | organosCreadores
  deriving Repr, DecidableEq

/-- `innumerado-tras-177-5`: el plan lo aprueba "El ente rector de las finanzas públicas para el caso de las
empresas públicas nacionales y las que correspondan a las universidades públicas"; "El órgano
legislativo del correspondiente Gobierno Autónomo Descentralizado titular de la empresa pública";
o "Cada uno de los órganos responsables de la creación de cada empresa pública", en las
mancomunadas. -/
def quienApruebaElPlan : EmpresaSobreElLimite → QuienApruebaElPlan
  | .nacional | .deUniversidadPublica => .enteRector
  | .deGobiernoAutonomo => .organoLegislativoDelGad
  | .mancomunada => .organosCreadores

/-- `innumerado-tras-177-5`: "Se prohíbe a las instituciones públicas y privadas conceder créditos a las
empresas públicas que sobrepasen estos límites o que por efecto del crédito que se solicite los
sobrepasen." El límite de cada empresa lo fija el ente rector o el nivel de gobierno. -/
def empresaPuedeRecibirCredito (saldo credito limite : Nat) : Bool :=
  decide (saldo + credito ≤ limite)

example : empresaPuedeRecibirCredito 80 21 100 = false := by decide

/-! ## Seguridad social -/

/-- `innumerado-tras-177-6`: la seguridad social se endeuda solo si el fondo "demuestre tener capacidad de
pago y que la operación de endeudamiento no comprometa el normal funcionamiento y otorgamiento de
prestaciones", y "Se prohíbe la contratación de deuda pública para financiar los costos y gastos
permanentes relacionados a las prestaciones de la Seguridad Social." -/
def seguridadSocialPuedeEndeudarse (capacidadDePago comprometePrestaciones
    paraGastoPermanente : Bool) : Bool :=
  capacidadDePago && !comprometePrestaciones && !paraGastoPermanente

/-- Las pensiones no se pagan con deuda, aunque el fondo tenga capacidad de pago. -/
theorem pensiones_sin_deuda (c p : Bool) :
    seguridadSocialPuedeEndeudarse c p true = false := by simp [seguridadSocialPuedeEndeudarse]

end LeyesEcuador.Coplafip
