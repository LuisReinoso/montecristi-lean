import LeyesEcuador.Basico

/-!
# Límites de crédito, concentración y vinculados (Código Orgánico Monetario y Financiero, Arts. 210, 211, 212, 213, 215, 216, 341 y 450)

Autor: Daniel Sánchez

Cuánto puede prestar una entidad a un mismo sujeto (10 % o 20 % del
patrimonio técnico, y 200 % del patrimonio del deudor), qué operaciones no
cuentan, cuándo varias personas son un solo sujeto, quiénes son personas
vinculadas, el tope de los créditos a empleados, el cupo de las cooperativas
del segmento 1 y la exposición del Fondo de Liquidez.

Los montos van en centavos de dólar como `Nat` y las participaciones en puntos
básicos (1 % = 100). Las comparaciones con porcentajes se hacen multiplicando
en cruz, sin redondeo.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Arts. 210 a 212: límite por sujeto de crédito -/

/-- Operaciones que el Art. 211 exceptúa de los límites del Art. 210. -/
inductive OperacionCredito where
  /-- Operación activa o contingente ordinaria. -/
  | ordinaria
  /-- Numeral 1: financiamiento de exportaciones después del embarque, con
  crédito irrevocable de un banco del exterior de reconocida solvencia. -/
  | exportacionConCartaIrrevocable
  /-- Numeral 2: cartas de crédito confirmadas de importación y garantías con
  contragarantías suficientes. -/
  | cartaDeCreditoOContragarantia
  /-- Numeral 3: garantías por cuenta de entidades del exterior de reconocida
  solvencia. -/
  | garantiaDeEntidadExterior
  /-- Numeral 4: operaciones entre entidades financieras. -/
  | entreEntidadesFinancieras
  deriving Repr, DecidableEq

/-- Art. 211: "Se exceptúan de los límites determinados en el artículo
precedente de este Código las siguientes operaciones". -/
def cuentaParaLimite : OperacionCredito → Bool
  | .ordinaria => true
  | _ => false

/-- Monto de las operaciones con un sujeto que cuenta para el límite. -/
def exposicionComputable (operaciones : List (OperacionCredito × Nat)) : Nat :=
  ((operaciones.filter (fun o => cuentaParaLimite o.1)).map (·.2)).sum

/-- Art. 210: las entidades no podrán operar con una misma persona "por una
suma que exceda, en conjunto, el 10% del patrimonio técnico de la entidad. Este
límite se elevará al 20% si lo que excede del 10% corresponde a obligaciones
caucionadas con garantía de bancos nacionales o extranjeros de reconocida
solvencia o por garantías adecuadas". "En ningún caso la garantía adecuada
podrá tener un valor inferior al valor total del exceso." -/
def dentroDelLimitePatrimonioTecnico (patrimonioTecnico exposicion garantia : Nat) : Bool :=
  decide (exposicion * 100 ≤ patrimonioTecnico * 10) ||
    (decide (exposicion * 100 ≤ patrimonioTecnico * 20) &&
      decide (exposicion * 100 ≤ patrimonioTecnico * 10 + garantia * 100))

/-- Nadie pasa del 20 % del patrimonio técnico de la entidad, con o sin
garantías. -/
theorem nunca_mas_del_veinte {pt e g : Nat} (h : dentroDelLimitePatrimonioTecnico pt e g = true) :
    e * 100 ≤ pt * 20 := by
  simp only [dentroDelLimitePatrimonioTecnico, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  omega

/-- Sin garantías, el límite es el 10 %. -/
theorem sin_garantia_diez {pt e : Nat} (h : dentroDelLimitePatrimonioTecnico pt e 0 = true) :
    e * 100 ≤ pt * 10 := by
  simp only [dentroDelLimitePatrimonioTecnico, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  omega

/-- Con un patrimonio técnico de US$ 100 millones: US$ 10 millones sin garantía
caben; US$ 15 millones caben solo con US$ 5 millones de garantía adecuada. -/
example : dentroDelLimitePatrimonioTecnico (usd 100000000) (usd 10000000) 0 = true := by decide
example : dentroDelLimitePatrimonioTecnico (usd 100000000) (usd 15000000) (usd 4999999) = false :=
  by decide
example : dentroDelLimitePatrimonioTecnico (usd 100000000) (usd 15000000) (usd 5000000) = true :=
  by decide

/-- Art. 210, inciso segundo: el conjunto de las operaciones no puede exceder
"del doscientos por ciento (200%) del patrimonio del sujeto de crédito, salvo
que existiesen garantías adecuadas que cubran, en lo que excediese por lo menos
el ciento veinte por ciento (120%)". Art. 210, inciso tercero: este límite no
se aplica a las operaciones "con títulos emitidos por el Estado ecuatoriano y el
Banco Central del Ecuador". La garantía cubre el 120 % del exceso sobre el
200 % (I-1412). -/
def dentroDelLimitePatrimonioDeudor (patrimonioDeudor exposicion garantia : Nat)
    (titulosDelEstado : Bool) : Bool :=
  titulosDelEstado || decide (exposicion ≤ 2 * patrimonioDeudor) ||
    decide ((exposicion - 2 * patrimonioDeudor) * 120 ≤ garantia * 100)

/-- Un deudor con patrimonio de US$ 1 millón recibe hasta US$ 2 millones sin
garantía; US$ 2,5 millones piden US$ 600.000 de garantía. -/
example : dentroDelLimitePatrimonioDeudor (usd 1000000) (usd 2000000) 0 false = true := by decide
example : dentroDelLimitePatrimonioDeudor (usd 1000000) (usd 2500000) (usd 599999) false = false :=
  by decide
example : dentroDelLimitePatrimonioDeudor (usd 1000000) (usd 2500000) (usd 600000) false = true :=
  by decide

/-- Una operación con un sujeto cumple el Art. 210 si cumple los dos límites. -/
def cumpleArt210 (patrimonioTecnico patrimonioDeudor : Nat)
    (operaciones : List (OperacionCredito × Nat)) (garantiaExcesoEntidad garantiaExcesoDeudor : Nat)
    (titulosDelEstado : Bool) : Bool :=
  let e := exposicionComputable operaciones
  dentroDelLimitePatrimonioTecnico patrimonioTecnico e garantiaExcesoEntidad &&
    dentroDelLimitePatrimonioDeudor patrimonioDeudor e garantiaExcesoDeudor titulosDelEstado

/-- Las operaciones entre entidades financieras no consumen el límite. -/
example :
    exposicionComputable [(.ordinaria, 100), (.entreEntidadesFinancieras, 1000)] = 100 := by
  decide

/-- Más patrimonio técnico nunca saca a nadie del límite. -/
theorem limite_monotono_pt {pt pt' e g : Nat} (h : pt ≤ pt')
    (hl : dentroDelLimitePatrimonioTecnico pt e g = true) :
    dentroDelLimitePatrimonioTecnico pt' e g = true := by
  simp only [dentroDelLimitePatrimonioTecnico, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at *
  omega

/-- Art. 212: "Cuando se trate de un grupo financiero, los porcentajes previstos
en el artículo 210, se computarán sobre el patrimonio técnico consolidado del
grupo financiero." -/
def dentroDelLimiteGrupo (patrimonioTecnicoConsolidado exposicion garantia : Nat) : Bool :=
  dentroDelLimitePatrimonioTecnico patrimonioTecnicoConsolidado exposicion garantia

/-- El Art. 212 aplica los mismos porcentajes del Art. 210. -/
theorem grupo_mismos_porcentajes (pt e g : Nat) :
    dentroDelLimiteGrupo pt e g = dentroDelLimitePatrimonioTecnico pt e g := rfl

/-! ## Art. 213: un solo sujeto de crédito -/

/-- Art. 213, numeral 1: se presume un solo sujeto cuando las personas "Sean
accionistas directa o indirectamente en el 20% o más del capital de una misma
persona jurídica". Los numerales 2 a 4 llegan calificados. -/
def presuncionUnSoloSujeto (participacionPb : Nat) (otraCausal : Bool) : Bool :=
  decide (2000 ≤ participacionPb) || otraCausal

/-- Las exposiciones de las personas que forman un solo sujeto se suman antes
de aplicar el límite. -/
def exposicionDelSujeto (exposiciones : List Nat) : Nat := exposiciones.sum

/-- Repartir un crédito entre personas que son un solo sujeto no evita el
límite: cada parte está bajo el límite si el total lo está. -/
theorem partes_bajo_el_total (l : List Nat) (x : Nat) (h : x ∈ l) : x ≤ exposicionDelSujeto l := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [exposicionDelSujeto, List.sum_cons] at *
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := ih h'
      omega

/-! ## Art. 215: créditos a empleados -/

/-- Art. 215: los créditos a empleados que no pertenecen a la administración
están dentro de límites "que no podrán superar el equivalente a veinticinco
fracciones básicas exentas del impuesto a la renta, por cada persona". La
fracción básica vigente es un dato. -/
def creditoAEmpleadoPermitido (fraccionBasica deudaDelEmpleado : Nat) : Bool :=
  decide (deudaDelEmpleado ≤ 25 * fraccionBasica)

/-! ## Art. 216: personas vinculadas -/

/-- Relación de parentesco con una persona de referencia. -/
inductive Parentesco where
  | conyugeOConviviente
  | consanguinidad (grado : Nat)
  | afinidad (grado : Nat)
  deriving Repr, DecidableEq

/-- Art. 216, numerales 4 y 6: "Los cónyuges, los convivientes o los parientes
dentro del segundo grado de consanguinidad y los parientes hasta el primer
grado de afinidad". -/
def parienteCercano : Parentesco → Bool
  | .conyugeOConviviente => true
  | .consanguinidad g => decide (1 ≤ g) && decide (g ≤ 2)
  | .afinidad g => g == 1

/-- Art. 216, numeral 5: "Los parientes en tercer y cuarto grado de
consanguinidad y los parientes del segundo grado de afinidad". -/
def parienteLejano : Parentesco → Bool
  | .consanguinidad g => decide (3 ≤ g) && decide (g ≤ 4)
  | .afinidad g => g == 2
  | .conyugeOConviviente => false

/-- A quién se refiere el parentesco. -/
structure ReferenciaVinculo where
  /-- Es administrador de la entidad. -/
  administrador : Bool
  /-- Es funcionario que aprueba operaciones de crédito. -/
  apruebaCreditos : Bool
  /-- Es accionista con propiedad patrimonial con influencia. -/
  accionistaConInfluencia : Bool
  /-- Participación en el capital de la entidad, en puntos básicos. -/
  participacionPb : Nat
  deriving Repr

/-- Art. 216, numerales 4, 5 y 6: vínculo por parentesco con la persona de
referencia. -/
def vinculadoPorParentesco (p : Parentesco) (r : ReferenciaVinculo) : Bool :=
  (parienteCercano p && (r.accionistaConInfluencia || r.administrador || r.apruebaCreditos)) ||
    (parienteLejano p && (decide (1200 < r.participacionPb) || r.administrador))

/-- Art. 216, numeral 1: "Las personas naturales o jurídicas que posean,
directa o indirectamente, el 1% del capital suscrito y pagado de la entidad
financiera." -/
def vinculadoPorPropiedad (participacionPb : Nat) : Bool := decide (100 ≤ participacionPb)

/-- Art. 216, numerales 3 y 7: una persona jurídica es vinculada si los
administradores o quienes aprueban créditos poseen "más del 3% del capital de
dichas sociedades", o si sus cónyuges, convivientes o parientes cercanos
"posean acciones por un 3% o más del capital de dichas sociedades". -/
def vinculadaSociedad (pbDeAdministradores pbDeSusParientes : Nat) : Bool :=
  decide (300 < pbDeAdministradores) || decide (300 ≤ pbDeSusParientes)

/-- Art. 216, último inciso: "Para las entidades del sector financiero popular y
solidario, solo existirá vinculación en los numerales 3 y 7 del presente
artículo". -/
def vinculadaEnPopularYSolidario (pbDeAdministradores pbDeSusParientes : Nat)
    (superaCupo : Bool) : Bool :=
  vinculadaSociedad pbDeAdministradores pbDeSusParientes || superaCupo

/-- Para un administrador, todo pariente hasta el cuarto grado de
consanguinidad es vinculado. -/
theorem parientes_del_administrador (r : ReferenciaVinculo) (h : r.administrador = true)
    (g : Nat) (hg : 1 ≤ g ∧ g ≤ 4) :
    vinculadoPorParentesco (.consanguinidad g) r = true := by
  simp only [vinculadoPorParentesco, parienteCercano, parienteLejano, h, Bool.or_true,
    Bool.true_or, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- También lo es todo pariente hasta el segundo grado de afinidad. -/
theorem parientes_por_afinidad_del_administrador (r : ReferenciaVinculo)
    (h : r.administrador = true) (g : Nat) (hg : 1 ≤ g ∧ g ≤ 2) :
    vinculadoPorParentesco (.afinidad g) r = true := by
  have : g = 1 ∨ g = 2 := by omega
  rcases this with rfl | rfl <;>
    simp [vinculadoPorParentesco, parienteCercano, parienteLejano, h]

/-- El primo hermano (cuarto grado) de un accionista con 10 % no es vinculado;
el de uno con 13 % sí. -/
example :
    vinculadoPorParentesco (.consanguinidad 4)
      { administrador := false, apruebaCreditos := false, accionistaConInfluencia := true,
        participacionPb := 1000 } = false := by decide

example :
    vinculadoPorParentesco (.consanguinidad 4)
      { administrador := false, apruebaCreditos := false, accionistaConInfluencia := true,
        participacionPb := 1300 } = true := by decide

/-! ## Art. 450: cupo de crédito de las cooperativas del segmento 1 -/

/-- Art. 450: "El cupo de crédito para las cooperativas de ahorro y crédito del
segmento 1 en el caso de grupos no podrá ser superior al 10% del patrimonio
técnico; en el caso individual no podrá ser superior al 1% calculado al cierre
del ejercicio anual inmediato anterior al de la aprobación de los créditos."
Los dos cupos se miden con el patrimonio técnico de ese cierre (I-1413). -/
def cupoCooperativaSegmento1 (patrimonioTecnicoCierreAnterior totalGrupo individual : Nat) : Bool :=
  decide (totalGrupo * 100 ≤ patrimonioTecnicoCierreAnterior * 10) &&
    decide (individual * 100 ≤ patrimonioTecnicoCierreAnterior)

/-- El cupo de grupo cabe en el límite general del 10 % del Art. 210. -/
theorem cupo_grupo_dentro_del_210 {pt t i : Nat} (h : cupoCooperativaSegmento1 pt t i = true)
    (g : Nat) : dentroDelLimitePatrimonioTecnico pt t g = true := by
  simp only [cupoCooperativaSegmento1, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [dentroDelLimitePatrimonioTecnico, h.1]

/-! ## Art. 341: exposición del Fondo de Liquidez -/

/-- Art. 341: la exposición del Fondo de Liquidez con una entidad "no podrá
exceder del 30% de sus activos, ni del equivalente al 100% del patrimonio
técnico de esa entidad financiera". `activos` son los del Fondo (I-1426). -/
def exposicionFondoLiquidezPermitida (activos patrimonioTecnico exposicion : Nat) : Bool :=
  decide (exposicion * 100 ≤ activos * 30) && decide (exposicion ≤ patrimonioTecnico)

/-- Rige el menor de los dos topes. -/
example : exposicionFondoLiquidezPermitida 1000 200 250 = false := by decide
example : exposicionFondoLiquidezPermitida 1000 400 300 = true := by decide

end LeyesEcuador.CodigoMonetario
