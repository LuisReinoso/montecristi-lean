import LeyesEcuador.COA.CoaFacilidadesDePago
import LeyesEcuador.CodigoTributario.Coactiva
import LeyesEcuador.Constitucion.Garantias

/-!
# Embargo y avalúo (Código Orgánico Administrativo, Arts. 282 a 298)

Autor: Daniel Sánchez

Cuándo se embarga, qué bienes van primero, qué pasa con lo que terceros deben a la persona deudora,
con un embargo judicial anterior y con el avalúo de lo embargado.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

/-! ## Arts. 282 y 283: cuándo y qué -/

/-- Respuesta de la persona deudora a la orden de pago inmediato. -/
structure RespuestaALaOrdenDePago where
  pago : Bool
  dimitioBienes : Bool
  /-- La dimisión es maliciosa o los bienes son inútiles para el remate. -/
  dimisionMaliciosaOInutil : Bool
  /-- Están fuera del país o son de difícil acceso. -/
  bienesDeDificilAcceso : Bool
  valorDeLosBienes : Nat
  credito : Nat
  deriving Repr, DecidableEq

/-- Art. 282: se ordena el embargo "Si la o el deudor no paga la deuda ni dimite bienes para el
embargo en el término dispuesto"; si "la dimisión de bienes es maliciosa o los bienes dimitidos por
la o el deudor son manifiestamente inútiles para alcanzar su remate"; si "se encuentran situados
fuera del país o en general, son de difícil acceso"; o "Si los bienes dimitidos no alcanzan a cubrir
el crédito". -/
def procedeEmbargarOtrosBienes (r : RespuestaALaOrdenDePago) : Bool :=
  !r.pago && (!r.dimitioBienes || r.dimisionMaliciosaOInutil || r.bienesDeDificilAcceso ||
    decide (r.valorDeLosBienes < r.credito))

/-- Quien dimite a tiempo bienes útiles, accesibles y suficientes escoge lo que se le embarga. -/
theorem dimitir_bien_evita_otro_embargo (v c : Nat) (h : c ≤ v) :
    procedeEmbargarOtrosBienes ⟨false, true, false, false, v, c⟩ = false := by
  simp only [procedeEmbargarOtrosBienes, Bool.not_false, Bool.true_and, Bool.not_true,
    Bool.false_or, decide_eq_false_iff_not]
  omega

/-- Un bien embargable. Los números van de menor a mayor preferencia. -/
structure BienEmbargable where
  conMedidaCautelar : Bool
  liquidez : Nat
  /-- Qué tan simple es ejecutarlo. -/
  sencillez : Nat
  facilidadDeRemate : Nat
  deriving Repr, DecidableEq

/-- Art. 283: se prefieren, en su orden, "Los bienes sobre los que se haya ejecutado una medida
cautelar", "Los de mayor liquidez a los de menor", "Los que requieran de menores exigencias para la
ejecución" y "Los que mayor facilidad ofrezcan para su remate o transferencia". Cada criterio
desempata al anterior. -/
def seEmbargaAntes (a b : BienEmbargable) : Bool :=
  if a.conMedidaCautelar ≠ b.conMedidaCautelar then a.conMedidaCautelar
  else if a.liquidez ≠ b.liquidez then decide (b.liquidez < a.liquidez)
  else if a.sencillez ≠ b.sencillez then decide (b.sencillez < a.sencillez)
  else decide (b.facilidadDeRemate < a.facilidadDeRemate)

/-- El bien que ya tenía una medida cautelar va primero, aunque haya otro más líquido. -/
theorem primero_el_que_ya_tiene_medida (a b : BienEmbargable) (ha : a.conMedidaCautelar = true)
    (hb : b.conMedidaCautelar = false) : seEmbargaAntes a b = true := by
  simp [seEmbargaAntes, ha, hb]

/-- Dos bienes no se anteceden el uno al otro. -/
theorem orden_sin_contradiccion (a b : BienEmbargable) (h : seEmbargaAntes a b = true) :
    seEmbargaAntes b a = false := by
  obtain ⟨am, al, as, af⟩ := a
  obtain ⟨bm, bl, bs, bf⟩ := b
  simp only [seEmbargaAntes] at *
  by_cases h1 : am = bm <;> by_cases h2 : al = bl <;> by_cases h3 : as = bs <;>
    simp_all [eq_comm] <;> omega

/-! ## Art. 285: certificado del registro -/

/-- Art. 285: el certificado se da "en un término de tres días, bajo la prevención de ser multado con
el 10% de un salario básico unificado del trabajador en general por cada día de retraso". `dias` son
los días hábiles que tardó. -/
def multaAlRegistrador (sbu dias : Nat) : Nat := (dias - 3) * porcentaje 10 sbu

/-- En 2026, tardar una semana hábil cuesta US$ 96,40. -/
example : (Acuerdos.salarioBasico 2026).map (multaAlRegistrador · 5) = some 9640 ∧
    multaAlRegistrador (usd 482) 3 = 0 := by decide

/-! ## Art. 287: embargo de créditos -/

/-- Lo que hizo quien le debe a la persona ejecutada, tras ser notificado del embargo. -/
structure DeudorDelEjecutado where
  notificacion : Nat
  /-- Día en que opuso una objeción admisible, si lo hizo. -/
  objecion : Option Nat
  pagoASuAcreedorDespues : Bool
  deriving Repr, DecidableEq

/-- Art. 287: quien debe a la persona ejecutada "es responsable solidario del pago de la obligación
si, dentro de tres días de la notificación, no opone objeción admisible o si el pago lo efectúa a su
acreedor con posterioridad a la notificación". Los tres días se cuentan como hábiles (I-2003). -/
def respondeSolidariamente (cal : COGEP.Calendario) (d : DeudorDelEjecutado) (hoy : Nat) : Bool :=
  let aTiempo := fun x => decide (x ≤ d.notificacion) || COGEP.enTermino cal 3 d.notificacion x
  d.pagoASuAcreedorDespues || (!aTiempo hoy && !((d.objecion.map aTiempo).getD false))

/-- Un arrendatario notificado el lunes que calla responde desde el viernes por la deuda de su
arrendador. Si objeta el jueves, no; y si después paga el arriendo a su arrendador, sí. -/
example : respondeSolidariamente (COGEP.semanaHabil []) ⟨0, none, false⟩ 3 = false ∧
    respondeSolidariamente (COGEP.semanaHabil []) ⟨0, none, false⟩ 4 = true ∧
    respondeSolidariamente (COGEP.semanaHabil []) ⟨0, some 3, false⟩ 4 = false ∧
    respondeSolidariamente (COGEP.semanaHabil []) ⟨0, some 3, true⟩ 4 = true := by decide

/-- El tiempo para objetar es el mismo del Código Tributario, Art. 169. -/
example : CodigoTributario.diasParaObjetarElEmbargoDeCredito = 3 := rfl

/-! ## Art. 288: dinero y valores -/

/-- Art. 288: el dinero embargado concluye la coactiva "siempre y cuando el valor sea suficiente para
cancelar el capital, sus intereses y costas. En caso contrario, continuará por la diferencia." Lo que
queda por cobrar. -/
def saldoTrasEmbargarDinero (capital intereses costas dinero : Nat) : Nat :=
  capital + intereses + costas - dinero

/-- Es la misma cuenta del Código Tributario. -/
theorem dinero_embargado_como_en_tributos (c i k d : Nat) :
    saldoTrasEmbargarDinero c i k d = CodigoTributario.saldoTrasEmbargoDeDinero c i k d := rfl

/-- Art. 288: si los valores no sirven para pagar, se negocian en la bolsa, y de no venderse "dentro
de treinta días", "se efectuará el remate en la forma común". Días hábiles (I-2003). -/
def diasParaVenderValores : Nat := 30

/-! ## Arts. 289 y 291: negocio embargado y allanamiento -/

/-- Art. 289: las cuentas de quien administra el negocio embargado se impugnan "dentro del término de
diez días desde la fecha en que hayan sido notificadas". Art. 291: lo aprehendido y sellado se abre
"dentro del término de tres días, con notificación a la o al deudor". -/
def terminoParaImpugnarCuentas : Nat := 10
def terminoParaAbrirLoSellado : Nat := 3

/-- Art. 291: el descerrajamiento va "previa autorización de allanamiento emitida por la o el
juzgador de contravenciones del lugar". -/
def descerrajamientoValido (seNieganAAbrir autorizacionDeAllanamiento : Bool) : Bool :=
  seNieganAAbrir && autorizacionDeAllanamiento

/-- La regla cumple la inviolabilidad del domicilio (Constitución, Art. 66, numeral 22). -/
theorem descerrajar_respeta_el_domicilio (n a : Bool) (h : descerrajamientoValido n a = true) :
    Constitucion.ingresoAlDomicilioPermitido false a false = true := by
  cases n <;> cases a <;> simp_all [descerrajamientoValido, Constitucion.ingresoAlDomicilioPermitido]

/-! ## Arts. 292 a 294: embargos que concurren -/

/-- Quién dispuso el embargo o la medida anterior. -/
inductive EmbargoAnteriorAlCoactivo where
  /-- Juzgado, y si su crédito tiene preferencia sobre el de la administración. -/
  | judicial (creditoPreferente : Bool)
  /-- Otra administración, y si su crédito es preferente. -/
  | administrativo (creditoPreferente : Bool)
  deriving Repr, DecidableEq

/-- Art. 292: el embargo judicial "no impide el embargo dispuesto por la o el ejecutor en el
procedimiento de ejecución coactiva", salvo cuando el crédito que lo originó "tenga derecho
preferente al que le corresponde a la administración pública". Art. 294: los de una administración
"con crédito preferente de conformidad con el régimen común, no pueden cancelarse por embargos
decretados posteriormente por otros órganos ejecutores". -/
def puedeEmbargarSobre : EmbargoAnteriorAlCoactivo → Bool
  | .judicial preferente | .administrativo preferente => !preferente

/-- Contra un crédito preferente, la administración pasa a ser tercera en el otro proceso. -/
theorem credito_preferente_gana :
    puedeEmbargarSobre (.judicial true) = false ∧ puedeEmbargarSobre (.judicial false) = true :=
  ⟨rfl, rfl⟩

/-- Art. 293: las medidas judiciales "subsisten no obstante el embargo practicado en el procedimiento
de ejecución coactiva", y "Realizado el remate", se consideran canceladas "por el ministerio de la
ley". -/
def medidaJudicialSubsiste (remateRealizado : Bool) : Bool := !remateRealizado

/-! ## Arts. 296 a 298: avalúo -/

/-- Art. 297: el informe se presenta en "un plazo, no mayor a cinco días, que podrá ser prorrogado
por una sola vez a petición de la o del perito, salvo casos especiales debidamente motivados". -/
def plazoDelPeritoValido (dias prorrogas : Nat) (laPidioElPerito casoEspecialMotivado : Bool) :
    Bool :=
  casoEspecialMotivado ||
    (decide (dias ≤ 5) && (decide (prorrogas = 0) || (decide (prorrogas = 1) && laPidioElPerito)))

example : plazoDelPeritoValido 5 1 true false = true ∧ plazoDelPeritoValido 5 2 true false = false ∧
    plazoDelPeritoValido 6 0 true false = false := by decide

/-- Art. 298: la persona deudora formula observaciones "en un término de tres días" y el ejecutor fija
el valor. "El criterio de las o los peritos no será vinculante para el órgano ejecutor." -/
def terminoParaObservarElAvaluo : Nat := 3

def avaluoDefinitivo (_pericial fijadoPorElEjecutor : Nat) : Nat := fijadoPorElEjecutor

end LeyesEcuador.COA
