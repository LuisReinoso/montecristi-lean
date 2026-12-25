import LeyesEcuador.CodigoCivil.Parentesco
import LeyesEcuador.Ninez.ConaPrincipios

/-!
# Patria potestad, tenencia y visitas (Código de la Niñez y Adolescencia, Arts. 98 a 125)

Autor: Daniel Sánchez

A quién se confía la patria potestad o la tenencia (Arts. 106 y 118), la autorización para salir del
país (Arts. 109 y 110), las causas de suspensión y de pérdida (Arts. 112 a 115) y las visitas (Arts.
122 a 125).

La Sentencia 28-15-IN/21 de la Corte Constitucional (24 de noviembre de 2021) expulsó del Art. 106
la preferencia por la madre de los numerales 2 y 4. El texto que publican las compilaciones todavía
la imprime. El modelo no la usa y Lean prueba que cambiar a la madre por el padre no cambia el
resultado.
-/

namespace LeyesEcuador.Ninez

open CodigoCivil (Consanguinidad)

/-! ## Art. 98: familia biológica -/

/-- Art. 98: "Se entiende por familia biológica la formada por el padre, la madre, sus
descendientes, ascendientes y colaterales hasta el cuarto grado de consanguinidad." El límite de
grado es el de la línea colateral (I-1907). -/
def familiaBiologica (c : Consanguinidad) : Bool :=
  decide (c.linea = .recta) || decide (c.grado ≤ 4)

/-- Los primos hermanos son familia biológica; el hijo de un primo hermano ya no. -/
example : familiaBiologica CodigoCivil.primosHermanos = true ∧ familiaBiologica ⟨2, 3⟩ = false ∧
    familiaBiologica ⟨5, 0⟩ = true := by decide

/-! ## Arts. 106 y 118: a quién se confía -/

inductive Progenitor where
  | madre
  | padre
  deriving Repr, DecidableEq

def Progenitor.otro : Progenitor → Progenitor
  | .madre => .padre
  | .padre => .madre

/-- Un caso de patria potestad o de tenencia. -/
structure CasoDePatriaPotestad where
  edadDelHijo : Nat
  /-- Está en alguna causa de privación del Art. 113 o falta. -/
  madreInhabilitada : Bool := false
  padreInhabilitado : Bool := false
  /-- Lo que acordaron los progenitores. -/
  acuerdo : Option Progenitor := none
  acuerdoPerjudicaAlHijo : Bool := false
  /-- A quién prefiere el hijo o la hija que puede expresar su opinión. -/
  opinion : Option Progenitor := none
  opinionManifiestamentePerjudicial : Bool := false
  /-- A quién escogería el juez según el interés superior, sin acuerdo válido. -/
  mejorSegunElJuez : Progenitor
  deriving Repr

/-- A quién confía el juez. -/
inductive Encargo where
  | a (p : Progenitor)
  | tutor
  deriving Repr, DecidableEq

/-- Elección cuando los dos progenitores son hábiles. -/
def eleccionEntreHabiles (c : CasoDePatriaPotestad) : Progenitor :=
  match c.opinion, esAdolescente c.edadDelHijo && !c.opinionManifiestamentePerjudicial with
  | some p, true => p
  | _, _ =>
    match c.acuerdo, c.acuerdoPerjudicaAlHijo with
    | some p, false => p
    | _, _ => c.mejorSegunElJuez

/-- Art. 106, numeral 1: "Se respetará lo que acuerden los progenitores siempre que ello no
perjudique los derechos del hijo o la hija". Numeral 5: "En ningún caso se encomendará esta potestad
al padre o madre que se encuentre en alguna de las causales de privación contempladas en el artículo
113". Numeral 6: "En caso de falta o de inhabilidad de ambos progenitores para el ejercicio de la
patria potestad, el Juez nombrará un tutor de acuerdo a las reglas generales." Inciso final: la
opinión de los adolescentes "será obligatoria para el Juez, a menos que sea manifiestamente
perjudicial para su desarrollo integral."

Sin acuerdo que sirva decide el juez por el interés superior: los numerales 2 y 4 preferían a la
madre y la Sentencia 28-15-IN/21 los dejó sin efecto (I-1908). La opinión del adolescente va antes
que el acuerdo de sus progenitores (I-1909). El Art. 118 usa las mismas reglas para la tenencia. -/
def confiarPatriaPotestad (c : CasoDePatriaPotestad) : Encargo :=
  match c.madreInhabilitada, c.padreInhabilitado with
  | true, true => .tutor
  | true, false => .a .padre
  | false, true => .a .madre
  | false, false => .a (eleccionEntreHabiles c)

/-- El mismo caso con la madre y el padre intercambiados. -/
def CasoDePatriaPotestad.intercambiado (c : CasoDePatriaPotestad) : CasoDePatriaPotestad where
  edadDelHijo := c.edadDelHijo
  madreInhabilitada := c.padreInhabilitado
  padreInhabilitado := c.madreInhabilitada
  acuerdo := c.acuerdo.map Progenitor.otro
  acuerdoPerjudicaAlHijo := c.acuerdoPerjudicaAlHijo
  opinion := c.opinion.map Progenitor.otro
  opinionManifiestamentePerjudicial := c.opinionManifiestamentePerjudicial
  mejorSegunElJuez := c.mejorSegunElJuez.otro

def Encargo.intercambiado : Encargo → Encargo
  | .a p => .a p.otro
  | .tutor => .tutor

/-- No hay preferencia por género: si se intercambian los datos de la madre y del padre, se
intercambia el resultado y nada más. Es lo que exige la Sentencia 28-15-IN/21. -/
theorem sin_preferencia_por_genero (c : CasoDePatriaPotestad) :
    confiarPatriaPotestad c.intercambiado = (confiarPatriaPotestad c).intercambiado := by
  rcases c with ⟨e, m, p, ac, acp, op, opp, j⟩
  cases m <;> cases p <;> try rfl
  simp only [confiarPatriaPotestad, eleccionEntreHabiles, CasoDePatriaPotestad.intercambiado,
    Encargo.intercambiado]
  cases op <;> cases ac <;> cases acp <;> cases (esAdolescente e && !opp) <;> rfl

/-- Nunca se confía a quien está en una causa de privación. -/
theorem nunca_al_inhabilitado (c : CasoDePatriaPotestad) :
    (c.madreInhabilitada = true → confiarPatriaPotestad c ≠ .a .madre) ∧
      (c.padreInhabilitado = true → confiarPatriaPotestad c ≠ .a .padre) := by
  constructor <;> intro h <;> simp only [confiarPatriaPotestad, h]
  · cases c.padreInhabilitado <;> simp
  · cases c.madreInhabilitada <;> simp

/-- La opinión de quien tiene entre doce y diecisiete años decide entre progenitores hábiles. -/
theorem opinion_del_adolescente_decide (c : CasoDePatriaPotestad) (p : Progenitor)
    (hm : c.madreInhabilitada = false) (hp : c.padreInhabilitado = false)
    (he : esAdolescente c.edadDelHijo = true) (ho : c.opinion = some p)
    (hn : c.opinionManifiestamentePerjudicial = false) : confiarPatriaPotestad c = .a p := by
  simp [confiarPatriaPotestad, eleccionEntreHabiles, hm, hp, he, ho, hn]

/-- Con un hijo de ocho años y sin acuerdo, el texto impreso del numeral 2 mandaba confiarlo a la
madre. Hoy el juez puede confiarlo al padre si eso conviene más al hijo. -/
example : confiarPatriaPotestad { edadDelHijo := 8, mejorSegunElJuez := .padre } = .a .padre := by
  decide

/-! ## Arts. 109 y 110: salida del país -/

/-- Con quién viaja. -/
inductive Compania where
  | ambosProgenitores
  | uno (p : Progenitor)
  | soloOConTerceros
  deriving Repr, DecidableEq

/-- Autorizaciones y estado de cada progenitor. -/
structure SalidaDelPais where
  compania : Compania
  autorizaLaMadre : Bool := false
  autorizaElPadre : Bool := false
  madrePrivada : Bool := false
  padrePrivado : Bool := false
  autorizaElJuez : Bool := false
  deriving Repr

/-- Un progenitor no impide el viaje si autoriza o si está privado de la patria potestad. -/
def SalidaDelPais.noFalta (s : SalidaDelPais) : Progenitor → Bool
  | .madre => s.autorizaLaMadre || s.madrePrivada
  | .padre => s.autorizaElPadre || s.padrePrivado

/-- Art. 109: quienes viajen "con uno de sus progenitores deben contar con la autorización del
otro." Si viajan solos o con terceros, "requieren la autorización de los dos progenitores, salvo que
uno de ellos esté privado de la patria potestad; o en su defecto, con la autorización del Juez." Y:
"No se requiere autorización cuando viajen en compañía de los dos progenitores".

La salvedad del progenitor privado se aplica también a quien viaja con el otro (I-1910). Si los dos
están privados, solo sirve la autorización del juez. -/
def puedeSalirDelPais (s : SalidaDelPais) : Bool :=
  match s.compania with
  | .ambosProgenitores => true
  | .uno p => s.autorizaElJuez || s.noFalta p.otro
  | .soloOConTerceros =>
    s.autorizaElJuez ||
      (s.noFalta .madre && s.noFalta .padre && !(s.madrePrivada && s.padrePrivado))

/-- La autorización del juez basta siempre. -/
theorem juez_basta (s : SalidaDelPais) (h : s.autorizaElJuez = true) :
    puedeSalirDelPais s = true := by
  cases hc : s.compania <;> simp [puedeSalirDelPais, hc, h]

example : puedeSalirDelPais { compania := .uno .madre } = false ∧
    puedeSalirDelPais { compania := .uno .madre, autorizaElPadre := true } = true ∧
    puedeSalirDelPais { compania := .soloOConTerceros, autorizaLaMadre := true } = false ∧
    puedeSalirDelPais
      { compania := .soloOConTerceros, autorizaLaMadre := true, padrePrivado := true } = true ∧
    puedeSalirDelPais
      { compania := .soloOConTerceros, madrePrivada := true, padrePrivado := true } = false := by
  decide

/-- Art. 110: el juez "la otorgará o denegará, con conocimiento de causa, en un plazo no mayor de
quince días." -/
def autorizacionJudicialATiempo (dias : Nat) : Bool := decide (dias ≤ 15)

/-- Art. 110, texto agregado por la Sentencia 71-23-IN/26: para niños extranjeros refugiados o
solicitantes de asilo, solos, separados o con un solo progenitor, en proceso de reasentamiento, "la
citación, o no, del o los padres que no han consentido o no puedan consentir la salida del país
dependerá del interés superior del niño." En los demás casos se cita. -/
def debeCitarseAlProgenitor (casoDeReasentamiento citarloConvieneAlNino : Bool) : Bool :=
  !casoDeReasentamiento || citarloConvieneAlNino

/-! ## Arts. 112, 113 y 114: suspensión y pérdida -/

/-- Lo que ha pasado con un progenitor. -/
inductive HechoDelProgenitor where
  | ausenciaInjustificada (meses dias : Nat)
  | maltrato (graveOReiterado : Bool)
  | contraLaIntegridadSexual
  | explotacion
  | interdiccion (porDemencia : Bool)
  | condenaEjecutoriadaConPrision
  | adiccionQuePoneEnPeligro
  | faltaDeInteres (meses dias : Nat)
  | incumplimientoDeDeberes (graveOReiterado : Bool)
  | mendicidad
  | incitaActosContraSuIntegridad
  | procedimientosParaModificarElSexo (condicionIntersexualYNecesario : Bool)
  | reinsercionFallida
  | faltaDeRecursosEconomicos
  deriving Repr, DecidableEq

inductive Consecuencia where
  | ninguna
  | suspension
  | privacion
  deriving Repr, DecidableEq

/-- Art. 112: causas de suspensión, como "Ausencia injustificada del progenitor por más de seis
meses" y "Privación de la libertad en virtud de sentencia condenatoria ejecutoriada". Art. 113:
causas de pérdida, como "Maltrato físico o psicológico, grave o reiterado, del hijo o hija",
"Interdicción por causa de demencia" y la "Manifiesta falta de interés en mantener con el hijo o
hija las relaciones parentales indispensables para su desarrollo integral, por un tiempo superior a
seis meses". Art. 114: "La circunstancia de carecer de suficientes recursos económicos no es causal
para limitar, suspender o privar al padre o a la madre de la patria potestad."

La gravedad del maltrato la fija el juez: el que no es grave ni reiterado puede dar lugar a la
suspensión del Art. 112, numeral 2. -/
def consecuenciaDelHecho : HechoDelProgenitor → Consecuencia
  | .ausenciaInjustificada m d => if masDeMeses 6 m d then .suspension else .ninguna
  | .maltrato g => if g then .privacion else .suspension
  | .contraLaIntegridadSexual => .privacion
  | .explotacion => .privacion
  | .interdiccion dem => if dem then .privacion else .suspension
  | .condenaEjecutoriadaConPrision => .suspension
  | .adiccionQuePoneEnPeligro => .suspension
  | .faltaDeInteres m d => if masDeMeses 6 m d then .privacion else .ninguna
  | .incumplimientoDeDeberes g => if g then .privacion else .ninguna
  | .mendicidad => .privacion
  | .incitaActosContraSuIntegridad => .suspension
  | .procedimientosParaModificarElSexo exc => if exc then .ninguna else .privacion
  | .reinsercionFallida => .privacion
  | .faltaDeRecursosEconomicos => .ninguna

/-- La pobreza no quita ni suspende la patria potestad. -/
theorem pobreza_no_es_causa : consecuenciaDelHecho .faltaDeRecursosEconomicos = .ninguna := rfl

/-- El mismo tiempo lleva a consecuencias distintas: seis meses y un día de ausencia injustificada
suspenden; seis meses y un día de manifiesta falta de interés quitan la patria potestad. -/
example : consecuenciaDelHecho (.ausenciaInjustificada 6 1) = .suspension ∧
    consecuenciaDelHecho (.faltaDeInteres 6 1) = .privacion ∧
    consecuenciaDelHecho (.faltaDeInteres 6 0) = .ninguna := by decide

/-- Art. 112: "Suspendida la patria potestad respecto de uno de los progenitores, la ejercerá el
otro que no se encuentre inhabilitado. Si ambos lo están, se dará al hijo o hija un tutor." -/
def quienLaEjerce (madreInhabilitada padreInhabilitado : Bool) (juez : Progenitor) : Encargo :=
  confiarPatriaPotestad { edadDelHijo := 0, madreInhabilitada, padreInhabilitado,
                          mejorSegunElJuez := juez }

example (j : Progenitor) : quienLaEjerce true false j = .a .padre ∧ quienLaEjerce true true j = .tutor :=
  ⟨rfl, rfl⟩

/-- Art. 113: si se priva a los dos progenitores, o al único registrado, y "no existen parientes
hasta el tercer grado de consanguinidad que puedan asumir la tutela", el juez "en la misma sentencia
que resuelve la privación de la patria potestad, también declarará la adoptabilidad". `parientes`
trae a cada pariente y si puede asumir la tutela. -/
def declaraAdoptabilidadEnLaMismaSentencia (privadosTodosLosRegistrados : Bool)
    (parientes : List (Consanguinidad × Bool)) : Bool :=
  privadosTodosLosRegistrados && parientes.all (fun p => decide (3 < p.1.grado) || !p.2)

/-- Una tía capaz de asumir la tutela impide declarar la adoptabilidad; una prima hermana, no. -/
example :
    declaraAdoptabilidadEnLaMismaSentencia true [(CodigoCivil.tioYSobrino, true)] = false ∧
    declaraAdoptabilidadEnLaMismaSentencia true [(CodigoCivil.primosHermanos, true)] = true := by
  decide

/-- Art. 114: en la migración por necesidades económicas, la patria potestad solo puede suspenderse
"para efectos de confiar la tutela al pariente que recibió el encargo", que es "un pariente
consanguíneo en toda la línea recta o hasta el cuarto grado de la línea colateral." -/
def suspensionPorMigracion (paraConfiarLaTutela : Bool) (encargado : Consanguinidad) : Bool :=
  paraConfiarLaTutela && familiaBiologica encargado

/-- Quién pide la limitación, suspensión o privación. -/
inductive QuienDemanda where
  | progenitorNoAfectado
  | progenitorAfectado
  | pariente (c : Consanguinidad)
  | juntaCantonal
  | entidadDeAtencionQueLoAcoge
  | otro
  deriving Repr, DecidableEq

/-- Art. 115: tienen acción "El padre o la madre que no se encuentre afectado por alguna de las
causales que justifique dichas medidas" y "Los parientes hasta el cuarto grado de consanguinidad",
además de la Junta Cantonal de Protección de Derechos y "Los representantes legales o directores de
las entidades de atención en que se encuentra un niño, niña o adolescente." -/
def puedeDemandarLaPrivacion : QuienDemanda → Bool
  | .progenitorNoAfectado => true
  | .progenitorAfectado => false
  | .pariente c => decide (c.grado ≤ 4)
  | .juntaCantonal => true
  | .entidadDeAtencionQueLoAcoge => true
  | .otro => false

example : puedeDemandarLaPrivacion (.pariente CodigoCivil.primosHermanos) = true := by decide

/-! ## Arts. 122 a 125: visitas y retención indebida -/

inductive Visitas where
  | reguladas
  | dirigidas
  | negadas
  deriving Repr, DecidableEq

/-- Art. 122: el juez "deberá regular el régimen de las visitas que el otro podrá hacer al hijo o
hija." Si hay una medida de protección por violencia, "el Juez podrá negar el régimen de visitas
respecto del progenitor agresor, o regular las visitas en forma dirigida, según la gravedad de la
violencia." -/
def visitasPermitidas (medidaPorViolencia : Bool) : List Visitas :=
  if medidaPorViolencia then [.reguladas, .dirigidas, .negadas] else [.reguladas]

/-- Sin una medida de protección por violencia, el juez no puede negar las visitas. -/
theorem visitas_solo_se_niegan_por_violencia (m : Bool) (h : Visitas.negadas ∈ visitasPermitidas m) :
    m = true := by
  cases m <;> simp_all [visitasPermitidas]

/-- Art. 124: las visitas se extienden "a los ascendientes y demás parientes consanguíneos hasta el
cuarto grado de la línea colateral". También puede hacerlo respecto de otras personas "ligadas
afectivamente al niño, niña o adolescente." -/
def visitasExtendidas (parentesco : Option Consanguinidad) (vinculoAfectivo : Bool) : Bool :=
  vinculoAfectivo ||
    match parentesco with
    | some c => familiaBiologica c
    | none => false

example : visitasExtendidas (some CodigoCivil.nietoYAbuelo) false = true ∧
    visitasExtendidas none true = true ∧ visitasExtendidas none false = false := by decide

/-- Art. 125: "Si el requerido no cumple con lo ordenado; el Juez decretará apremio personal en su
contra". La Sentencia 200-12-JH/21 lo permite solo como último recurso, con motivación y con un
tiempo fijado. -/
def apremioPorRetencionIndebida (requeridoPorElJuez cumple esUltimoRecurso motivado conTiempoFijado :
    Bool) : Bool :=
  requeridoPorElJuez && !cumple && esUltimoRecurso && motivado && conTiempoFijado

/-- Sin requerimiento previo no hay apremio. -/
theorem sin_requerimiento_no_hay_apremio (c u m t : Bool) :
    apremioPorRetencionIndebida false c u m t = false := rfl

end LeyesEcuador.Ninez
