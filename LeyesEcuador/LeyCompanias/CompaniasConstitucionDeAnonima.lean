import LeyesEcuador.LeyCompanias.CompaniasLimitada

/-!
# Constitución de la compañía anónima y emisión de acciones (Ley de Compañías, Arts. 150, 151, 156, 157, 158, 159, 162, 163, 164, 167, 168, 169, 173, 174, 203 y 205)

Autor: Daniel Sánchez

La junta constitutiva y sus mayorías, los plazos para otorgar la escritura, las
causas de nulidad de la compañía, los aportes en especie, el pago del capital y la
emisión de certificados y títulos.
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Escritura e inscripción (Arts. 150 y 151) -/

/-- Art. 150, numeral 4: la escritura declara "Su denominación y plazo, si este no fuere
indefinido. Si nada se expresa en el estatuto, se entenderá que la sociedad se ha
constituido por término indefinido." Es la regla del Art. 137 para la limitada
(`duracionIndefinida`). Vencimiento del plazo, en años desde la constitución. -/
def plazoDeAnonimaVencido (aniosEnElEstatuto : Option Nat) (aniosTranscurridos : Nat) : Bool :=
  match aniosEnElEstatuto with
  | some n => decide (n ≤ aniosTranscurridos)
  | none => false

/-- Si el estatuto calla, el plazo nunca vence. -/
theorem estatuto_en_silencio_no_vence (e : Option Nat) (h : duracionIndefinida e = true)
    (a : Nat) : plazoDeAnonimaVencido e a = false := by
  cases e with
  | none => rfl
  | some n => simp [duracionIndefinida] at h

/-- Art. 151: la escritura "se presentará en tres copias notariales, al Registrador
Mercantil del cantón, junto con la correspondiente designación de los administradores
que tengan la representación legal de la compañía, y los nombramientos respectivos
para su inscripción y registro." -/
def presentacionAlRegistroCompleta (copias : Nat) (designacion nombramientos : Bool) : Bool :=
  decide (3 ≤ copias) && designacion && nombramientos

/-! ## Junta constitutiva (Arts. 156, 157 y 205) -/

/-- Art. 205: "Los promotores están obligados a convocar una junta general en el plazo
máximo de seis meses contados a partir de la fecha del otorgamiento de la escritura de
promoción". El mes empezado cuenta como mes entero (I-1227). -/
def juntaConstitutivaConvocadaATiempo (mesesDesdeLaPromocion : Nat) : Bool :=
  decide (mesesDesdeLaPromocion ≤ 6)

/-- Art. 156: "Los promotores convocarán por la prensa, con no menos de ocho ni más de
quince días de anticipación, a la junta general constitutiva". -/
def anticipacionDeJuntaConstitutiva (dias : Nat) : Bool := decide (8 ≤ dias) && decide (dias ≤ 15)

example : anticipacionDeJuntaConstitutiva 7 = false := by decide
example : anticipacionDeJuntaConstitutiva 8 = true := by decide
example : anticipacionDeJuntaConstitutiva 16 = false := by decide

/-- Un suscriptor en la junta constitutiva: sus acciones y si vota a favor. -/
structure Suscriptor where
  acciones : Nat
  aFavor : Bool
  deriving Repr, DecidableEq

/-- Art. 157: "cada suscriptor tendrá derecho a tantos votos como acciones hayan de
corresponderle con arreglo a su aportación. Los acuerdos se tomarán por una mayoría
integrada, por lo menos, por la cuarta parte de los suscriptores concurrentes a la
junta, que representen como mínimo la cuarta parte del capital suscrito." Hacen falta
las tres cosas: más de la mitad de los votos presentes, la cuarta parte de las
personas presentes y la cuarta parte del capital suscrito (I-1230). -/
def acuerdoDeJuntaConstitutiva (concurrentes : List Suscriptor) (capitalSuscrito : Nat) : Bool :=
  let aFavor := concurrentes.filter (·.aFavor)
  let votos := (aFavor.map (·.acciones)).sum
  mayoriaAbsoluta votos (concurrentes.map (·.acciones)).sum &&
    alMenos 1 4 aFavor.length concurrentes.length && alMenos 1 4 votos capitalSuscrito

/-- Un suscriptor grande no decide solo entre cinco concurrentes; con otro más, sí. -/
example : acuerdoDeJuntaConstitutiva
    [⟨60, true⟩, ⟨10, false⟩, ⟨10, false⟩, ⟨10, false⟩, ⟨10, false⟩] 100 = false := by decide
example : acuerdoDeJuntaConstitutiva
    [⟨60, true⟩, ⟨10, true⟩, ⟨10, false⟩, ⟨10, false⟩, ⟨10, false⟩] 100 = true := by decide

/-- La unanimidad de una junta con menos de la cuarta parte del capital no vale. -/
example : acuerdoDeJuntaConstitutiva [⟨12, true⟩, ⟨12, true⟩] 100 = false := by decide

/-! ## Otorgamiento de la escritura (Art. 158) -/

/-- Art. 158: "Dentro de los treinta días posteriores a la reunión de la junta general, las
personas que hayan sido designadas otorgarán la escritura pública de constitución".
Vencido ese término, una nueva junta designa a otras "dentro del término referido en el
inciso anterior". Días hábiles (I-1227). -/
def escrituraOtorgadaATiempo (diasHabilesDesdeLaJunta : Nat) : Bool :=
  decide (diasHabilesDesdeLaJunta ≤ 30)

/-- Art. 158: la sanción llega solo "si dentro de este nuevo término no se celebrare dicha
escritura": hacen falta dos vencimientos. -/
def designadosSancionables (vencioElPrimerTermino vencioElSegundo : Bool) : Bool :=
  vencioElPrimerTermino && vencioElSegundo

/-- Art. 158: la pena es "igual al máximo del interés convencional señalado por la Ley,
computado sobre el valor del capital social y durante todo el tiempo en que hubiere
permanecido omiso en el cumplimiento de su obligación". `tasa` es la tasa anual máxima
en diezmilésimas (957 = 9,57 %), que fija la autoridad monetaria; el año tiene 365 días
(I-02). -/
def penaPorNoOtorgar (capitalSocial tasa diasDeOmision : Nat) : Nat :=
  capitalSocial * tasa * diasDeOmision / (10000 * 365)

example : penaPorNoOtorgar (usd 10000) 1000 365 = usd 1000 := by decide

/-! ## Nulidad de la compañía (Art. 159) -/

/-- Qué artículos de la constitución se infringieron. -/
structure InfraccionesAlConstituir where
  /-- Arts. 147, 151 o 162. -/
  comunes : Bool
  /-- Arts. 153, 155 o 156. -/
  deSuscripcionPublica : Bool
  porSuscripcionPublica : Bool

/-- Art. 159: "Es nula la compañía y no produce efecto ni aún entre los asociados si se
hubiere infringido en su constitución cualquiera de las prescripciones de los Arts.
147, 151 y 162. En el caso de constitución por suscripción pública también producirá
nulidad la inobservancia de cualquiera de las disposiciones de los Arts. 153, 155 y
156." -/
def companiaNula (i : InfraccionesAlConstituir) : Bool :=
  i.comunes || (i.porSuscripcionPublica && i.deSuscripcionPublica)

/-- Art. 159: "Los asociados no podrán oponer esta nulidad a terceros." -/
def nulidadOponible (i : InfraccionesAlConstituir) (laAlegaUnAsociado contraUnTercero : Bool) :
    Bool :=
  companiaNula i && !(laAlegaUnAsociado && contraUnTercero)

example : companiaNula ⟨false, true, false⟩ = false := rfl
example : companiaNula ⟨false, true, true⟩ = true := rfl

/-! ## Aportes en especie (Art. 162) -/

/-- Art. 162: "Cuando se decida aceptar aportes en especie será indispensable contar con la
mayoría de accionistas." Se cuenta por capital (I-1231). Y "En la designación de los
peritos y en la aprobación de los avalúos no podrán tomar parte los aportantes",
salvo "cuando la compañía está formada sólo por los propietarios de ese aporte." -/
def aporteEnEspecieAceptado (capitalAFavor capitalSuscrito : Nat) : Bool :=
  mayoriaAbsoluta capitalAFavor capitalSuscrito

def puedeVotarElAvaluo (esAportante soloHayAportantes : Bool) : Bool :=
  !esAportante || soloHayAportantes

/-- Art. 162: "Los aportes en especie deberán integrarse en un 100% al momento de la
suscripción." -/
def aporteEnEspecieIntegrado (suscrito entregado : Nat) : Bool := decide (suscrito ≤ entregado)

/-- Art. 162: quienes valoraron responden "por la diferencia entre la valoración que
hubiesen realizado o aprobado y el valor real de las aportaciones." En un aumento
"quedarán exentos de esta responsabilidad los accionistas que no hubieren concurrido a
la junta general o que hubiesen expresado su oposición". -/
def responsabilidadPorAvaluo (valorAtribuido valorReal : Nat) (esAumento concurrio seOpuso : Bool) :
    Nat :=
  if esAumento && (!concurrio || seOpuso) then 0 else valorAtribuido - valorReal

example : responsabilidadPorAvaluo (usd 1000) (usd 700) false true false = usd 300 := by decide
example : responsabilidadPorAvaluo (usd 1000) (usd 700) true true true = 0 := by decide

/-- Art. 162: esa responsabilidad "prescribirá a los cinco años a contar del momento en que
se hubiera realizado la aportación." -/
def responsabilidadPorAvaluoPrescrita (aniosDesdeElAporte : Nat) : Bool :=
  decide (5 ≤ aniosDesdeElAporte)

/-! ## Pago del capital y emisión (Arts. 163, 164, 167, 168, 169, 173 y 174) -/

/-- Art. 163: "El plazo para pagar el capital insoluto, que deberá integrarse en un plazo no
mayor a veinticuatro meses, se contará a partir de la inscripción del documento de
constitución en el Registro Mercantil." El mes empezado cuenta como mes entero (I-1227). -/
def saldoDeAnonimaATiempo (mesesDesdeLaInscripcion : Nat) : Bool :=
  decide (mesesDesdeLaInscripcion ≤ 24)

/-- La anónima tiene para el saldo el mismo máximo que la SAS y el doble que la limitada. -/
theorem saldo_anonima_como_sas (m : Nat) : saldoDeAnonimaATiempo m = pagoDeSASATiempo m := rfl

/-- Art. 164: "La compañía no podrá emitir acciones por un precio inferior a su valor
nominal ni por un monto que exceda del capital aportado. La emisión que viole esta
norma será nula." -/
def emisionValida (precio valorNominal montoEmitido capitalAportado : Nat) : Bool :=
  decide (valorNominal ≤ precio) && decide (montoEmitido ≤ capitalAportado)

example : emisionValida (usd 1) (usd 1) (usd 800) (usd 800) = true := by decide
example : emisionValida 99 (usd 1) (usd 800) (usd 800) = false := by decide

/-- Art. 167: el certificado provisional que se negocia en bolsa expresa el plazo para el
pago, "el cual en todo caso no podrá exceder de dos años contados desde su emisión." -/
def plazoDelCertificadoProvisional (anios : Nat) : Bool := decide (anios ≤ 2)

/-- Art. 168: "La compañía no puede emitir títulos definitivos de las acciones que no estén
totalmente pagadas. Las acciones cuyo valor ha sido totalmente pagado se llaman
liberadas." -/
def accionLiberada (valor pagado : Nat) : Bool := decide (valor ≤ pagado)

def puedeEmitirTituloDefinitivo (valor pagado : Nat) : Bool := accionLiberada valor pagado

/-- Art. 169: "Es nula la emisión de certificados de acciones o de acciones que no representen
un efectivo aporte patrimonial o que se hubieren hecho antes de la inscripción del
contrato de compañía." -/
def emisionNula (hayAporteEfectivo : Bool) (diaDeEmision : Nat) (diaDeInscripcion : Option Nat) :
    Bool :=
  !hayAporteEfectivo || !companiaExiste diaDeInscripcion diaDeEmision

/-- Sin inscripción, toda emisión es nula. -/
theorem sin_inscripcion_emision_nula (a : Bool) (d : Nat) : emisionNula a d none = true := by
  cases a <;> rfl

/-- Art. 173: los títulos se expiden "dentro de los sesenta días siguientes a la inscripción
del contrato en el Registro Mercantil"; en la constitución sucesiva, "dentro de los
ciento ochenta días siguientes a la inscripción en el Registro Mercantil de la
escritura de constitución definitiva." -/
def titulosExpedidosATiempo (constitucionSucesiva : Bool) (diasDesdeLaInscripcion : Nat) : Bool :=
  decide (diasDesdeLaInscripcion ≤ if constitucionSucesiva then 180 else 60)

example : titulosExpedidosATiempo false 61 = false := by decide
example : titulosExpedidosATiempo true 61 = true := by decide

/-- Art. 174: "Si el pago se hiciera a plazos, se pagará por lo menos la cuarta parte del
valor de la acción al momento de suscribirla." -/
def pagoInicialDeLaAccion (valor pagadoAlSuscribir : Nat) : Bool :=
  alMenos 1 4 pagadoAlSuscribir valor

/-- La cuarta parte del Art. 174 es la misma del Art. 147, medida acción por acción: si
todas la cumplen, la compañía la cumple. -/
theorem cuarta_parte_por_accion (valores : List (Nat × Nat))
    (h : ∀ x ∈ valores, pagoInicialDeLaAccion x.1 x.2 = true) :
    pagoInicialDeLaAccion (valores.map (·.1)).sum (valores.map (·.2)).sum = true := by
  simp only [pagoInicialDeLaAccion, alMenos, decide_eq_true_eq] at *
  induction valores with
  | nil => simp
  | cons a as ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ## Ventajas de los fundadores (Art. 203) -/

/-- Art. 203: fundadores y promotores pueden reservarse ventajas "cuyo valor en conjunto no
exceda del diez por ciento de los beneficios netos según balance, y por un tiempo
determinado, no mayor de la tercera parte del de duración de la compañía. Será nula la
retribución mediante la entrega de acciones o de obligaciones". En una compañía de
duración indefinida (`none`) no hay tercera parte que calcular y el modelo solo exige
un tiempo determinado (I-1232). -/
def ventajaDeFundadoresValida (ventaja beneficiosNetos aniosDeVentaja : Nat)
    (duracionDeLaCompania : Option Nat) (enAccionesUObligaciones : Bool) : Bool :=
  decide (ventaja * 10 ≤ beneficiosNetos) &&
    (match duracionDeLaCompania with
      | some d => decide (aniosDeVentaja * 3 ≤ d)
      | none => true) &&
    !enAccionesUObligaciones

example : ventajaDeFundadoresValida (usd 100) (usd 1000) 10 (some 30) false = true := by decide
example : ventajaDeFundadoresValida (usd 100) (usd 1000) 11 (some 30) false = false := by decide
example : ventajaDeFundadoresValida (usd 101) (usd 1000) 10 (some 30) false = false := by decide

end LeyesEcuador.LeyCompanias
