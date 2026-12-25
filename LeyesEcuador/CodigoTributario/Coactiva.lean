import LeyesEcuador.CodigoTributario.PlazosTributarios

/-!
# Títulos de crédito, coactiva y remate (Código Tributario, Arts. 151, 157, 161, 164, 169, 171, 176, 177, 181, 183 a 186, 188 a 192, 196, 197, 201 a 203, 207 y 209)

Autor: Daniel Sánchez

Plazos, porcentajes y bases del cobro coactivo: ocho días para pagar el título
de crédito (Art. 151) y veinte para pagar o dimitir bienes tras el auto de pago
(Art. 161); la base del remate, del 75 % del avalúo en el primer señalamiento y
del 50 % en el segundo (Art. 185); las condiciones de admisión de las posturas
(Arts. 188 y 197); la subasta entre postores (Arts. 190 y 196); y la
imputación del 50 % del avalúo cuando nadie compra (Art. 203).

Los plazos de días son hábiles (Art. 12), pero el ejecutor puede actuar en
sábado o domingo (Art. 157, I-416). Los porcentajes que son mínimos se
comparan sin redondear: una postura cumple si `postura * 100 ≥ avaluo * 75`
(I-411). Una postura inferior a la base del Art. 185 no es admisible (I-411).
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Arts. 151 y 161: pago voluntario y auto de pago -/

/-- Art. 151: "emitido un título de crédito, se notificará al deudor
concediéndole ocho días para el pago." -/
def diasParaPagarElTitulo : Nat := 8

/-- Art. 161: "paguen la deuda o dimitan bienes dentro de veinte días contados
desde el siguiente al de la citación de esta providencia, apercibiéndoles que,
de no hacerlo, se embargarán bienes equivalentes al total de la deuda". -/
def diasParaPagarODimitir : Nat := 20

/-- Art. 157: "Para la ejecución coactiva son hábiles todos los días, excepto
los feriados señalados en la ley." El ejecutor puede actuar en sábado o domingo
(I-416). -/
def esHabilParaEjecutar (feriados : List Fecha) (f : Fecha) : Bool := !(feriados.contains f)

/-- Primer día desde `f` en que el ejecutor puede actuar; avanza a lo sumo
`limite` días. -/
def primerDiaParaEjecutar (feriados : List Fecha) : Nat → Fecha → Fecha
  | 0, f => f
  | limite + 1, f =>
    if esHabilParaEjecutar feriados f then f
    else primerDiaParaEjecutar feriados limite (diaSiguiente f)

/-- Primer día en que puede embargarse: el primero que no sea feriado después
de vencidos los veinte días hábiles desde la citación del auto de pago. Los
veinte días del coactivado se cuentan con el Art. 12; el embargo es un acto del
ejecutor y puede caer en sábado o domingo (I-416). -/
def primerDiaDeEmbargo (feriados : List Fecha) (citacion : Fecha) : Fecha :=
  primerDiaParaEjecutar feriados limiteDeProrroga
    (diaSiguiente (vencimientoEnDias feriados citacion diasParaPagarODimitir))

/-- El auto de pago solo se dicta "Vencido el plazo para el pago" (Art. 161). Si se
cita el primer día hábil siguiente, los veinte días vencen el día hábil 29 desde la
notificación del título, y desde el día siguiente puede embargarse. -/
theorem del_titulo_al_embargo (fer : List Fecha) (n : Fecha) :
    primerDiaDeEmbargo fer (vencimientoEnDias fer n (diasParaPagarElTitulo + 1)) =
      primerDiaParaEjecutar fer limiteDeProrroga (diaSiguiente (vencimientoEnDias fer n 29)) := by
  simp only [primerDiaDeEmbargo, plazos_seguidos, diasParaPagarElTitulo, diasParaPagarODimitir]

set_option maxRecDepth 4000 in
/-- Citado el auto de pago el viernes 6 de noviembre de 2026, los veinte días
vencen el viernes 4 de diciembre y el embargo puede practicarse desde el sábado
5. -/
example : primerDiaDeEmbargo [] ⟨2026, 11, 6⟩ = ⟨2026, 12, 5⟩ := by decide

/-! ## Art. 164: medidas precautelatorias -/

/-- Medidas para asegurar el cobro. -/
inductive MedidaPrecautelatoria where
  | secuestro
  | retencion
  | prohibicionDeEnajenar
  /-- Arraigo o prohibición de ausentarse del país. -/
  | arraigo
  deriving Repr, DecidableEq

/-- Quién dicta una medida. -/
inductive QuienDictaLaMedida where
  | ejecutor
  | tribunal
  deriving Repr, DecidableEq

/-- Art. 164: "El ejecutor podrá ordenar, en el mismo auto de pago o posteriormente, el secuestro, la
reteción o la prohibición de enajenar bienes." Y "El arraigo o prohibición de ausentarse del país
podrá ser solicitada por el funcionario ejecutor ante la autoridad judicial competente".

La segunda frase la puso la Corte Constitucional en la sentencia 8-19-CN/22, que quitó al ejecutor
la potestad de dictar el arraigo. -/
def MedidaPrecautelatoria.laDicta : MedidaPrecautelatoria → QuienDictaLaMedida
  | .arraigo => .tribunal
  | _ => .ejecutor

/-- La única medida que necesita un juez es la que limita a la persona y no a sus bienes. -/
theorem solo_el_arraigo_pide_juez (m : MedidaPrecautelatoria) :
    m.laDicta = .tribunal ↔ m = .arraigo := by
  cases m <;> decide

/-- Art. 164: el coactivado hace cesar las medidas "garantizando la totalidad del saldo de la
obligación". -/
def cesanLasMedidas (saldo garantia : Nat) : Bool := decide (saldo ≤ garantia)

/-- Una garantía parcial no levanta las medidas. -/
theorem garantia_parcial_no_basta {s g : Nat} (h : g < s) : cesanLasMedidas s g = false := by
  simp only [cesanLasMedidas, decide_eq_false_iff_not]
  omega

/-! ## Arts. 169, 171, 176, 189, 191, 192, 201, 202 y 209: plazos breves -/

/-- Art. 169: "será responsable solidariamente del pago de la obligación
tributaria del coactivado, si dentro de tres días de la notificación no pusiere
objeción admisible". -/
def diasParaObjetarElEmbargoDeCredito : Nat := 3

/-- Art. 171: "el alguacil los sellará y los depositará en las oficinas del
ejecutor, donde será abierto dentro del término de tres días". -/
def diasParaAbrirLoSellado : Nat := 3

/-- Art. 176: "De esta decisión podrá apelarse, dentro de tres días para ante
el Tribunal Distrital de lo Fiscal." -/
def diasParaApelarLaPreferencia : Nat := 3

/-- Art. 189: "Dentro de los tres días posteriores al remate, el ejecutor
examinará la legalidad de las posturas presentadas". -/
def diasParaCalificarPosturas : Nat := 3

/-- Art. 191: "De esta providencia se concederá recurso para ante el Tribunal
Distrital de lo Fiscal, si fuere interpuesto dentro de tres días". -/
def diasParaApelarLaCalificacion : Nat := 3

/-- Art. 191: "el que lo resolverá dentro de diez días, sin otra
sustanciación." -/
def diasParaResolverLaApelacion : Nat := 10

/-- Art. 192: "el ejecutor dispondrá que el postor declarado preferente
consigne, dentro de cinco días, el saldo del valor ofrecido de contado." -/
def diasParaConsignar : Nat := 5

/-- Art. 192: "Si el primer postor no efectúa esa consignación, se declarará
la quiebra del remate y se notificará al postor que le siga en preferencia".

Dado si cada postor, en orden de preferencia, consigna a tiempo, el lugar del
que se adjudica (empezando en 0), si alguno lo hace. -/
def postorAdjudicado : List Bool → Option Nat
  | [] => none
  | true :: _ => some 0
  | false :: resto => (postorAdjudicado resto).map (· + 1)

example : postorAdjudicado [false, false, true, true] = some 2 := by decide

example : postorAdjudicado [false, false] = none := by decide

/-- Art. 201: "a fin de que, dentro de cinco días, manifiesten si les interesa
o no la compra". -/
def diasParaInteresarseEnLaCompra : Nat := 5

/-- Art. 202: "el ejecutor dispondrá que el comprador deposite el saldo del
precio en veinte y cuatro horas". -/
def horasParaDepositarElSaldo : Nat := 24

/-- Art. 209: "se podrá apelar para ante el Tribunal Distrital de lo Fiscal,
dentro de tres días, contados desde la notificación." -/
def diasParaApelarLaEntrega : Nat := 3

/-! ## Art. 177: tercería excluyente -/

/-- Art. 177: "protestando, con juramento, hacerlo en un plazo no menor de diez
días ni mayor de treinta, que el funcionario ejecutor concederá para el
efecto." -/
def plazoDeTerceriaValido (dias : Nat) : Bool := decide (10 ≤ dias) && decide (dias ≤ 30)

example : plazoDeTerceriaValido 9 = false := by decide

example : plazoDeTerceriaValido 30 = true := by decide

/-! ## Art. 181: peritos -/

/-- Art. 181: "con el que se conformará el coactivado o nominará el suyo
dentro de dos días de notificado." -/
def diasParaNombrarPerito : Nat := 2

/-- Art. 181: "en la misma providencia les concederá un plazo, no mayor de
cinco días, salvo casos especiales, para la presentación de sus informes."
`casoEspecial` levanta el tope. -/
def plazoParaElInforme (fijado : Nat) (casoEspecial : Bool) : Nat :=
  if casoEspecial then fijado else min fijado 5

theorem informe_hasta_cinco (f : Nat) : plazoParaElInforme f false ≤ 5 := by
  simp only [plazoParaElInforme]
  exact Nat.min_le_right _ _

/-! ## Art. 183: embargo de dinero y valores -/

/-- Art. 183: "Si el embargo recae en dinero de propiedad del deudor, el pago
se hará con el dinero aprehendido y concluirá el procedimiento coactivo, si el
valor es suficiente para cancelar la obligación tributaria, sus intereses y
costas. En caso contrario, continuará por la diferencia."

Lo que queda por cobrar; el procedimiento concluye si es cero. -/
def saldoTrasEmbargoDeDinero (obligacion intereses costas dinero : Nat) : Nat :=
  obligacion + intereses + costas - dinero

/-- Con dinero suficiente no queda saldo. -/
theorem dinero_suficiente_concluye {o i c d : Nat} (h : o + i + c ≤ d) :
    saldoTrasEmbargoDeDinero o i c d = 0 := by
  simp only [saldoTrasEmbargoDeDinero]
  omega

/-- Art. 183: "De no obtenerse dentro de treinta días la venta de estos
valores, en la Bolsa correspondiente, se efectuará el remate en la forma
común." -/
def diasParaVenderEnBolsa : Nat := 30

/-! ## Arts. 184 y 186: anuncio y horario -/

/-- Art. 184: "señalamiento que se publicará por tres veces, en días distintos,
por la prensa". Los días de publicación, en cualquier orden. -/
def avisosSuficientes (dias : List Fecha) : Bool := decide (3 ≤ dias.eraseDups.length)

/-- Tres avisos el mismo día no bastan. -/
example : avisosSuficientes [⟨2026, 12, 1⟩, ⟨2026, 12, 1⟩, ⟨2026, 12, 1⟩] = false := by decide

example : avisosSuficientes [⟨2026, 12, 1⟩, ⟨2026, 12, 3⟩, ⟨2026, 12, 7⟩] = true := by decide

/-- Art. 186: "las ofertas se presentarán de quince a dieciocho horas, ante el
Secretario de la coactiva". `minuto` es la hora de presentación en minutos
desde la medianoche. -/
def ofertaEnHorario (minuto : Nat) : Bool := decide (15 * 60 ≤ minuto) && decide (minuto ≤ 18 * 60)

example : ofertaEnHorario (17 * 60 + 59) = true := by decide

example : ofertaEnHorario (18 * 60 + 1) = false := by decide

/-! ## Arts. 185, 188 y 197: base y admisión de las posturas -/

/-- Art. 185: "La base para las posturas será del 75% del avalúo de los bienes
a rematarse en el primer señalamiento; y del 50% en el segundo señalamiento."
Porcentaje de la base según el señalamiento (1 o 2). -/
def porcentajeDeBase (senalamiento : Nat) : Nat := if senalamiento ≤ 1 then 75 else 50

/-- La postura alcanza la base, sin redondear (I-411). -/
def alcanzaLaBase (avaluo postura senalamiento : Nat) : Bool :=
  decide (avaluo * porcentajeDeBase senalamiento ≤ postura * 100)

/-- Art. 188: "No serán admisibles las posturas que no vayan acompañadas de por
lo menos el 10% del valor de la oferta, en dinero efectivo, en cheque
certificado o en cheque de gerencia de banco".

Art. 188: "tampoco las que, en el primer señalamiento, ofrezcan menos de las
dos terceras partes del avalúo de los bienes a rematarse, o la mitad en el
segundo, ni las que fijen plazos mayores de cinco años para el pago del
precio." -/
def admisibleSegun188 (avaluo postura consignado mesesDePlazo senalamiento : Nat) : Bool :=
  decide (postura * 10 ≤ consignado * 100) &&
    (if senalamiento ≤ 1 then decide (avaluo * 2 ≤ postura * 3) else decide (avaluo ≤ postura * 2)) &&
    decide (mesesDePlazo ≤ 5 * 12)

/-- Una postura que alcanza la base del Art. 185 en el primer señalamiento ya
supera las dos terceras partes del Art. 188: ese mínimo queda cubierto por la
base. -/
theorem base_cubre_dos_tercios (a p : Nat) (h : alcanzaLaBase a p 1 = true) : a * 2 ≤ p * 3 := by
  simp only [alcanzaLaBase, porcentajeDeBase] at h
  simp at h
  omega

/-- En el segundo señalamiento, la base y el mínimo del Art. 188 coinciden: la
mitad del avalúo. -/
theorem base_y_mitad_coinciden (a p : Nat) :
    alcanzaLaBase a p 2 = decide (a ≤ p * 2) := by
  simp only [alcanzaLaBase, porcentajeDeBase]
  by_cases h : a ≤ p * 2
  · simp [h]; omega
  · simp [h]; omega

/-- Art. 197: "será preciso consignar previamente o en el acto, el 20% cuando
menos, del valor fijado como base inicial para el remate de los bienes
respectivos". -/
def puedeIntervenirEnLaSubasta (baseInicial consignado : Nat) : Bool :=
  decide (baseInicial * 20 ≤ consignado * 100)

/-- Una postura admisible: alcanza la base y cumple el Art. 188 (I-411). -/
def posturaAdmisible (avaluo postura consignado mesesDePlazo senalamiento : Nat) : Bool :=
  alcanzaLaBase avaluo postura senalamiento &&
    admisibleSegun188 avaluo postura consignado mesesDePlazo senalamiento

/-- Un inmueble avaluado en US$ 100.000: en el primer señalamiento se admite
una postura de US$ 75.000 con US$ 7.500 consignados y pago a cinco años, pero
no una de US$ 70.000, aunque supere los dos tercios. -/
example : posturaAdmisible 100000 75000 7500 60 1 = true := by decide

example : posturaAdmisible 100000 70000 7000 60 1 = false := by decide

/-- En el segundo señalamiento basta la mitad. -/
example : posturaAdmisible 100000 50000 5000 0 2 = true := by decide

/-- Un plazo de pago de cinco años y un mes no se admite. -/
example : posturaAdmisible 100000 80000 8000 61 1 = false := by decide

/-! ## Arts. 190 y 196: subasta -/

/-- Art. 190: "el ejecutor concederá a los postores concurrentes quince minutos
para que puedan mejorar sus ofertas, hasta por tres veces consecutivas."
Minutos que dura, como máximo, la subasta entre postores. -/
def minutosMaximosDeSubastaEntrePostores : Nat := 3 * 15

/-- Art. 196: "La última postura se pregonará por tres veces más, con
intervalos de un minuto". -/
def pregonesDeLaUltimaPostura : Nat := 3

/-- Art. 190: "En caso de igualdad de ofertas, se decidirá por la suerte". La
oferta más alta, si es única, entre ofertas con las mismas condiciones de pago;
`none` si hay empate y decide el sorteo.

El modelo compara solo la cantidad. El Art. 191 manda elegir la mejor postura
"prefiriendo la que satisfaga de contado el crédito del coactivante", y eso queda
fuera de esta función. -/
def mejorOfertaUnica (ofertas : List Nat) : Option Nat :=
  let m := ofertas.foldl max 0
  if ofertas.count m = 1 then some m else none

example : mejorOfertaUnica [80000, 85000, 82000] = some 85000 := by decide

example : mejorOfertaUnica [85000, 85000] = none := by decide

/-! ## Art. 203: transferencia gratuita -/

/-- Art. 203: "los acreedores tributarios imputarán hasta el 50% del avalúo
del bien a la deuda tributaria, con arreglo a lo prescrito en el artículo 47".
Lo que se imputa a la deuda: lo que decida el acreedor, hasta la mitad del
avalúo y sin pasar de la deuda. -/
def imputacionPorTransferencia (avaluo deuda decidido : Nat) : Nat :=
  min (min decidido (avaluo / 2)) deuda

theorem imputacion_hasta_la_mitad (a d x : Nat) :
    imputacionPorTransferencia a d x ≤ a / 2 := by
  simp only [imputacionPorTransferencia]
  omega

/-! ## Art. 207: nulidad del remate -/

/-- Art. 207: "La nulidad por el caso 4 podrá proponerse como acción directa
ante el Tribunal Distrital de lo Fiscal, dentro de seis meses de efectuado el
remate". -/
def accionDeNulidadOportuna (feriados : List Fecha) (remate demanda : Fecha) : Bool :=
  demanda.noDespues (vencimientoEnMeses feriados remate 6)

/-- Un remate del 15 de junio de 2026 se puede impugnar hasta el martes 15 de
diciembre. -/
example : accionDeNulidadOportuna [] ⟨2026, 6, 15⟩ ⟨2026, 12, 15⟩ = true := by decide

example : accionDeNulidadOportuna [] ⟨2026, 6, 15⟩ ⟨2026, 12, 16⟩ = false := by decide

end LeyesEcuador.CodigoTributario
