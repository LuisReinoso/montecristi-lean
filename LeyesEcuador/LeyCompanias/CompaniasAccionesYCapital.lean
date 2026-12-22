import LeyesEcuador.LeyCompanias.CompaniasConstitucionDeAnonima
import LeyesEcuador.LeyCompanias.CompaniasReservasYDividendos

/-!
# Acciones, aumento y disminución del capital de la anónima (Ley de Compañías, Arts. 170, 170.1, 170.2, 170.3, 180, 181.1, 181.2, 181.3, 183, 183.1, 183.2, 184, 187, 189, 190, 195, 196, 197, 199, 199.1, 199.2, 217, 220, 222 y 227)

Autor: Daniel Sánchez

Las acciones preferidas y su voto, las mayorías y los pagos del aumento de capital, la
transferencia de acciones y su inscripción, la pérdida de títulos, la disminución del
capital y las partes beneficiarias.
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Acciones preferidas (Arts. 170 a 170.3) -/

/-- Lo que puede ofrecer una acción preferida. -/
inductive Preferencia where
  | prioridadEnDividendos
  | prioridadEnLaLiquidacion
  | dividendoAcumulativo
  | dividendoFijo
  | interes
  deriving Repr, DecidableEq

/-- Art. 170: "Será nula toda preferencia que tienda al pago de intereses o dividendos fijos,
a excepción de dividendos acumulativos." -/
def preferenciaValida : Preferencia → Bool
  | .dividendoFijo => false
  | .interes => false
  | _ => true

/-- Materias que se votan en la junta, para las acciones preferidas. -/
inductive MateriaDeVoto where
  | cambioDeObjeto
  | disolucionAnticipada
  | disolucionAbreviada
  | otra
  deriving Repr, DecidableEq

/-- Art. 170.3: "El contrato social solamente podrá conceder derecho de voto a las acciones
preferidas en los casos de cambio de objeto social, de disolución voluntaria y anticipada
o de los procesos abreviados de disolución." `laLeyLoPermite` cubre los casos en que el
voto viene de la ley. -/
def preferidaVota (laLeyLoPermite elContratoLoConcede : Bool) (m : MateriaDeVoto) : Bool :=
  laLeyLoPermite || (elContratoLoConcede && m != .otra)

/-- El contrato no puede dar a las preferidas el voto en los demás asuntos. -/
theorem contrato_no_da_voto_general (c : Bool) : preferidaVota false c .otra = false := by
  cases c <;> rfl

/-- Art. 170.3: "En los casos en que las acciones preferidas no confieran derecho a voto, las
mismas no se computarán para el cálculo del quórum respectivo, sea de instalación, de
presencia o votación". Capital sobre el que se mide el quórum. -/
def capitalParaElQuorum (ordinarias preferidas : Nat) (votanLasPreferidas : Bool) : Nat :=
  if votanLasPreferidas then ordinarias + preferidas else ordinarias

/-- Con 60 ordinarias y 40 preferidas sin voto, 30 ordinarias instalan la junta. -/
example : quorumAnonima .primera 30 (capitalParaElQuorum 60 40 false) = true := by decide
example : quorumAnonima .primera 30 (capitalParaElQuorum 60 40 true) = false := by decide

/-- Art. 170.1: los derechos de los preferidos "no podrán ser suprimidos ni modificados
mediante reforma de los estatutos sin el consentimiento unánime de los accionistas
preferidos." Art. 170.2: para cambiarlas a ordinarias, la junta "requerirá el voto
favorable y unánime de los tenedores de las acciones preferidas que estuvieren en
circulación." -/
def cambioEnPreferidasValido (preferidasAFavor preferidasEnCirculacion : Nat) : Bool :=
  decide (preferidasEnCirculacion ≤ preferidasAFavor)

/-! ## Usufructo de acciones (Art. 180) -/

/-- Art. 180: "el usufructuario tendrá derecho a participar en las ganancias sociales
obtenidas durante el periodo de usufructo y a que se repartan dentro del mismo." El
usufructo va del día `desde` al día `hasta`. -/
def dividendoDelUsufructuario (desde hasta diaDeLaGanancia diaDelReparto : Nat) : Bool :=
  decide (desde ≤ diaDeLaGanancia ∧ diaDeLaGanancia ≤ hasta) &&
    decide (desde ≤ diaDelReparto ∧ diaDelReparto ≤ hasta)

example : dividendoDelUsufructuario 0 365 100 200 = true := by decide
example : dividendoDelUsufructuario 0 365 100 400 = false := by decide

/-- Art. 180: con acciones no liberadas el usufructuario paga los dividendos pasivos para
conservar su derecho. "Si el usufructuario no cumpliere esa obligación, la compañía
deberá admitir el pago hecho por el nudo propietario." -/
def usufructuarioConservaElDerecho (liberada pagoLosDividendosPasivos : Bool) : Bool :=
  liberada || pagoLosDividendosPasivos

/-! ## Preferencia y acrecimiento en el aumento (Arts. 181.1, 181.3 y 183.2) -/

/-- Art. 181.1: los aumentos "deberán reflejar, proporcionalmente, la cantidad de acciones
preferidas que fueren necesarias dentro del aumento." Preferidas que tocan en un aumento
de `nuevas` acciones, truncadas (I-1225). -/
def preferidasEnElAumento (ordinarias preferidas nuevas : Nat) : Nat :=
  preferidas * nuevas / (ordinarias + preferidas)

/-- Con esa proporción, si las preferidas no pasaban de la mitad del capital (Art. 171),
tampoco pasan de la mitad del aumento. -/
theorem aumento_respeta_el_tope_de_preferidas (o p n : Nat) (h : p ≤ o) :
    preferidasDentroDelTope (preferidasEnElAumento o p n) n = true := by
  simp only [preferidasDentroDelTope, preferidasEnElAumento]
  apply decide_eq_true
  rcases Nat.eq_zero_or_pos (o + p) with h0 | h0
  · simp [h0]
  · have h1 := Nat.div_mul_le_self (p * n) (o + p)
    have h2 : p * n * 2 ≤ n * (o + p) := by
      have : p * 2 ≤ o + p := by omega
      calc p * n * 2 = n * (p * 2) := by rw [Nat.mul_comm p n, Nat.mul_assoc]
        _ ≤ n * (o + p) := Nat.mul_le_mul_left n this
    have h3 : p * n / (o + p) * 2 * (o + p) ≤ n * (o + p) := by
      calc p * n / (o + p) * 2 * (o + p) = p * n / (o + p) * (o + p) * 2 := by
            rw [Nat.mul_right_comm]
        _ ≤ p * n * 2 := Nat.mul_le_mul_right 2 h1
        _ ≤ _ := h2
    exact Nat.le_of_mul_le_mul_right h3 h0

example : preferidasEnElAumento 75 25 40 = 10 := by decide

/-- Art. 181.1: la preferencia "lo ejercitarán los accionistas propietarios de acciones
ordinarias sobre las nuevas acciones ordinarias que se emitan en el aumento y, de igual
forma, lo ejercitarán los propietarios de acciones preferidas sobre las nuevas acciones
preferidas". Acciones nuevas que toca a quien tiene `o` ordinarias y `p` preferidas. -/
def preferenciaPorClase (o p ordinarias preferidas nuevasO nuevasP : Nat) : Nat × Nat :=
  (accionesPreferentes o ordinarias nuevasO, accionesPreferentes p preferidas nuevasP)

example : preferenciaPorClase 30 0 60 40 60 40 = (30, 0) := by decide

/-- Art. 181.3: si el estatuto o la junta reconocen el acrecimiento, el accionista puede
suscribir lo que otro no tomó "con prioridad a terceras personas. Si existieren varios
accionistas interesados en asumir las acciones ofrecidas, éstas se adjudicarán en
proporción a las que cada uno de ellos ya tuviere en la sociedad." Es el reparto del Art.
140 para la limitada, donde rige salvo que el estatuto lo excluya. -/
def acrecimiento (reconocido : Bool) (sobrantes : Nat) (deLosInteresados : List Nat) : List Nat :=
  if reconocido then adjudicacionDeSobrantes sobrantes deLosInteresados
  else deLosInteresados.map fun _ => 0

example : acrecimiento true 30 [40, 20] = [20, 10] := by decide
example : acrecimiento false 30 [40, 20] = [0, 0] := by decide

/-- Art. 183.2: en el aumento con cargo a cuentas patrimoniales, "los accionistas tendrán
derecho a que se les atribuya las acciones en estricta prorrata a su participación en el
capital social." Ese derecho "es irrenunciable", así que nadie queda fuera del reparto. -/
def atribucionDeAcciones (nuevas : Nat) (accionesPorAccionista : List Nat) : List Nat :=
  repartir nuevas accionesPorAccionista

/-- Quien tenía la mitad sigue con la mitad después del aumento. -/
example : atribucionDeAcciones 100 [50, 30, 20] = [50, 30, 20] := by decide

/-! ## Cómo se aprueba y se paga el aumento (Arts. 181.2, 183, 183.1 y 184) -/

/-- De dónde sale el aumento de capital. -/
inductive OrigenDelAumento where
  | numerarioOEspecie
  | utilidades
  | reservas
  | compensacionDeCreditos
  deriving Repr, DecidableEq

/-- Votación en una junta de la anónima, en capital pagado. -/
structure VotacionAnonima where
  aFavor : Nat
  enContra : Nat
  concurrente : Nat
  capitalPagado : Nat

/-- Art. 184: "El aumento de capital por elevación del valor de las acciones requiere el
consentimiento unánime de los accionistas si han de hacerse nuevas aportaciones en
numerario o en especie. Se requerirá unanimidad de la junta si el aumento se hace por
capitalización de utilidades. Pero, si las nuevas aportaciones se hicieren por
capitalización de reserva o por compensación de créditos, se acordarán por mayoría de
votos." La unanimidad de los accionistas se mide sobre todo el capital y la de la junta,
sobre el concurrente. -/
def elevacionDelValorAprobada (o : OrigenDelAumento) (v : VotacionAnonima) : Bool :=
  match o with
  | .numerarioOEspecie => decide (v.capitalPagado ≤ v.aFavor)
  | .utilidades => decide (v.concurrente ≤ v.aFavor)
  | _ => resolucionAprobada v.aFavor v.enContra

/-- Con el 80 % del capital presente y todo a favor: se pueden capitalizar utilidades, pero no
exigir nuevos aportes. -/
example : elevacionDelValorAprobada .utilidades ⟨80, 0, 80, 100⟩ = true := by decide
example : elevacionDelValorAprobada .numerarioOEspecie ⟨80, 0, 80, 100⟩ = false := by decide
example : elevacionDelValorAprobada .reservas ⟨41, 39, 80, 100⟩ = true := by decide

/-- Art. 181.2: en la misma reunión puede acordarse la capitalización de las cuentas
patrimoniales, "siempre que en ese sentido se pronuncie la mayoría del capital
concurrente a la reunión, salvo disposición estatutaria en contrario que refuerce dicho
quórum." `refuerzo` es el porcentaje del estatuto; solo cuenta si pide más. -/
def capitalizacionConjuntaAprobada (aFavor concurrente : Nat) (refuerzo : Option Nat) : Bool :=
  mayoriaAbsoluta aFavor concurrente && decide (concurrente * refuerzo.getD 0 ≤ aFavor * 100)

example : capitalizacionConjuntaAprobada 51 100 none = true := by decide
example : capitalizacionConjuntaAprobada 51 100 (some 60) = false := by decide

/-- Art. 183: "Para que se proceda al aumento de capital deberá pagarse, al realizar dicho
aumento, por lo menos el veinticinco por ciento del valor del mismo." -/
def pagoInicialDelAumento (aumento pagado : Nat) : Bool := decide (aumento * 25 ≤ pagado * 100)

/-- El veinticinco por ciento del aumento es la misma cuarta parte del Art. 174. -/
theorem aumento_paga_la_cuarta_parte (a p : Nat) :
    pagoInicialDelAumento a p = pagoInicialDeLaAccion a p := by
  simp only [pagoInicialDelAumento, pagoInicialDeLaAccion, alMenos, decide_eq_decide]
  omega

/-- Art. 183: la prima de emisión es el "sobreprecio que el suscriptor deberá pagar por encima
del valor nominal", "deberá pagarse íntegramente, en numerario o en especie, en el momento
de la suscripción de las nuevas acciones" y "formará parte de las reservas facultativas de
la compañía, y de ninguna manera integrará su capital social." Lo que va a capital y lo que
va a reserva, por acción. -/
def destinoDelPrecio (precio valorNominal : Nat) : Nat × Nat := (valorNominal, precio - valorNominal)

/-- En una emisión válida, capital y prima suman el precio. -/
theorem precio_es_capital_mas_prima (p n m c : Nat) (h : emisionValida p n m c = true) :
    (destinoDelPrecio p n).1 + (destinoDelPrecio p n).2 = p := by
  simp only [emisionValida, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [destinoDelPrecio]
  omega

/-- Lo que se paga al suscribir una acción con prima: la cuarta parte del nominal, redondeada
hacia arriba para no quedar por debajo del mínimo, y toda la prima. -/
def pagoAlSuscribirConPrima (precio valorNominal : Nat) : Nat :=
  (valorNominal + 3) / 4 + (precio - valorNominal)

example : pagoAlSuscribirConPrima (usd 15) (usd 10) = 750 := by decide

/-- Art. 183.1: la compensación de créditos "requiere necesariamente la preexistencia de
créditos en favor de los suscriptores y a cargo de la sociedad anónima, debidamente
registrados en la contabilidad de la sociedad como pasivos" y, además de la junta, el
"consentimiento expreso del acreedor." No se compensa más que el crédito. -/
def compensacionValida (creditoRegistrado aumento : Nat) (juntaAprueba acreedorConsiente : Bool) :
    Bool :=
  decide (0 < creditoRegistrado) && decide (aumento ≤ creditoRegistrado) && juntaAprueba &&
    acreedorConsiente

/-! ## Transferencia de acciones (Arts. 187, 189 y 190) -/

/-- Art. 187: la transferencia "tendrá validez inter partes a partir de la celebración del
correspondiente contrato privado entre cedente y cesionario. Por su parte, dichas
transferencias serán oponibles frente a la compañía y terceros a partir de la
correspondiente inscripción en el Libro de Acciones y Accionistas." -/
def transferenciaVale (entreLasPartes : Bool) (diaDelContrato : Nat)
    (diaDeInscripcion : Option Nat) (hoy : Nat) : Bool :=
  if entreLasPartes then decide (diaDelContrato ≤ hoy)
  else match diaDeInscripcion with
    | some d => decide (d ≤ hoy)
    | none => false

/-- Firmada el día 1 y sin inscribir, la cesión vale entre las partes y no ante terceros. -/
example : transferenciaVale true 1 none 5 = true ∧ transferenciaVale false 1 none 5 = false := by
  decide

/-- Art. 189: "Esta inscripción se efectuará dentro de los tres días hábiles siguientes a la
recepción de la notificación y el título objeto de la cesión, por parte de la compañía." Y
"El retardo en inscribir la transferencia hecha en conformidad con los incisos anteriores,
se sancionará con multa del dos por ciento sobre el valor nominal del título transferido". -/
def multaPorNoInscribir (valorNominalDelTitulo diasHabilesDesdeLaRecepcion : Nat) : Nat :=
  if 3 < diasHabilesDesdeLaRecepcion then porcentaje 2 valorNominalDelTitulo else 0

example : multaPorNoInscribir (usd 5000) 3 = 0 := by decide
example : multaPorNoInscribir (usd 5000) 4 = usd 100 := by decide

/-- La multa es la misma sea cual sea el retardo: no crece con los días. -/
theorem multa_no_crece (v : Nat) {a b : Nat} (ha : 3 < a) (hb : 3 < b) :
    multaPorNoInscribir v a = multaPorNoInscribir v b := by
  simp [multaPorNoInscribir, ha, hb]

/-- Art. 189: el depósito centralizado notifica las inscripciones cada trimestre y, si la
compañía lo pide, "notificará dichas inscripciones en un período no mayor a tres días." -/
def depositoNotificaATiempo (loPidioLaCompania : Bool) (dias meses : Nat) : Bool :=
  if loPidioLaCompania then decide (dias ≤ 3) else decide (meses ≤ 3)

/-- Art. 190: si los herederos no acuerdan cómo administrar las acciones, el juez los cita y
"El nombramiento se hará por mayoría de votos de los concurrentes. Si por cualquier motivo
no se hiciere este nombramiento, el juez elegirá el administrador común." `none`: elige el
juez. `votos` son los que recibió cada candidato. -/
def administradorComun (votos : List (Nat × Nat)) (concurrentes : Nat) : Option Nat :=
  (votos.find? fun (_, v) => mayoriaAbsoluta v concurrentes).map (·.1)

example : administradorComun [(1, 2), (2, 3)] 5 = some 2 := by decide
example : administradorComun [(1, 2), (2, 2)] 4 = none := by decide

/-! ## Dividendos, amortización y pérdida del título (Arts. 195, 196 y 197) -/

/-- Art. 195: "El certificado provisional y las acciones darán derecho al titular o accionista a
percibir dividendos en proporción a la parte pagada del capital suscrito a la fecha del
balance." Es el reparto del Art. 208 con lo pagado a esa fecha. -/
def dividendosALaFechaDelBalance (utilidad : Nat) (pagadoAlBalance : List Nat) : List Nat :=
  repartoPorValorPagado utilidad pagadoAlBalance

example : dividendosALaFechaDelBalance (usd 100) [usd 75, usd 25] = [usd 75, usd 25] := by decide

/-- Art. 196: "La amortización de las acciones, no podrá exceder del cincuenta por ciento del
capital social." Es el tope del Art. 112 para la limitada. -/
def amortizacionDeAccionesPermitida (monto capitalSocial : Nat) : Bool :=
  reduccionPermitida .amortizacion monto capitalSocial

/-- Art. 197: el aviso de pérdida se publica "por tres días consecutivos, en el portal web de la
Superintendencia de Compañías, Valores y Seguros. Una vez transcurridos quince días,
contados a partir de la fecha de la publicación del último aviso, se procederá a la
anulación del título". Día en que ya puede anularse, si el primer aviso salió el día
`primero`. -/
def diaDeAnulacionDelTitulo (primero : Nat) : Nat := primero + 2 + 15

example : diaDeAnulacionDelTitulo 1 = 18 := rfl

/-! ## Disminución del capital (Arts. 199, 199.1 y 199.2) -/

/-- Por qué se disminuye el capital de la anónima. -/
inductive CausaDeDisminucion where
  | anulacionPorAporteNoEfectuado
  | amortizacionDeAcciones
  | derechoDeSeparacion
  | exclusionDeSocio
  | otra
  deriving Repr, DecidableEq

/-- Art. 199.1: "el capital de la sociedad deberá estar pagado en su totalidad, con excepción de
la disminución por anulación de las acciones producto de aportaciones sociales no
efectuadas de acuerdo con el artículo 219 de esta Ley, por efectos de la amortización de
acciones o como derivación del ejercicio del derecho de separación previsto en la Ley."
Tampoco se exige en la "exclusión de un socio de las compañías de responsabilidad limitada
o de la exclusión del accionista extranjero en las sociedades anónimas." -/
def exigeCapitalPagado : CausaDeDisminucion → Bool
  | .otra => true
  | _ => false

/-- Art. 199: "La disminución de capital será improcedente si, producto de aquella reducción, el
resultado del patrimonio neto de la compañía fuere negativo." El patrimonio va en `Int`
porque puede ser negativo; `devolucion` es lo que sale de la compañía. -/
def disminucionProcede (c : CausaDeDisminucion) (suscrito pagado : Nat) (patrimonioNeto : Int)
    (devolucion : Nat) : Bool :=
  (!exigeCapitalPagado c || decide (suscrito ≤ pagado)) &&
    decide (0 ≤ patrimonioNeto - (devolucion : Int))

example : disminucionProcede .otra 1000 1000 800 800 = true := by decide
example : disminucionProcede .otra 1000 1000 800 801 = false := by decide
example : disminucionProcede .otra 1000 500 800 100 = false := by decide
example : disminucionProcede .amortizacionDeAcciones 1000 500 800 100 = true := by decide

/-- Art. 199: "La reducción de capital con devolución de aportes deberá realizarse a prorrata del
capital pagado por cada accionista, salvo renuncia del derecho de reparto que tengan los
accionistas". Art. 199.2: la renuncia "tendrá que ser expresa y constará por escrito." Cada
accionista va como `(pagado, renunció)`; el que renunció no recibe y no cuenta en la
prorrata (I-1233). -/
def devolucionDeCapital (monto : Nat) (accionistas : List (Nat × Bool)) : List Nat :=
  repartir monto (accionistas.map fun (pagado, renuncio) => if renuncio then 0 else pagado)

theorem devolucion_no_excede (m : Nat) (l : List (Nat × Bool)) :
    (devolucionDeCapital m l).sum ≤ m := repartir_sum_le m _

example : devolucionDeCapital (usd 100) [(50, false), (50, false)] = [usd 50, usd 50] := by decide
example : devolucionDeCapital (usd 100) [(50, true), (30, false), (20, false)] =
    [0, usd 60, usd 40] := by decide

/-! ## Aportes y pagos indebidos (Arts. 217 y 220) -/

/-- Art. 217: "Ningún accionista podrá ser obligado a aumentar su aporte, salvo disposición en
contrario de los estatutos. Cualquier reforma de estatutos para obligar a los accionistas
a aumentar su aporte deberá ser aprobada, en junta general, mediante la resolución unánime
de todos los accionistas de la compañía." -/
def obligadoAAumentarSuAporte (previstoEnElEstatutoOriginal reformado : Bool)
    (capitalAFavorDeLaReforma capitalSocial : Nat) : Bool :=
  previstoEnElEstatutoOriginal ||
    (reformado && pactoEstatutarioUnanime capitalAFavorDeLaReforma capitalSocial)

example : obligadoAAumentarSuAporte false true 99 100 = false := by decide

/-- Art. 220: los accionistas responden ante los acreedores "en la medida en que hubieren
percibido pagos de la misma con infracción de las disposiciones de esta Ley. Este precepto
no será aplicable cuando de buena fe hubieren percibido cantidades como participación de
los beneficios." Y "Los derechos de que se trata en este artículo prescribirán en cinco años
contados desde la recepción del pago." -/
def respondePorPagoIndebido (pagoConInfraccion : Nat) (beneficioDeBuenaFe : Bool)
    (aniosDesdeElPago : Nat) : Nat :=
  if beneficioDeBuenaFe || decide (5 ≤ aniosDesdeElPago) then 0 else pagoConInfraccion

example : respondePorPagoIndebido (usd 100) false 4 = usd 100 := by decide
example : respondePorPagoIndebido (usd 100) false 5 = 0 := by decide
example : respondePorPagoIndebido (usd 100) true 1 = 0 := by decide

/-! ## Partes beneficiarias (Arts. 222 y 227) -/

/-- Art. 222: "El plazo de duración de las partes beneficiarias no podrá exceder de quince años,
contados a partir de la fecha de expedición del título. El porcentaje de participación en
las utilidades que se asigne en favor de las partes beneficiarias no podrá exceder, en
ningún caso, del diez por ciento de los beneficios anuales de la compañía." -/
def parteBeneficiariaValida (anios porcentajeAsignado : Nat) : Bool :=
  decide (anios ≤ 15) && decide (porcentajeAsignado ≤ 10)

/-- Art. 222: se cobra "con preferencia a cualquier clase de accionistas de la compañía y una vez
que se hubiere hecho la provisión legal para el fondo de reserva de la misma." El porcentaje
se calcula sobre los beneficios anuales y se paga hasta lo que queda tras la reserva:
`(partes beneficiarias, accionistas)`. -/
def repartoConPartesBeneficiarias (beneficioAnual reservaLegal porcentajeAsignado : Nat) :
    Nat × Nat :=
  let disponible := beneficioAnual - reservaLegal
  let partes := min (porcentaje porcentajeAsignado beneficioAnual) disponible
  (partes, disponible - partes)

/-- Reserva, partes beneficiarias y accionistas suman el beneficio. -/
theorem reparto_con_partes_suma (b r p : Nat) (h : r ≤ b) :
    r + (repartoConPartesBeneficiarias b r p).1 + (repartoConPartesBeneficiarias b r p).2 = b := by
  simp only [repartoConPartesBeneficiarias]
  omega

example : repartoConPartesBeneficiarias (usd 1000) (usd 100) 10 = (usd 100, usd 800) := by decide
example : parteBeneficiariaValida 15 10 = true ∧ parteBeneficiariaValida 16 10 = false := by decide

/-- Art. 227: impugnan los acuerdos sociales los titulares "que representen por lo menos los dos
tercios de los tenedores de las mismas", y la acción "deberá ejercitarse en el plazo de
treinta días contados a partir de la fecha del acuerdo." -/
def beneficiariosPuedenImpugnar (reclamantes tenedores diasDesdeElAcuerdo : Nat) : Bool :=
  alMenos 2 3 reclamantes tenedores && decide (diasDesdeElAcuerdo ≤ 30)

example : beneficiariosPuedenImpugnar 2 3 30 = true := by decide
example : beneficiariosPuedenImpugnar 1 3 30 = false := by decide
example : beneficiariosPuedenImpugnar 3 3 31 = false := by decide

end LeyesEcuador.LeyCompanias
