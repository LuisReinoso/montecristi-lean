import LeyesEcuador.Basico

/-!
# Banco Central del Ecuador (Código Orgánico Monetario y Financiero, Arts. 29, 30.1, 31, 33, 34, 56 y 128)

Autor: Daniel Sánchez

El capital mínimo del Banco Central y su recapitalización, el reparto de sus
utilidades, los plazos de sus estados financieros y de su presupuesto, la regla
de respaldo de los cuatro sistemas del balance, la prohibición de financiar al
sector público y la condición para operar la ventanilla de redescuento.

Los montos van en centavos de dólar, como `Nat` (así `omega` los ve), y los porcentajes se redondean hacia abajo al
centavo (I-01).
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Art. 29: capital -/

/-- Art. 29: "El capital autorizado y pagado del Banco Central del Ecuador, no
será inferior a cien millones de dólares de los Estados Unidos de América." -/
def capitalMinimoBCE : Nat := usd 100000000

/-- El capital cumple el mínimo del Art. 29. -/
def capitalBCEValido (capital : Nat) : Bool := decide (usd 100000000 ≤ capital)

/-- Art. 29: "Se prohibe reducir el capital autorizado." Un cambio de capital
es válido si no lo reduce. -/
def cambioDeCapitalBCEPermitido (antes despues : Nat) : Bool := decide (antes ≤ despues)

/-- Si el capital era válido y no se reduce, sigue siendo válido. -/
theorem capital_sigue_valido {a d : Nat} (ha : capitalBCEValido a = true)
    (h : cambioDeCapitalBCEPermitido a d = true) : capitalBCEValido d = true := by
  have ha' : usd 100000000 ≤ a := of_decide_eq_true ha
  have h' : a ≤ d := of_decide_eq_true h
  exact decide_eq_true (Nat.le_trans ha' h')

/-- Art. 29, numeral 1: la Junta, "en el plazo de treinta días posteriores a la
recepción del informe, emitirá su pronunciamiento" sobre las pérdidas que
revela el auditor externo. -/
def pronunciamientoATiempo (diasDesdeElInforme : Nat) : Bool := decide (diasDesdeElInforme ≤ 30)

/-- Art. 29, numeral 3: el ente rector de las finanzas públicas transfiere
"dentro de un plazo no mayor a sesenta días, el monto necesario en efectivo o
en instrumentos negociables de deuda". -/
def aporteATiempo (diasDesdeLaSolicitud : Nat) : Bool := decide (diasDesdeLaSolicitud ≤ 60)

/-- Art. 29, numeral 2: el aporte es para "subsanar el déficit con el objeto de
mantener el capital autorizado previsto en el presente artículo". Monto
necesario, dado el capital autorizado y el patrimonio que queda después de las
pérdidas no cubiertas por la reserva general. -/
def aporteParaMantenerCapital (capitalAutorizado patrimonioTrasPerdidas : Nat) : Nat :=
  capitalAutorizado - patrimonioTrasPerdidas

/-- Con el aporte, el patrimonio vuelve a alcanzar el capital autorizado. -/
theorem aporte_restituye_capital (c p : Nat) :
    c ≤ p + aporteParaMantenerCapital c p := by
  simp only [aporteParaMantenerCapital]
  omega

/-- Del día del informe del auditor al día en que llega el aporte no pasan más
de noventa días si la Junta y el ente rector usan todo su plazo y la Junta
pide el aporte el mismo día en que se pronuncia. -/
example : 30 + 60 = 90 := rfl

/-! ## Art. 30.1: reparto de utilidades -/

/-- Art. 30.1, numeral 2: el porcentaje que fija la Junta para la reserva
general "no será menor al treinta por ciento". -/
def porcentajeReservaValido (p : Nat) : Bool := decide (30 ≤ p) && decide (p ≤ 100)

/-- Art. 30.1, numeral 2: la reserva general recibe la parte de las utilidades
"hasta que esta sea igual al quinientos por ciento del capital autorizado y
pagado del Banco Central del Ecuador". Lo que falta para ese tope. -/
def faltaParaTopeDeReserva (reserva capital : Nat) : Nat := 5 * capital - reserva

/-- Destino de las utilidades de un ejercicio. -/
structure RepartoUtilidadesBCE where
  /-- Numeral 1: pérdidas acumuladas que se cubren. -/
  aPerdidas : Nat
  /-- Numeral 2: lo que va a la reserva general. -/
  aReserva : Nat
  /-- Numeral 3: el saldo que va al Presupuesto General del Estado. -/
  aPresupuesto : Nat
  deriving Repr, DecidableEq

/-- Art. 30.1: "el Banco Central del Ecuador destinará las utilidades conforme
el siguiente orden". Primero cubre las pérdidas acumuladas; del remanente, el
porcentaje `p` va a la reserva general sin pasar del tope (I-1408); el saldo va
al Presupuesto General del Estado. -/
def repartirUtilidadesBCE (utilidad perdidasAcumuladas reserva capital : Nat) (p : Nat) :
    RepartoUtilidadesBCE :=
  let aPerdidas := min utilidad perdidasAcumuladas
  let remanente := utilidad - aPerdidas
  let aReserva := min (porcentaje p remanente) (faltaParaTopeDeReserva reserva capital)
  { aPerdidas := aPerdidas, aReserva := aReserva, aPresupuesto := remanente - aReserva }

/-- Art. 30.1: "No podrá hacerse ninguna otra distribución de utilidades del
Banco Central del Ecuador a los referidos en este artículo." Las tres partes
suman exactamente la utilidad. -/
theorem reparto_completo (u l r c : Nat) (p : Nat) (hp : p ≤ 100) :
    let d := repartirUtilidadesBCE u l r c p
    d.aPerdidas + d.aReserva + d.aPresupuesto = u := by
  simp only [repartirUtilidadesBCE, porcentaje]
  have hx : (u - min u l) * p / 100 ≤ u - min u l := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm 100]
    exact Nat.mul_le_mul_left _ hp
  omega

/-- La reserva general nunca pasa del 500 % del capital por las utilidades. -/
theorem reserva_no_pasa_del_tope (u l r c : Nat) (p : Nat) (hr : r ≤ 5 * c) :
    r + (repartirUtilidadesBCE u l r c p).aReserva ≤ 5 * c := by
  simp only [repartirUtilidadesBCE, faltaParaTopeDeReserva]
  omega

/-- Mientras haya pérdidas acumuladas sin cubrir, nada va a la reserva ni al
Presupuesto General del Estado. -/
theorem primero_las_perdidas {u l : Nat} (h : u ≤ l) (r c : Nat) (p : Nat) :
    (repartirUtilidadesBCE u l r c p).aReserva = 0 ∧
      (repartirUtilidadesBCE u l r c p).aPresupuesto = 0 := by
  simp only [repartirUtilidadesBCE, porcentaje]
  have : u - min u l = 0 := by omega
  rw [this]
  simp

/-- Utilidad de US$ 50 millones, sin pérdidas, reserva de US$ 100 millones,
capital de US$ 100 millones y porcentaje de 30 %: US$ 15 millones a la reserva
y US$ 35 millones al Presupuesto. -/
example :
    repartirUtilidadesBCE (usd 50000000) 0 (usd 100000000) (usd 100000000) 30 =
      { aPerdidas := 0, aReserva := usd 15000000, aPresupuesto := usd 35000000 } := by decide

/-- Con la reserva a US$ 10 millones del tope, solo entran esos US$ 10
millones; el resto va al Presupuesto. -/
example :
    repartirUtilidadesBCE (usd 50000000) 0 (usd 490000000) (usd 100000000) 30 =
      { aPerdidas := 0, aReserva := usd 10000000, aPresupuesto := usd 40000000 } := by decide

/-! ## Art. 31: estados financieros -/

/-- Art. 31: "Dentro de los tres meses posteriores al cierre de su ejercicio
fiscal, el Banco Central del Ecuador presentará al ente rector de las finanzas
públicas y a la Asamblea Nacional, los estados financieros aprobados". -/
def estadosAnualesPresentadosATiempo (mesesDesdeElCierre : Nat) : Bool :=
  decide (mesesDesdeElCierre ≤ 3)

/-- Art. 31: "Dentro del plazo de treinta (30) días, desde la certificación de
los estados financieros anuales por la auditoría externa, el Banco Central del
Ecuador deberá publicar los estados financieros". -/
def estadosAnualesPublicadosATiempo (diasDesdeLaCertificacion : Nat) : Bool :=
  decide (diasDesdeLaCertificacion ≤ 30)

/-- Art. 31: "El Banco Central del Ecuador deberá publicar los estados
financieros mensuales, dentro del término de quince (15) días posteriores a la
fecha de cierre de cada mes." Días hábiles. -/
def estadosMensualesPublicadosATiempo (diasHabilesDesdeElCierre : Nat) : Bool :=
  decide (diasHabilesDesdeElCierre ≤ 15)

/-! ## Art. 34: presupuesto -/

/-- Art. 34: "Hasta noviembre de cada año, la Junta de Política y Regulación
Financiera y Monetaria aprobará el presupuesto anual del siguiente ejercicio
económico". Día de noviembre en que vence (I-1407). -/
def diaLimitePresupuestoBCE : Nat := 30

/-- Art. 34: el Banco Central remite la proforma "hasta quince (15) días antes
de la fecha límite para la aprobación del presupuesto". Día de noviembre. -/
def diaLimiteProformaBCE : Nat := diaLimitePresupuestoBCE - 15

/-- La proforma vence el 15 de noviembre. -/
theorem proforma_hasta_el_15 : diaLimiteProformaBCE = 15 := rfl

/-! ## Art. 33: regla de respaldo

Las funciones de cobertura miden si las reservas alcanzan. La disposición transitoria
quincuagésima tercera hace exigibles los porcentajes desde 2040; `cumpleReglaDeRespaldo` lo
recoge. -/

/-- Pasivos de los tres primeros sistemas del balance del Banco Central. -/
structure SistemasBCE where
  /-- Primer Sistema: moneda fraccionaria y depósitos de las otras sociedades
  de depósito. -/
  primero : Nat
  /-- Segundo Sistema: depósitos de otras entidades financieras. -/
  segundo : Nat
  /-- Tercer Sistema: depósitos del sector público no financiero, pagos
  pendientes y deuda externa propia. -/
  tercero : Nat
  deriving Repr

/-- Art. 33: los pasivos del Primer Sistema "deben ser cubiertos en un cien por
ciento con las reservas internacionales". -/
def cubrePrimerSistema (reservas : Nat) (s : SistemasBCE) : Bool :=
  decide (s.primero ≤ reservas)

/-- Art. 33: los del Segundo Sistema "deben ser cubiertos en un cien por ciento
con el monto remanente de las reservas internacionales, una vez cubiertos los
pasivos correspondientes al Primer Sistema". -/
def cubreSegundoSistema (reservas : Nat) (s : SistemasBCE) : Bool :=
  cubrePrimerSistema reservas s && decide (s.segundo ≤ reservas - s.primero)

/-- Art. 33: los del Tercer Sistema "deben ser cubiertos en un cien por ciento
con los activos de la reserva internacional, una vez que se haya cubierto
plenamente el segundo sistema". -/
def cubreTercerSistema (reservas : Nat) (s : SistemasBCE) : Bool :=
  cubreSegundoSistema reservas s && decide (s.tercero ≤ reservas - s.primero - s.segundo)

/-- Art. 33, Cuarto Sistema: "Una vez cubierto el Tercer Sistema, su remanente
se adicionará a los activos que cubren este Sistema." -/
def remanenteParaCuartoSistema (reservas : Nat) (s : SistemasBCE) : Nat :=
  reservas - s.primero - s.segundo - s.tercero

/-- Cubrir los tres sistemas en orden es lo mismo que tener reservas por la
suma de sus pasivos. -/
theorem respaldo_es_suma (r : Nat) (s : SistemasBCE) :
    cubreTercerSistema r s = decide (s.primero + s.segundo + s.tercero ≤ r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [cubreTercerSistema, cubreSegundoSistema, cubrePrimerSistema, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

/-- Cubierto el Tercer Sistema, el remanente y los pasivos de los tres sistemas
suman las reservas. -/
theorem remanente_exacto {r : Nat} {s : SistemasBCE} (h : cubreTercerSistema r s = true) :
    s.primero + s.segundo + s.tercero + remanenteParaCuartoSistema r s = r := by
  rw [respaldo_es_suma] at h
  have h' : s.primero + s.segundo + s.tercero ≤ r := of_decide_eq_true h
  simp only [remanenteParaCuartoSistema]
  omega

/-- Año desde el que se exigen los porcentajes del Art. 33 (transitoria quincuagésima tercera). -/
def anioDeLaReglaDeRespaldo : Nat := 2040

/-- Art. 33, con su transitoria: desde 2040 hay que cubrir los tres sistemas; antes, la falta de
cobertura no incumple la regla. -/
def cumpleReglaDeRespaldo (anio reservas : Nat) (s : SistemasBCE) : Bool :=
  decide (anio < anioDeLaReglaDeRespaldo) || cubreTercerSistema reservas s

/-- Antes de 2040 los porcentajes no se exigen, cualquiera sea la reserva. -/
theorem sin_exigencia_antes_de_2040 {a : Nat} (h : a < 2040) (r : Nat) (s : SistemasBCE) :
    cumpleReglaDeRespaldo a r s = true := by
  simp [cumpleReglaDeRespaldo, anioDeLaReglaDeRespaldo, h]

/-- Desde 2040 cumplir la regla es cubrir los tres sistemas. -/
theorem exigencia_desde_2040 {a : Nat} (h : 2040 ≤ a) (r : Nat) (s : SistemasBCE) :
    cumpleReglaDeRespaldo a r s = cubreTercerSistema r s := by
  have h' : ¬ a < 2040 := by omega
  simp [cumpleReglaDeRespaldo, anioDeLaReglaDeRespaldo, h']

/-- Art. 128: "Las operaciones de redescuento se podrán realizar cuando se haya
cumplido la regla de respaldo y únicamente con la liquidez en el cuarto
sistema una vez cubiertos los tres primeros." La liquidez propia del Cuarto
Sistema se recibe como dato (I-1409). La cobertura se exige en cualquier año, también antes
de 2040: el artículo la pide aparte de la regla de respaldo (I-1464). -/
def redescuentoPermitido (reservas liquidezPropiaCuarto monto : Nat) (s : SistemasBCE) :
    Bool :=
  cubreTercerSistema reservas s &&
    decide (monto ≤ liquidezPropiaCuarto + remanenteParaCuartoSistema reservas s)

/-- Un redescuento nunca se hace con reservas que respaldan los tres primeros
sistemas. -/
theorem redescuento_respeta_respaldo {r q m : Nat} {s : SistemasBCE}
    (h : redescuentoPermitido r q m s = true) :
    cubreTercerSistema r s = true ∧ m ≤ q + (r - s.primero - s.segundo - s.tercero) := by
  simp only [redescuentoPermitido, Bool.and_eq_true] at h
  exact ⟨h.1, of_decide_eq_true h.2⟩

/-- Con reservas de US$ 9.000 millones y pasivos de 5.000, 2.000 y 1.500
millones, quedan 500 millones para el Cuarto Sistema. -/
example :
    remanenteParaCuartoSistema (usd 9000000000)
      { primero := usd 5000000000, segundo := usd 2000000000, tercero := usd 1500000000 } =
      usd 500000000 := by decide

/-- Si el Primer Sistema no está cubierto, no hay redescuento. -/
example :
    redescuentoPermitido (usd 4000000000) (usd 1000000000) 1
      { primero := usd 5000000000, segundo := 0, tercero := 0 } = false := by decide

/-! ## Art. 56: prohibición de la financiación monetaria -/

/-- Operaciones del Banco Central con el sector público que nombra el Art. 56. -/
inductive OperacionConSectorPublico where
  /-- Numeral 1: préstamo directo o indirecto, o anticipo a corto plazo. -/
  | prestamoOAnticipo
  /-- Numeral 2: garantías para transacciones del sector público. -/
  | garantia
  /-- Numeral 3: transacción con un tercero que es condición previa de un
  préstamo al sector público. -/
  | transaccionCondicionante
  /-- Operación contingente necesaria para el comercio exterior del sector
  público. -/
  | contingenteComercioExterior
  /-- Compra, renovación o canje de valores públicos. -/
  | compraDeValoresPublicos
  /-- Recapitalización del Banco Central conforme al Art. 29. -/
  | recapitalizacionArt29
  deriving Repr, DecidableEq

/-- Art. 56: "El Banco Central del Ecuador no proporcionará financiamiento
directo ni indirecto al gobierno central". "Se exceptúa de éstas
prohibiciones a las operaciones contingentes necesarias para la actividad de
comercio exterior del sector público". "El Banco Central del Ecuador no
comprará valores emitidos por el Estado, por ninguna entidad estatal del
sector público, sin perjuicio de la recapitalización contemplada en el
artículo 29 de este Código." -/
def operacionPermitida : OperacionConSectorPublico → Bool
  | .contingenteComercioExterior => true
  | .recapitalizacionArt29 => true
  | _ => false

/-- Solo dos operaciones con el sector público están permitidas. -/
theorem solo_dos_excepciones (o : OperacionConSectorPublico) (h : operacionPermitida o = true) :
    o = .contingenteComercioExterior ∨ o = .recapitalizacionArt29 := by
  cases o <;> simp_all [operacionPermitida]

end LeyesEcuador.CodigoMonetario
