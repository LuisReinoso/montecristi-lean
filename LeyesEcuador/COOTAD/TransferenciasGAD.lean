import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Organismos

/-!
# Modelo de equidad territorial (COOTAD, Arts. 192, 193, 195, 197 a 198.1, 198.4 a 198.6, 199, 201 y 204)

Autor: Daniel Sánchez

Cuánto del presupuesto general del Estado reciben los gobiernos autónomos
descentralizados (GAD), cómo se reparte entre los niveles de gobierno, en qué
pueden gastarlo y qué pasa si un GAD provincial o municipal no cumple la regla
de asignación mínima prioritaria. El Art. 192 desarrolla el Art. 271 de la
Constitución: aquí se prueba que el 21 % y el 10 % respetan su piso, y que la
sanción del Art. 198.6 tampoco baja de él.

El dinero va en centavos y los porcentajes se redondean hacia abajo (I-01),
salvo donde se dice otra cosa. El inciso primero del Art. 192 y los Arts. 198.1
a 198.6 son los que dejó la ley del R.O.-6S. 229 (23-II-2026). El Art. 198.2
(gasto computable), que cambió la reforma del 9-XII-2026, está en
`CootadReformaGestion.lean`.
-/

namespace LeyesEcuador.COOTAD

open Constitucion

/-! ## Art. 192: monto total y reparto por nivel de gobierno -/

/-- Art. 192, inciso primero: "Los Gobiernos Autónomos Descentralizados
participarán del veintiuno por ciento (21%) de ingresos permanentes y del diez
por ciento (10%) de los no permanentes del presupuesto general del Estado."
Porcentajes del Art. 192. -/
def porcentajeIngresosPermanentes : Nat := 21

def porcentajeIngresosNoPermanentes : Nat := 10

/-- Art. 192: monto que reciben los GAD que cumplen la regla del Art. 198.1,
con los ingresos del Estado del Art. 271 de la Constitución. Del 10 % de los
no permanentes se excluyen los de endeudamiento, como en el Art. 271 (I-702). -/
def montoTotalATransferir (i : IngresosEstado) : Centavos :=
  porcentaje porcentajeIngresosPermanentes i.permanentes
    + porcentaje porcentajeIngresosNoPermanentes (i.noPermanentes - i.endeudamiento)

/-- Art. 192, inciso primero: "caso contrario, el cálculo para las
transferencias a cada uno de ellos, no excederá los porcentajes establecidos en
el artículo 271 de la Constitución de la República." Art. 198.6: "el ente rector
de las finanzas públicas aplicará los porcentajes establecidos en el artículo
271 de la Constitución de la República". El quince y el cinco por ciento del
Art. 271 son un piso; el modelo los aplica redondeando hacia arriba para no
quedar por debajo de él (I-701). -/
def montoConPorcentajesDel271 (i : IngresosEstado) : Centavos :=
  (i.permanentes * 15 + 99) / 100 + ((i.noPermanentes - i.endeudamiento) * 5 + 99) / 100

/-- Monto según el GAD cumpla o no la regla de asignación mínima prioritaria
(Arts. 192 y 198.6). Los GAD parroquiales rurales no están sujetos a la regla:
para ellos `cumpleRegla` es siempre verdadero. -/
def montoSegunRegla (i : IngresosEstado) (cumpleRegla : Bool) : Centavos :=
  if cumpleRegla then montoTotalATransferir i else montoConPorcentajesDel271 i

/-- El 21 % y el 10 % cumplen el piso del Art. 271 de la Constitución, aun
redondeados hacia abajo, desde un dólar de ingresos en cada tipo. -/
theorem monto_192_cumple_271 (i : IngresosEstado)
    (hp : 100 ≤ i.permanentes) (hn : 100 ≤ i.noPermanentes - i.endeudamiento ∨
      i.noPermanentes - i.endeudamiento = 0) :
    cumpleArt271 i (porcentaje 21 i.permanentes)
      (porcentaje 10 (i.noPermanentes - i.endeudamiento)) = true := by
  unfold cumpleArt271 porcentaje
  simp only [Centavos] at *
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · have := Nat.div_mul_le_self (i.permanentes * 21) 100
    have := Nat.lt_div_mul_add (a := i.permanentes * 21) (b := 100) (by omega)
    omega
  · rcases hn with hn | hn
    · have := Nat.lt_div_mul_add (a := (i.noPermanentes - i.endeudamiento) * 10) (b := 100)
        (by omega)
      omega
    · rw [hn]; simp

/-- La sanción del Art. 198.6 nunca baja del piso del Art. 271. -/
theorem sancion_cumple_271 (i : IngresosEstado) :
    cumpleArt271 i ((i.permanentes * 15 + 99) / 100)
      (((i.noPermanentes - i.endeudamiento) * 5 + 99) / 100) = true := by
  unfold cumpleArt271
  simp only [Centavos] at *
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · have := Nat.lt_div_mul_add (a := i.permanentes * 15 + 99) (b := 100) (by omega)
    omega
  · have := Nat.lt_div_mul_add (a := (i.noPermanentes - i.endeudamiento) * 5 + 99) (b := 100)
      (by omega)
    omega

/-- Incumplir la regla nunca da más que cumplirla, desde un dólar de ingresos
en cada tipo (con menos, el redondeo hacia arriba del piso puede pasar al 21 %
redondeado hacia abajo). -/
theorem incumplir_no_da_mas (i : IngresosEstado) (hp : 100 ≤ i.permanentes)
    (hn : 100 ≤ i.noPermanentes - i.endeudamiento) :
    montoSegunRegla i false ≤ montoSegunRegla i true := by
  unfold montoSegunRegla montoConPorcentajesDel271 montoTotalATransferir porcentaje
    porcentajeIngresosPermanentes porcentajeIngresosNoPermanentes
  simp only [Centavos] at *
  simp only [Bool.false_eq_true, ite_false, ite_true]
  have h1 := Nat.div_mul_le_self (i.permanentes * 15 + 99) 100
  have h2 := Nat.lt_div_mul_add (a := i.permanentes * 21) (b := 100) (by omega)
  have h3 := Nat.div_mul_le_self ((i.noPermanentes - i.endeudamiento) * 5 + 99) 100
  have h4 := Nat.lt_div_mul_add (a := (i.noPermanentes - i.endeudamiento) * 10) (b := 100)
    (by omega)
  omega

/-- Con 10 000 millones de ingresos permanentes y 2 000 millones de no
permanentes sin deuda (cifras de ejemplo), los GAD reciben 2 300 millones si
cumplen la regla y 1 600 millones si no. -/
example : montoSegunRegla ⟨usd 10000000000, usd 2000000000, 0⟩ true = usd 2300000000 := by
  decide

example : montoSegunRegla ⟨usd 10000000000, usd 2000000000, 0⟩ false = usd 1600000000 := by
  decide

/-- Art. 192, inciso segundo: "el monto total a transferir se distribuirá entre
los gobiernos autónomos descentralizados en la siguiente proporción: veintisiete
por ciento (27%) para los consejos provinciales; sesenta y siete por ciento
(67%) para los municipios y distritos metropolitanos; y, seis por ciento (6%)
para las juntas parroquiales." -/
inductive NivelGAD where
  | provincial
  | municipalOMetropolitano
  | parroquialRural
  deriving Repr, DecidableEq

def porcentajeDelNivel : NivelGAD → Nat
  | .provincial => 27
  | .municipalOMetropolitano => 67
  | .parroquialRural => 6

/-- Lo que corresponde a cada nivel de gobierno. El Art. 192 no nombra a los
gobiernos regionales, que todavía no existen (I-703). -/
def montoDelNivel (total : Centavos) (n : NivelGAD) : Centavos :=
  porcentaje (porcentajeDelNivel n) total

/-- Los tres porcentajes suman cien. -/
theorem reparto_suma_cien :
    porcentajeDelNivel .provincial + porcentajeDelNivel .municipalOMetropolitano
      + porcentajeDelNivel .parroquialRural = 100 := rfl

/-- El reparto nunca entrega más que el monto total. -/
theorem reparto_no_excede (total : Centavos) :
    montoDelNivel total .provincial + montoDelNivel total .municipalOMetropolitano
      + montoDelNivel total .parroquialRural ≤ total := by
  simp only [Centavos] at *
  simp only [montoDelNivel, porcentaje, porcentajeDelNivel]
  have h1 := Nat.div_mul_le_self (total * 27) 100
  have h2 := Nat.div_mul_le_self (total * 67) 100
  have h3 := Nat.div_mul_le_self (total * 6) 100
  omega

/-- Lo que se pierde por redondear es menos de tres centavos. -/
theorem reparto_pierde_menos_de_tres_centavos (total : Centavos) :
    total < montoDelNivel total .provincial + montoDelNivel total .municipalOMetropolitano
      + montoDelNivel total .parroquialRural + 3 := by
  simp only [Centavos] at *
  simp only [montoDelNivel, porcentaje, porcentajeDelNivel]
  have h1 := Nat.lt_div_mul_add (a := total * 27) (b := 100) (by omega)
  have h2 := Nat.lt_div_mul_add (a := total * 67) (b := 100) (by omega)
  have h3 := Nat.lt_div_mul_add (a := total * 6) (b := 100) (by omega)
  omega

/-- Los municipios reciben más que los consejos provinciales y las juntas
parroquiales juntos. -/
theorem municipios_reciben_mas (total : Centavos) :
    montoDelNivel total .provincial + montoDelNivel total .parroquialRural
      ≤ montoDelNivel total .municipalOMetropolitano := by
  simp only [Centavos] at *
  simp only [montoDelNivel, porcentaje, porcentajeDelNivel]
  have h1 := Nat.div_mul_le_self (total * 27) 100
  have h2 := Nat.div_mul_le_self (total * 6) 100
  have h3 := Nat.lt_div_mul_add (a := total * 67) (b := 100) (by omega)
  omega

example : montoDelNivel (usd 2300000000) .provincial = usd 621000000 := by decide
example : montoDelNivel (usd 2300000000) .municipalOMetropolitano = usd 1541000000 := by decide
example : montoDelNivel (usd 2300000000) .parroquialRural = usd 138000000 := by decide

/-! ## Art. 193: los dos tramos -/

/-- Art. 193, literal a): "La distribución de las transferencias a los
gobiernos autónomos descentralizados tomará el 2010 como año base y repartirá
el monto que por ley les haya correspondido a los gobiernos autónomos en ese
año." Literal b): "El monto excedente del total del veintiuno por ciento (21%)
de ingresos permanentes y diez por ciento (10%) de ingresos". Primer tramo: lo
del año 2010; segundo tramo: el excedente. Si el total no llega al monto de
2010, el modelo reparte todo en el primer tramo y el segundo queda en cero
(I-704). -/
def primerTramo (total monto2010 : Centavos) : Centavos := min total monto2010

def segundoTramo (total monto2010 : Centavos) : Centavos := total - monto2010

/-- Los dos tramos reparten exactamente el monto total. -/
theorem tramos_suman_el_total (total monto2010 : Centavos) :
    primerTramo total monto2010 + segundoTramo total monto2010 = total := by
  simp only [Centavos] at *
  simp only [primerTramo, segundoTramo]
  omega

/-- Un monto total mayor nunca achica el segundo tramo. -/
theorem segundo_tramo_monotono {a b : Centavos} (m : Centavos) (h : a ≤ b) :
    segundoTramo a m ≤ segundoTramo b m := by
  simp only [Centavos] at *
  simp only [segundoTramo]
  omega

/-! ## Art. 195, literal f): esfuerzo administrativo -/

/-- Art. 195, literal f): "La distribución de recursos por este criterio se
realizará asignando el cincuenta por ciento (50%) en partes iguales a todos los
gobiernos autónomos descentralizados". Parte igual que recibe cada uno de
`gads` gobiernos, redondeada hacia abajo. El otro cincuenta por ciento sigue
una fórmula que Lexis no reproduce. -/
def parteIgualEsfuerzoAdministrativo (montoDelCriterio gads : Nat) : Centavos :=
  porcentaje 50 montoDelCriterio / gads

/-- Las partes iguales no suman más que la mitad del monto del criterio. -/
theorem partes_iguales_no_exceden (m g : Nat) :
    g * parteIgualEsfuerzoAdministrativo m g ≤ porcentaje 50 m := by
  simp only [parteIgualEsfuerzoAdministrativo]
  exact Nat.mul_div_le _ _

/-! ## Arts. 197 y 199: revisión de la ponderación e información -/

/-- Art. 197: "Cada cuatro años, después de la primera modificación efectuada a
los dos años de vigencia de este Código". Años de vigencia del Código en que
toca revisar la ponderación: el segundo y después cada cuatro (I-705). -/
def tocaRevisarPonderacion (aniosDeVigencia : Nat) : Bool :=
  2 ≤ aniosDeVigencia && (aniosDeVigencia - 2) % 4 == 0

/-- Desde 2010, las revisiones tocan en 2012, 2016, 2020, 2024 y 2028. -/
example : ([2012, 2016, 2020, 2024, 2028].map (fun a => tocaRevisarPonderacion (a - 2010)))
    = [true, true, true, true, true] := by decide

example : tocaRevisarPonderacion (2026 - 2010) = false := by decide

/-- Entre dos revisiones pasan cuatro años. -/
theorem revision_cada_cuatro_anios (n : Nat) (h : tocaRevisarPonderacion n = true) :
    tocaRevisarPonderacion (n + 4) = true := by
  simp only [tocaRevisarPonderacion, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  omega

/-- Art. 199: "se considerarán los promedios de los últimos tres años de
información disponible." Promedio de los tres últimos años de una serie anual
(del año más antiguo al más reciente), redondeado hacia abajo. -/
def promedioUltimosTresAnios (serie : List Nat) : Nat :=
  (serie.reverse.take 3).sum / 3

example : promedioUltimosTresAnios [10, 20, 30, 40] = 30 := by decide

/-! ## Art. 198: destino de las transferencias -/

/-- Art. 198, inciso primero: "podrán financiar hasta el treinta por ciento
(30%) de gastos permanentes, y un mínimo del setenta por ciento (70%) de gastos
no permanentes". El modelo lee los porcentajes sobre la transferencia: lo que se
gasta en gasto permanente no pasa del 30 % y lo que va a gasto no permanente es
al menos el 70 % (I-706). Además: "Las transferencias provenientes del diez por ciento
(10%) de los ingresos no permanentes del Presupuesto General del Estado, deberán
financiar egresos no permanentes." El gasto permanente solo puede salir del resto. -/
def destinoGeneralValido (transferencia deIngresosNoPermanentes gastoPermanente
    gastoNoPermanente : Centavos) : Bool :=
  gastoPermanente * 100 ≤ transferencia * 30 && transferencia * 70 ≤ gastoNoPermanente * 100 &&
    gastoPermanente ≤ transferencia - deIngresosNoPermanentes

/-- De 100, con 80 de ingresos no permanentes, no se pueden gastar 30 en gasto permanente. -/
example : destinoGeneralValido 100 80 30 70 = false ∧ destinoGeneralValido 100 80 20 80 = true := by
  decide

/-- Art. 198, inciso segundo: "cuya transferencia por ingresos permanentes y no
permanentes sea inferior a quinientos setenta salarios básicos unificados del
trabajador (570 SBU), podrán destinar a gasto permanente un máximo de ciento
setenta salarios básicos unificados del trabajador (170 SBU)", y si es "inferior
a doscientos salarios básicos unificados del trabajador (200 SBU), deberán
destinar al menos el diez por ciento (10%) de dichos ingresos a gasto no
permanente." Tope del gasto permanente de una junta parroquial; los porcentajes
se redondean hacia abajo (I-01). El modelo aplica el tope de 170 SBU en lugar
del 30 %, al pie de la letra (I-707). -/
def topeGastoPermanenteParroquial (transferencia sbu : Centavos) : Centavos :=
  if transferencia < 200 * sbu then min (170 * sbu) (transferencia * 90 / 100)
  else if transferencia < 570 * sbu then 170 * sbu
  else transferencia * 30 / 100

/-- Una junta con menos de 200 SBU destina al menos el diez por ciento a gasto
no permanente. -/
theorem junta_pequena_deja_diez_por_ciento (t sbu : Centavos) (h : t < 200 * sbu) :
    topeGastoPermanenteParroquial t sbu * 100 ≤ t * 90 := by
  simp only [Centavos] at *
  simp only [topeGastoPermanenteParroquial, h, ite_true]
  have := Nat.div_mul_le_self (t * 90) 100
  omega

/-- Con el salario básico de 2026 (US$ 482), una junta que recibe 400 SBU
puede gastar en lo permanente 170 SBU, más que el 30 % (120 SBU). -/
example : topeGastoPermanenteParroquial (400 * usd 482) (usd 482) = 170 * usd 482 := by decide

/-- Pero cerca del límite de 570 SBU el tope de 170 SBU es menor que el 30 %:
con 569 SBU el 30 % serían 170,7 SBU. Al llegar a 570 SBU el tope salta de
170 a 171 SBU. -/
example : topeGastoPermanenteParroquial (569 * usd 482) (usd 482)
    < 569 * usd 482 * 30 / 100 := by decide

example : topeGastoPermanenteParroquial (570 * usd 482) (usd 482) = 171 * usd 482 := by decide

/-! ## Art. 198.1: regla de asignación mínima prioritaria -/

/-- Art. 198.1: "Para egresos no financieros se considerarán a todos los grupos
de egresos del Clasificador Presupuestario, a excepción de los siguientes:"
grupos 56, 87, 96, 97, 98 y 99. -/
def grupoExcluido (grupo : Nat) : Bool := grupo ∈ [56, 87, 96, 97, 98, 99]

/-- Egresos no financieros: la suma de los grupos que no están excluidos. Cada
egreso es un par (grupo del clasificador, monto). -/
def egresosNoFinancieros (egresos : List (Nat × Centavos)) : Centavos :=
  ((egresos.filter (fun e => !grupoExcluido e.1)).map Prod.snd).sum

/-- Porcentaje mínimo de la regla según el año. La transitoria primera de la ley del R.O.-6S. 229
(23-II-2026) la aplica por etapas: 65 % en 2026, contado desde el 1 de junio, 68 % en 2027 y 70 %
desde 2028. La regla no existía antes de 2026. -/
def porcentajeAsignacionMinima (anio : Nat) : Nat :=
  if anio ≤ 2026 then 65 else if anio = 2027 then 68 else 70

/-- Desde 2028 rige el 70 % del Art. 198.1. -/
theorem asignacion_plena_desde_2028 {anio : Nat} (h : 2028 ≤ anio) :
    porcentajeAsignacionMinima anio = 70 := by
  have h1 : ¬ anio ≤ 2026 := by omega
  have h2 : ¬ anio = 2027 := by omega
  simp [porcentajeAsignacionMinima, h1, h2]

/-- Art. 198.1: "deberán destinar al menos el setenta por ciento (70%) del
presupuesto institucional anual codificado de egresos no financieros a gasto no
permanente de inversión, mantenimiento y reposición de infraestructura". Se
compara sin redondear, con el porcentaje del año (`porcentajeAsignacionMinima`). -/
def cumpleReglaAsignacionMinima (anio : Nat) (egresos : List (Nat × Centavos))
    (gastoComputable : Centavos) : Bool :=
  egresosNoFinancieros egresos * porcentajeAsignacionMinima anio ≤ gastoComputable * 100

/-- Pagar deuda (grupo 96) no cambia los egresos no financieros. -/
theorem amortizacion_no_cuenta (egresos : List (Nat × Centavos)) (m : Centavos) :
    egresosNoFinancieros ((96, m) :: egresos) = egresosNoFinancieros egresos := by
  simp [egresosNoFinancieros, grupoExcluido]

/-- Con egresos de personal (grupo 51) por 30 y de obra pública (grupo 75) por
70, más 50 de deuda (grupo 96), en 2028 la regla se cumple con 70 de gasto
computable y no con 69. En 2027 basta 68 y en 2026, 65. -/
example : cumpleReglaAsignacionMinima 2028 [(51, 30), (75, 70), (96, 50)] 70 = true := by decide
example : cumpleReglaAsignacionMinima 2028 [(51, 30), (75, 70), (96, 50)] 69 = false := by decide
example : cumpleReglaAsignacionMinima 2027 [(51, 30), (75, 70), (96, 50)] 68 = true := by decide
example : cumpleReglaAsignacionMinima 2027 [(51, 30), (75, 70), (96, 50)] 67 = false := by decide
example : cumpleReglaAsignacionMinima 2026 [(51, 30), (75, 70), (96, 50)] 65 = true := by decide
example : cumpleReglaAsignacionMinima 2026 [(51, 30), (75, 70), (96, 50)] 64 = false := by decide

/-- El porcentaje exigido nunca baja: quien cumple en un año cumple con el de los anteriores. -/
theorem cumplir_despues_cumple_antes {a b : Nat} (h : a ≤ b) (es : List (Nat × Centavos))
    (g : Centavos) (hb : cumpleReglaAsignacionMinima b es g = true) :
    cumpleReglaAsignacionMinima a es g = true := by
  have hp : porcentajeAsignacionMinima a ≤ porcentajeAsignacionMinima b := by
    unfold porcentajeAsignacionMinima; repeat' split
    all_goals omega
  simp only [cumpleReglaAsignacionMinima, decide_eq_true_eq] at *
  exact Nat.le_trans (Nat.mul_le_mul_left _ hp) hb

/-! ## Arts. 198.4 y 198.5: publicación y seguimiento trimestral -/

/-- Art. 198.4: "deberá ser publicada en los portales institucionales hasta el
día quince (15) del mes siguiente a cada trimestre". Mes (1 a 12) en que vence
la publicación del trimestre `t` (1 a 4); el del cuarto trimestre vence en
enero del año siguiente. -/
def mesLimitePublicacion (t : Nat) : Nat := 3 * t % 12 + 1

def diaLimitePublicacion : Nat := 15

example : [1, 2, 3, 4].map mesLimitePublicacion = [4, 7, 10, 1] := by decide

/-- Art. 198.5: "realizará el informe de seguimiento trimestral dentro de los
sesenta (60) días siguientes a la terminación de cada trimestre". Días contados
desde el último día del trimestre (I-708). -/
def seguimientoEnPlazo (diasDesdeFinDelTrimestre : Nat) : Bool := diasDesdeFinDelTrimestre ≤ 60

example : seguimientoEnPlazo 60 = true := by decide
example : seguimientoEnPlazo 61 = false := by decide

/-! ## Arts. 201 y 204: pisos de las transferencias -/

/-- Art. 201: "El monto de las transferencias del gobierno central a los
gobiernos autónomos descentralizados no será, en ningún caso, inferior al monto
asignado en el presupuesto del ejercicio fiscal del año 2008." -/
def montoConGarantia2008 (calculado monto2008 : Centavos) : Centavos := max calculado monto2008

theorem garantia_2008 (c m : Centavos) : m ≤ montoConGarantia2008 c m := Nat.le_max_right c m

theorem garantia_no_resta (c m : Centavos) : c ≤ montoConGarantia2008 c m := Nat.le_max_left c m

/-- Art. 204: "Estas transferencias serán financiadas por lo menos con los
mismos recursos que el gobierno central ha destinado históricamente para el
ejercicio de estas competencias, calculado en base al promedio de los últimos
cuatro años." Piso de las transferencias por nuevas competencias, con el gasto
de cada año del más antiguo al más reciente; el promedio se redondea hacia
abajo. -/
def pisoNuevasCompetencias (gastoHistorico : List Centavos) : Centavos :=
  (gastoHistorico.reverse.take 4).sum / 4

def transferenciaNuevasCompetenciasValida (transferencia : Centavos)
    (gastoHistorico : List Centavos) : Bool :=
  pisoNuevasCompetencias gastoHistorico ≤ transferencia

/-- Si el gobierno central gastó lo mismo cada año, el piso es ese gasto. -/
theorem piso_constante (x : Centavos) : pisoNuevasCompetencias [x, x, x, x] = x := by
  simp only [Centavos] at *
  simp only [pisoNuevasCompetencias, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.take, List.sum_cons, List.sum_nil]
  omega

example : transferenciaNuevasCompetenciasValida 25 [100, 10, 20, 30, 40] = true := by decide
example : transferenciaNuevasCompetenciasValida 24 [100, 10, 20, 30, 40] = false := by decide

end LeyesEcuador.COOTAD
