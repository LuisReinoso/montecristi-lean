import LeyesEcuador.CodigoFuncionJudicial.CofjInhabilidades
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Notarías (Código Orgánico de la Función Judicial, Arts. 298, 299, 300, 301, 301.1, 301.2, 303, 304, 306 y 307)

Autor: Daniel Sánchez

Quién puede ser notario, cuánto dura, cómo se le evalúa y qué parte de sus ingresos va al Estado. La
sentencia 35-12-IN/20 quitó del Art. 304 la frase sobre la recaudación directa de tasas; los tramos de la
participación siguen vigentes, aunque el Consejo de la Judicatura puede cambiar los porcentajes por
resolución.

Hay por eso dos cálculos. El del Código, que no dice si cada porcentaje se aplica a todo el excedente o solo a
la parte que cae en su tramo, se hace de las dos maneras. El del Consejo es la tabla de la Resolución 056-2026
(R.O.-5S. 268, 20-IV-2026), que reemplazó a la de la Resolución 005-2023. No se buscó en todo el Registro
Oficial si otra resolución la cambió después.
-/

namespace LeyesEcuador.CodigoFuncionJudicial

open CodigoTributario (Fecha diasDelMes)

/-! ## Arts. 299 y 300: requisitos y duración -/

/-- Art. 299: "Ser ecuatoriana o ecuatoriano y hallarse en goce de los derechos de participación política", tener título y haber
ejercido "por un lapso no menor de tres años." -/
def puedeSerNotario (a : Constitucion.Abogado) : Bool :=
  a.ecuatoriano && a.enGoceDerechosPoliticos && a.tituloTercerNivelDerecho && a.probidadNotoria &&
    decide (3 ≤ a.aniosAbogacia)

/-- El Código agrega la nacionalidad y el goce de derechos, que el Art. 200 de la Constitución no menciona. -/
theorem codigo_agrega_nacionalidad (a : Constitucion.Abogado) :
    puedeSerNotario a = (Constitucion.cumpleArt200 a && a.ecuatoriano && a.enGoceDerechosPoliticos) := by
  simp only [puedeSerNotario, Constitucion.cumpleArt200]
  cases a.ecuatoriano <;> cases a.enGoceDerechosPoliticos <;> cases a.tituloTercerNivelDerecho <;>
    cases a.probidadNotoria <;> simp

/-- Art. 300: duran "un período de seis años. Podrá reelegirse por una sola vez para la misma u otra notaría, quien ha cumplido con
la evaluación de los estándares de rendimiento". -/
def puedeReelegirse (periodosCumplidos : Nat) (cumplioLaEvaluacion : Bool) : Bool :=
  decide (periodosCumplidos = 1) && cumplioLaEvaluacion

/-- Años que alcanza a servir un notario. -/
def aniosDeNotario (cumplioLaEvaluacion : Bool) : Nat := if puedeReelegirse 1 cumplioLaEvaluacion then 6 + 6 else 6

/-- Doce años como máximo, igual que en la Constitución; cambiar de notaría no da un tercer período. -/
theorem doce_anios_como_maximo (e : Bool) :
    aniosDeNotario e ≤ Constitucion.aniosMaximosNotario ∧ puedeReelegirse 2 e = false := by
  cases e <;> decide

/-! ## Art. 301.1: el suplente -/

/-- Art. 301.1: el suplente "debe reunir los mismos requisitos que el titular" y "no podrá ser su cónyuge o conviviente o pariente
hasta el segundo grado de consanguinidad ni primero de afinidad". -/
def puedeSerSuplente (a : Constitucion.Abogado) (vinculo : LOSEP.Vinculo) : Bool :=
  puedeSerNotario a && vinculo != .conyuge && vinculo != .unionDeHecho && !LOSEP.parienteHasta 2 1 vinculo

/-- El parentesco prohibido es más corto que en el resto de la Función Judicial: un sobrino o un cuñado puede ser suplente,
aunque no podría trabajar en el mismo juzgado (Art. 78). -/
theorem sobrino_puede_ser_suplente (a : Constitucion.Abogado) (h : puedeSerNotario a = true) :
    puedeSerSuplente a (.consanguinidad 3) = true ∧ puedeSerSuplente a (.afinidad 2) = true ∧
      incompatiblePorFamilia .ninguno (.consanguinidad 3) = true := by
  simp only [puedeSerSuplente, h, Bool.true_and]
  decide

/-- Por qué falta el titular. -/
inductive AusenciaDelNotario where
  | temporal
  | suspensionDisciplinaria
  | destitucion
  deriving Repr, DecidableEq

/-- Art. 301.1: el suplente "lo reemplazará en casos de ausencia temporal", y "En ningún caso, la notaría o notario suplente
reemplazará al titular cuando la ausencia se deba por suspensión o destitución". -/
def reemplazaElSuplente (c : AusenciaDelNotario) : Bool := c == .temporal

/-! ## Art. 301.2: la evaluación -/

/-- Art. 301.2: hay trece estándares y "Todos los estándares serán evaluados con el mismo valor y la puntuación final será de cien
puntos." Puntaje multiplicado por trece, si cada estándar se cumple o no se cumple (I-2532). -/
def puntajePorTrece (estandaresCumplidos : Nat) : Nat := 100 * estandaresCumplidos

/-- Art. 301.2: "El incumplimiento de al menos setenta puntos en las dos evaluaciones será causal de remoción y de inhabilitación para la
reelección." -/
def llegaASetenta (estandaresCumplidos : Nat) : Bool := decide (70 * 13 ≤ puntajePorTrece estandaresCumplidos)

/-- Hacen falta diez estándares de trece: con nueve el puntaje es 69,2. -/
theorem diez_de_trece (n : Nat) : llegaASetenta n = true ↔ 10 ≤ n := by
  unfold llegaASetenta puntajePorTrece
  rw [decide_eq_true_iff]
  omega

/-- Se evalúa "a mitad del período" y antes de terminarlo. Solo fallar las dos veces remueve. -/
def seRemueveAlNotario (aLaMitad alFinal : Nat) : Bool := !llegaASetenta aLaMitad && !llegaASetenta alFinal

/-- Un notario que falla la primera evaluación y pasa la segunda sigue y puede reelegirse. -/
example : seRemueveAlNotario 9 10 = false ∧ seRemueveAlNotario 9 9 = true := by decide

/-! ## Arts. 303 y 304: lo que cobra y lo que entrega al Estado -/

/-- Art. 303: quien "cobre valores no establecidos por el Consejo de la Judicatura, comete una falta susceptible de destitución." -/
def cobroPermitido (tarifaDelConsejo : Option Nat) (cobrado : Nat) : Bool := tarifaDelConsejo == some cobrado

/-- Porcentaje del tramo en que cae el ingreso bruto. Art. 304: "diez por ciento (10%) del excedente" entre la categoría cinco y la
diez; "veinte por ciento (20%) del excedente" hasta "el duplo de ésta"; "treinta por ciento (30%) del excedente" hasta "el
cuádruplo de ésta"; y después "cincuenta y uno por ciento (51%) del excedente". `c5` y `c10` son las remuneraciones de esas
categorías. -/
def porcentajeDelTramo (c5 c10 ingreso : Nat) : Nat :=
  if ingreso ≤ c5 then 0
  else if ingreso ≤ c10 then 10
  else if ingreso ≤ 2 * c10 then 20
  else if ingreso ≤ 4 * c10 then 30
  else 51

/-- Lectura literal del Art. 304: el porcentaje del tramo se aplica a todo el excedente "una vez descontado el monto equivalente a la
remuneración de un funcionario judicial de la categoría 5". En centésimas de centavo. Es la que se usa (I-2533). -/
def participacionDelEstado (c5 c10 ingreso : Nat) : Nat := porcentajeDelTramo c5 c10 ingreso * (ingreso - c5)

/-- Lectura por tramos: cada porcentaje grava solo la parte del ingreso que cae en su tramo, como en el impuesto a la renta. -/
def participacionPorTramos (c5 c10 ingreso : Nat) : Nat :=
  10 * (min ingreso c10 - c5) + 20 * (min ingreso (2 * c10) - c10) + 30 * (min ingreso (4 * c10) - 2 * c10) +
    51 * (ingreso - 4 * c10)

/-- Leído a la letra, el Estado nunca recibe menos que con la lectura por tramos. -/
theorem literal_recauda_mas (c5 c10 i : Nat) (h : c5 ≤ c10) :
    participacionPorTramos c5 c10 i ≤ participacionDelEstado c5 c10 i := by
  unfold participacionPorTramos participacionDelEstado porcentajeDelTramo
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

/-- Con remuneraciones de ejemplo de 3000 y 5000 dólares, y con los tramos del Código, pasar de 5000 a 5001 dólares de ingreso duplica la participación, de 200 a 400
dólares: el notario que gana un dólar más se queda con 199 dólares menos. Por tramos no pasaría. -/
theorem un_dolar_mas_cuesta_doscientos :
    participacionDelEstado (usd 3000) (usd 5000) (usd 5000) = 100 * usd 200 ∧
      participacionDelEstado (usd 3000) (usd 5000) (usd 5001) = 100 * (usd 400 + 20) ∧
      participacionPorTramos (usd 3000) (usd 5000) (usd 5001) = 100 * (usd 200 + 20) := by decide

/-- Con la lectura por tramos, facturar más nunca deja menos al notario. -/
theorem por_tramos_nunca_pierde (c5 c10 i j : Nat) (h : c5 ≤ c10) (hij : i ≤ j) :
    100 * i - participacionPorTramos c5 c10 i ≤ 100 * j - participacionPorTramos c5 c10 j := by
  unfold participacionPorTramos
  simp only [Nat.min_def]
  repeat' split
  all_goals omega

/-- Con cualquiera de las dos, conserva al menos la remuneración de la categoría cinco. -/
theorem conserva_la_categoria_cinco (c5 c10 i : Nat) (h : c5 ≤ i) :
    100 * c5 ≤ 100 * i - participacionDelEstado c5 c10 i := by
  unfold participacionDelEstado porcentajeDelTramo
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

/-- Tabla de la Resolución 056-2026 del Consejo de la Judicatura, que el Art. 304 permite: los porcentajes "podrán ser modificados por el Consejo de la
Judicatura, mediante resolución, según las necesidades del servicio." Cada fila tiene el límite superior del tramo en dólares, el valor fijo en
salarios básicos y el porcentaje. Desde 100 000 dólares rige `ultimoTramo`. -/
def tablaDelConsejo : List (Nat × Nat × Nat) :=
  [(5011, 0, 0), (10000, 2, 5), (15000, 4, 10), (20000, 6, 15), (25000, 8, 20), (30000, 10, 25), (35000, 12, 30), (40000, 14, 35),
    (45000, 16, 37), (50000, 20, 39), (55000, 30, 41), (60000, 40, 42), (65000, 50, 43), (70000, 60, 44), (75000, 70, 45),
    (80000, 78, 46), (85000, 84, 47), (90000, 90, 48), (95000, 96, 49), (100000, 102, 50)]

/-- Último tramo de la tabla del Art. 304 fijada por la Resolución 056-2026: 108 salarios básicos y 51 por ciento. -/
def ultimoTramo : Nat × Nat × Nat := (0, 108, 51)

/-- Fila que toca a un ingreso mensual en centavos. -/
def filaDelIngreso (ingreso : Nat) : Nat × Nat × Nat :=
  (tablaDelConsejo.find? fun f => decide (ingreso ≤ usd f.1)).getD ultimoTramo

/-- Participación según la tabla del Consejo, en centésimas de centavo. `descuento` es lo que se resta del ingreso antes de aplicar el porcentaje: la
resolución de 2026 nombra la remuneración de la categoría cinco y la de 2023 el límite inferior del tramo (I-2539). -/
def participacionConTabla (salarioBasico descuento ingreso : Nat) : Nat :=
  100 * (filaDelIngreso ingreso).2.1 * salarioBasico + (filaDelIngreso ingreso).2.2 * (ingreso - descuento)

/-- El valor fijo salta de tramo en tramo. En 2026, pasar de 50 000 dólares facturados a un centavo más sube la participación al menos 2870 dólares si se
descuenta el límite inferior de cada tramo. -/
theorem un_centavo_cuesta_2870 :
    Acuerdos.salarioBasico 2026 = some (usd 482) ∧
      participacionConTabla (usd 482) (usd 45000) (usd 50000) + 100 * usd 2870 ≤
        participacionConTabla (usd 482) (usd 50000) (usd 50000 + 1) := by decide

/-- Si se descuenta la remuneración de la categoría cinco, cualquiera que sea, el salto es de 4820 dólares o más. -/
theorem un_centavo_cuesta_4820 (c5 : Nat) :
    participacionConTabla (usd 482) c5 (usd 50000) + 100 * usd 4820 ≤ participacionConTabla (usd 482) c5 (usd 50000 + 1) := by
  have h1 : filaDelIngreso (usd 50000) = (50000, 20, 39) := by decide
  have h2 : filaDelIngreso (usd 50000 + 1) = (55000, 30, 41) := by decide
  unfold participacionConTabla
  rw [h1, h2]
  simp only [usd]
  omega

/-- Con ese mismo descuento, y una categoría cinco de 5011 dólares, quien factura 100 000,01 dólares entregaría más de lo que facturó. Es la razón para
preferir el límite inferior (I-2539). -/
theorem con_categoria_cinco_supera_lo_facturado :
    100 * (usd 100000 + 1) < participacionConTabla (usd 482) (usd 5011) (usd 100000 + 1) := by decide

/-- Art. 304: se deposita "dentro de los diez primeros días del mes siguiente"; si no, se pagan intereses y "una multa equivalente al tres por
ciento (3%) por cada mes o fracción". Mes del ingreso y fecha del depósito. -/
def depositoATiempo (anio mes : Nat) (deposito : Fecha) : Bool :=
  let sig : Fecha := CodigoTributario.sumarMeses ⟨anio, mes, 10⟩ 1
  deposito.noDespues sig

example : depositoATiempo 2026 12 ⟨2027, 1, 10⟩ = true ∧ depositoATiempo 2026 12 ⟨2027, 1, 11⟩ = false := by decide

/-- La multa por mora, sin los intereses legales. Los meses completos y la fracción cuentan igual. -/
def multaPorDepositoTardio (monto mesesCompletos : Nat) (hayFraccion : Bool) : Nat :=
  porcentaje (3 * (mesesCompletos + if hayFraccion then 1 else 0)) monto

/-- Un día de retraso cuesta lo mismo que un mes. -/
theorem un_dia_como_un_mes (m : Nat) : multaPorDepositoTardio m 0 true = multaPorDepositoTardio m 1 false := rfl

/-- Art. 301: el notario deposita "lo que exceda del monto máximo que le sea permitido percibir", y "La falsedad en las declaraciones tributarias o el
ocultamiento en la inscripción o registro de bienes muebles o inmuebles, será motivo de destitución". -/
def notarioDestituible (falseaDeclaracionTributaria ocultaBienes : Bool) : Bool := falseaDeclaracionTributaria || ocultaBienes

/-- Art. 298: el ingreso es por "concurso público de oposición y méritos, sometido a impugnación y control social", y los concursos "no podrán
privilegiar la experiencia frente a la preparación académica y la evaluación de desempeño." Puntos que un concurso da a cada criterio. -/
def concursoNotarialEquilibrado (experiencia preparacionAcademica desempenio : Nat) : Bool :=
  decide (experiencia ≤ preparacionAcademica) && decide (experiencia ≤ desempenio)

example : concursoNotarialEquilibrado 30 30 40 = true ∧ concursoNotarialEquilibrado 50 25 25 = false := by decide

/-! ## Art. 306: personas adultas mayores -/

/-- Art. 306: están exentas "en los actos que contengan su única y exclusiva declaración de voluntad"; en los contratos bilaterales no pagan
su porcentaje, "pero les está prohibido asumir el pago del porcentaje que corresponda cubrir a los demás intervinientes." Lo que paga cada
parte de un acto, según su parte y su edad. -/
def pagoNotarial (parte : Nat) (adultaMayor : Bool) : Nat := if adultaMayor then 0 else parte

/-- Total que cobra el notario por un acto. -/
def cobroDelActo (partes : List (Nat × Bool)) : Nat := (partes.map fun p => pagoNotarial p.1 p.2).sum

/-- Un testamento de una persona adulta mayor no paga; una compraventa entre ella y otra persona paga solo la parte de la otra. -/
example : cobroDelActo [(100, true)] = 0 ∧ cobroDelActo [(60, true), (40, false)] = 40 := by decide

/-! ## Art. 307: los protocolos -/

/-- Art. 307: el notario conserva los protocolos "por cinco años" y luego los remite "a más tardar el último día hábil del mes de enero del año
que corresponda". Año en que toca remitir los de `anio`: el siguiente al quinto año completo (I-2534). -/
def anioDeRemision (anio : Nat) : Nat := anio + 5 + 1

/-- Art. 307: quien termina sus funciones los entrega "dentro de los treinta días siguientes a la terminación de las mismas". -/
def entregaAlCesarATiempo (cese entrega : Nat) : Bool := COGEP.enPlazo 30 cese entrega

/-- Art. 307: el índice del mes se envía "dentro de los quince primeros días de finalizado cada mes". -/
def indiceATiempo (anio mes : Nat) (envio : Fecha) : Bool :=
  envio.noDespues (CodigoTributario.sumarMeses ⟨anio, mes, 15⟩ 1)

example : indiceATiempo 2026 6 ⟨2026, 7, 15⟩ = true ∧ indiceATiempo 2026 6 ⟨2026, 7, 16⟩ = false := by decide

end LeyesEcuador.CodigoFuncionJudicial
