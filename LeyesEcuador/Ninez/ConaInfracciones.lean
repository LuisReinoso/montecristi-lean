import LeyesEcuador.Ninez.ConaCapacidadEImagen
import LeyesEcuador.Ninez.ConaMedidasProteccion

/-!
# Infracciones y multas (Código de la Niñez y Adolescencia, Arts. 245 a 254)

Autor: Daniel Sánchez

La multa general de 100 a 500 dólares (Arts. 248 a 253), quién juzga (Art. 245), las sanciones por
demorar una adopción (Art. 252) y los tres dólares por día de retardo de los jueces (Art. 254).

Lean muestra dos descuadres del propio Código: el proselitismo está prohibido con toda persona menor
de dieciocho años (Art. 52), pero la multa llega hasta los dieciséis (Art. 253); y el Art. 251
remite al Art. 53 para una regla que hoy está en el Art. 54.
-/

namespace LeyesEcuador.Ninez

/-! ## Arts. 245 y 248 -/

/-- Art. 248: quien viole un derecho sin sanción especial paga "una multa de 100 a 500 dólares, por
cada amenaza o violación de éstos." Rango total por `n` amenazas o violaciones. -/
def rangoDeMultaGeneral (n : Nat) : Centavos × Centavos := (n * usd 100, n * usd 500)

def multaGeneralValida (n : Nat) (monto : Centavos) : Bool :=
  decide ((rangoDeMultaGeneral n).1 ≤ monto) && decide (monto ≤ (rangoDeMultaGeneral n).2)

example : multaGeneralValida 1 (usd 500) = true ∧ multaGeneralValida 1 (usd 501) = false ∧
    multaGeneralValida 3 (usd 1500) = true ∧ multaGeneralValida 3 (usd 299) = false := by decide

/-- La multa del Art. 249 es la misma, y los Arts. 250 a 253 remiten a ella. Coincide con la que
paga la junta por retardo (Art. 244). -/
theorem multa_por_retardo_es_la_general (m : Centavos) :
    multaALaJunta false m = multaGeneralValida 1 m := by
  simp [multaALaJunta, multaGeneralValida, rangoDeMultaGeneral]

inductive JuzgaLaInfraccion where
  | juntaDeProteccion
  | juezDeLaNinez
  deriving Repr, DecidableEq

/-- Art. 245: las infracciones con multa "serán juzgadas y sancionadas por la Junta de Protección de
Derechos del cantón en el que se cometió la infracción." Los miembros de los consejos y de las
juntas "serán juzgados y sancionados por los Jueces de la Niñez y Adolescencia de la respectiva
jurisdicción." -/
def quienJuzgaLaInfraccion (esMiembroDeConsejoOJunta : Bool) : JuzgaLaInfraccion :=
  if esMiembroDeConsejoOJunta then .juezDeLaNinez else .juntaDeProteccion

/-! ## Arts. 249 a 253: algunas conductas -/

/-- Art. 249: "Serán sancionados con multa de 100 a 500 dólares" los establecimientos que nieguen la
matrícula, el ingreso, la defensa o la participación, y "El pago de la multa no exime a los
establecimientos educativos de restituir el derecho violado." Lo que debe el establecimiento: si la
multa está dentro del rango y si además restituye. -/
def establecimientoCumple (multaPagada : Centavos) (restituyoElDerecho : Bool) : Bool :=
  multaGeneralValida 1 multaPagada && restituyoElDerecho

/-- Pagar no basta. -/
theorem pagar_no_basta (m : Centavos) : establecimientoCumple m false = false := by
  simp [establecimientoCumple]

/-- Art. 250, numeral 3: tienen multa los responsables "que admitan niños, niñas y adolescentes a
programas y espectáculos no calificados como adecuados para su edad". `edadMinima` es la de la
calificación del espectáculo. -/
def multaPorAdmitir (edad edadMinima : Nat) : Bool := decide (edad < 18) && decide (edad < edadMinima)

/-- Art. 251, numeral 4: tienen multa "Los que utilicen la imagen de un niño, niña o adolescente en
cualquier medio de comunicación o recurso publicitario sin la autorización expresa de este último o
de su representante legal". Aquí basta cualquiera de las dos, como dice este numeral; el Art. 52
pide una u otra según la edad. -/
def multaPorUsarLaImagen (edad : Nat) (autorizaAdolescente autorizaRepresentante : Bool) : Bool :=
  decide (edad < 18) && !(autorizaAdolescente || autorizaRepresentante)

/-- Art. 253, numeral 8: tienen multa "Los que utilicen o permitan que se utilice a niños, niñas o
adolescentes que no hayan cumplido dieciséis años, en programas o espectáculos de proselitismo
político o religioso". -/
def multaPorProselitismo (edad : Nat) (utilizadoEnProselitismo : Bool) : Bool :=
  utilizadoEnProselitismo && decide (edad < 16)

/-- Art. 52, numeral 2: se prohíbe "La utilización de niños y niñas o adolescentes en programas o
espectáculos de proselitismo político o religioso". -/
def proselitismoProhibido (edad : Nat) (utilizadoEnProselitismo : Bool) : Bool :=
  utilizadoEnProselitismo && decide (edad < 18)

/-- Quien tiene dieciséis o diecisiete años queda en el medio: el uso está prohibido y no tiene esta
multa especial. El Art. 248 cubre ese caso con la multa general, porque la conducta viola un derecho
y no tiene sanción propia. -/
theorem hueco_del_proselitismo (e : Nat) :
    (proselitismoProhibido e true = true ∧ multaPorProselitismo e true = false) ↔ e = 16 ∨ e = 17 := by
  simp only [proselitismoProhibido, multaPorProselitismo, Bool.true_and, decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

/-- Art. 253, numeral 9: tienen multa "Los establecimientos comerciales y personas que vendan
bebidas alcohólicas y cigarrillos a menores de dieciocho años". -/
def multaPorVentaDeAlcoholOTabaco (p : Producto) (edadDelComprador : Nat) : Bool :=
  (p == .bebidasAlcoholicas || p == .tabaco) && decide (edadDelComprador < 18)

/-- Toda venta con esta multa está prohibida por el Art. 27; al revés no, porque los demás productos
del Art. 27 no están en el numeral 9. -/
theorem venta_multada_esta_prohibida (p : Producto) (e : Nat)
    (h : multaPorVentaDeAlcoholOTabaco p e = true) : ventaProhibida p e = true := by
  cases p <;> simp_all [multaPorVentaDeAlcoholOTabaco, ventaProhibida]

/-- Art. 253, numeral 1: el director de un establecimiento de salud paga la multa por negar la
emergencia, "si de ello no resultare la muerte o perjuicio grave y permanente para la salud el niño,
niña, adolescente o madre". Con ese resultado la conducta sale de esta multa. -/
def multaPorNegarEmergencia (nego resultoMuerteOPerjuicioGrave : Bool) : Bool :=
  nego && !resultoMuerteOPerjuicioGrave

/-! ## Art. 252: demoras en la adopción -/

inductive Servidor where
  | funcionarioPublico
  | deLaFuncionJudicial
  deriving Repr, DecidableEq

inductive SancionPorDemora where
  | ninguna
  /-- Multa de 100 a 500 dólares del Art. 248. -/
  | multaDelArt248
  /-- La del Art. 105.2 del Código Orgánico de la Función Judicial. -/
  | laDelCodigoDeLaFuncionJudicial
  | destitucion
  deriving Repr, DecidableEq

/-- Art. 252, numeral 3: se sanciona a quienes "incumplan injustificadamente los plazos o términos
establecidos para la tramitación de los procesos de medidas de protección, privación de la patria
potestad, declaratoria de adoptabilidad, fase administrativa y juicio de adopción". Para servidores
públicos rige el Art. 248; para los judiciales, "la establecida en el artículo 105.2 del Código
Orgánico de la Función Judicial." "En caso de reincidencia en el incumplimiento injustificado de los
plazos o términos, se impondrá la sanción de destitución", después del debido proceso. -/
def sancionPorDemorarLaAdopcion (s : Servidor) (injustificado reincide huboDebidoProceso : Bool) :
    SancionPorDemora :=
  if !injustificado || !huboDebidoProceso then .ninguna
  else if reincide then .destitucion
  else match s with
    | .funcionarioPublico => .multaDelArt248
    | .deLaFuncionJudicial => .laDelCodigoDeLaFuncionJudicial

/-- Una demora justificada no se sanciona, ni en la reincidencia. -/
theorem demora_justificada_sin_sancion (s : Servidor) (r p : Bool) :
    sancionPorDemorarLaAdopcion s false r p = .ninguna := rfl

/-! ## Art. 254: retardo de los jueces -/

/-- Art. 254: "multa equivalente a tres dólares por cada día hábil o fracción de día que excedan del
tiempo máximo de sustanciación de los juicios y procedimientos administrativos que conozcan". Días
hábiles de exceso, contando la fracción como un día. -/
def multaPorRetardo (diasHabilesDeExceso : Nat) : Centavos := diasHabilesDeExceso * usd 3

/-- Un juez que demora más paga más. -/
theorem multa_por_retardo_crece {a b : Nat} (h : a ≤ b) : multaPorRetardo a ≤ multaPorRetardo b :=
  Nat.mul_le_mul_right _ h

/-- Un mes de retardo, unos veintidós días hábiles, cuesta US$ 66. -/
example : multaPorRetardo 22 = usd 66 := by decide

/-- Hacen falta treinta y cuatro días hábiles de retardo para pasar de la multa mínima del Art. 248.
-/
theorem retardo_barato : multaPorRetardo 33 < usd 100 ∧ usd 100 < multaPorRetardo 34 := by decide

end LeyesEcuador.Ninez
