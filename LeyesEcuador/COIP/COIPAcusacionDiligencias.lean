import LeyesEcuador.COIP.COIPAgravantesOportunidad

/-!
# Acusación particular, atribuciones de la fiscalía y diligencias (COIP, Arts. 433 a 466)

Autor: Daniel Sánchez

Los plazos y reglas con cifra de la acusación particular (Arts. 433 a 438), de las atribuciones de
la o el fiscal (Art. 444) y de las diligencias de investigación (Arts. 460 a 466).
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 433 a 438: acusación particular -/

/-- Art. 433, numeral 3: si la acusación está incompleta, el juzgador "dispondrá que el acusador la
complete, en el plazo de tres días. Si el acusador particular no la completa se entenderá como no
propuesta." -/
def plazoCompletarAcusacion : Nat := 3

/-- La acusación incompleta sigue viva si se completa dentro de los tres días. -/
def acusacionPropuesta (completa : Bool) (diaEnQueSeCompleta : Option Nat) : Bool :=
  completa ||
    match diaEnQueSeCompleta with
    | some d => decide (d ≤ plazoCompletarAcusacion)
    | none => false

example : acusacionPropuesta false (some 3) = true ∧ acusacionPropuesta false (some 4) = false ∧
    acusacionPropuesta false none = false := by decide

/-- Art. 435: si el acusado no está presente, "se le citará mediante tres boletas entregadas en su
residencia o domicilio, en tres días distintos. Pero si señala domicilio judicial, la citación se la
realizará mediante una sola boleta dejada en dicho domicilio o dirección electrónica." -/
def boletasCitacion (presente domicilioJudicial : Bool) : Nat :=
  if presente then 1 else if domicilioJudicial then 1 else 3

/-- Art. 436: con dos o más acusadores, el juzgador ordenará "que nombren un procurador común dentro
de las cuarenta y ocho horas posteriores a la presentación de la acusación y si no lo hacen, lo
designará de oficio."

Art. 436: "Esta regla no se aplicará si son varios los directamente afectados por el cometimiento del
delito." -/
def horasProcuradorComun : Nat := 48

def requiereProcuradorComun (acusadores : Nat) (variosAfectados : Bool) : Bool :=
  decide (2 ≤ acusadores) && !variosAfectados

/-- Art. 437: "El desistimiento solo cabe si la o el acusado consiente expresamente en ello dentro del
proceso."

Art. 437: "No podrán desistir los padres que actúan en representación de las o de los hijos menores de
dieciocho años, las o los tutores o curadores, ni las o los representantes de las instituciones del
sector público." -/
def desistimientoProcede (consienteAcusado actuaComoRepresentante : Bool) : Bool :=
  consienteAcusado && !actuaComoRepresentante

/-- Art. 438: "La víctima podrá renunciar al derecho de proponer acusación particular."

Art. 438: "No se admitirá renuncia en los casos de delitos contra la integridad sexual y reproductiva
o de violencia contra la mujer o miembros del núcleo familiar." Los representantes tampoco pueden
renunciar, como en el Art. 437. -/
def renunciaProcede (actuaComoRepresentante delitoSexualOViolenciaIntrafamiliar : Bool) : Bool :=
  !actuaComoRepresentante && !delitoSexualOViolenciaIntrafamiliar

/-- Quien no puede renunciar a acusar tampoco puede desistir de la acusación. -/
theorem representante_ni_renuncia_ni_desiste (c d : Bool) :
    renunciaProcede true d = false ∧ desistimientoProcede c true = false := by
  cases c <;> cases d <;> decide

/-! ## Art. 444: atribuciones de la o el fiscal -/

/-- Art. 444, numeral 8: el fiscal puede "Impedir, por un tiempo no mayor de doce horas, que las
personas cuya información sea necesaria o sospechosos, se ausenten del lugar". -/
def horasRetencionEnLugar : Nat := 12

/-- Art. 444, numeral 15: el fiscal "podrá disponer la clausura de la escena del hecho hasta por
treinta días, pudiendo ser prorrogado por treinta días más. En el caso de vehículos una vez cumplido
el tiempo máximo de sesenta días deberá ser dispuesto su destino final." -/
def clausuraEscena (prorroga : Bool) : Nat := if prorroga then 30 + 30 else 30

/-- El tiempo máximo de los vehículos es la clausura con su prórroga. -/
theorem sesenta_dias_con_prorroga : clausuraEscena true = 60 := rfl

/-- Art. 444, numeral 16: "El fiscal dispondrá en el tiempo máximo de tres meses el destino final de
los indicios, artefactos, vehículos u otros objetos que sean ingresados en los centros de acopio o
almacenamiento temporal, que no sean de interés pericial."

Art. 444, numeral 16: para los de interés pericial, "el fiscal deberá pronunciarse en cuanto a su
disposición final en un término no mayor a un año."

Art. 444, numeral 16: para las muestras biológicas, "el fiscal dispondrá en el plazo máximo de un año
el destino final de estas muestras". -/
def plazoDestinoFinal (interesPericial : Bool) : Nat := if interesPericial then anios 1 else meses 3

/-- Art. 444, numeral 18: la inspección de una carga perecible inmovilizada "se practicará dentro del plazo
máximo de tres días contado desde la fecha en la que se ejecute la inmovilización."

Art. 444, numeral 18: "Vencido el plazo, la inmovilización solo podrá mantenerse mediante decisión
judicial motivada, a solicitud de la o el fiscal". -/
def puedeSeguirInmovilizada (diasInmovilizada : Nat) (decisionJudicial : Bool) : Bool :=
  decide (diasInmovilizada ≤ 3) || decisionJudicial

/-! ## Arts. 460 a 466: diligencias -/

/-- Art. 460, numeral 1: se puede impedir que alguien entre o salga del lugar "por un máximo de ocho
horas, hasta que se practiquen las actuaciones de investigación necesarias."

Art. 460, numeral 4: los partes y documentos se remiten al fiscal "en el plazo de veinticuatro
horas."

Art. 460, numeral 7: el reconocimiento pericial de los vehículos "será practicada dentro del plazo de
setenta y dos horas, contadas desde que la o el fiscal recibe el parte policial correspondiente." -/
def horasCierreLugar : Nat := 8

def horasRemisionPartes : Nat := 24

def horasPeritajeVehiculo : Nat := 72

/-- El cierre del lugar de los hechos que puede ordenar el personal de investigación (Art. 460) dura
menos que la retención que puede disponer el fiscal (Art. 444, numeral 8). -/
theorem cierre_menor_que_retencion : horasCierreLugar < horasRetencionEnLugar := by decide

/-- Art. 464, numeral 2: el agente realizará la prueba o llevará al conductor a una institución
acreditada "dentro de las veinticuatro horas subsiguientes."

Art. 464, numeral 5: "En caso de que la o el conductor se niegue a que se le practiquen los exámenes
de comprobación, se presumirá que se encuentra en el máximo grado de embriaguez o de intoxicación
por efecto de alcohol o de sustancias catalogadas sujetas a fiscalización." -/
def horasExamenAlcohol : Nat := 24

/-- Nivel de alcohol, en centésimas de gramo por litro, que se toma para la sanción: el medido o,
si el conductor se niega, uno que cae en el grado máximo del Art. 385. -/
def nivelParaSancion (medido : Option Nat) : Nat :=
  match medido with
  | some n => n
  | none => 121

/-- Quien se niega al examen recibe la sanción del numeral 3 del Art. 385: tres salarios básicos y
treinta días. -/
theorem negativa_grado_maximo :
    embriaguez (nivelParaSancion none) false = some ⟨⟨30, 30⟩, 300, 0⟩ := by decide

/-- Negarse nunca da una sanción menor que la de cualquier medición real. -/
theorem negarse_no_conviene (n : Nat) (s t : SancionTransito)
    (hs : embriaguez n false = some s) (ht : embriaguez (nivelParaSancion none) false = some t) :
    s.multa ≤ t.multa ∧ s.prision.max ≤ t.prision.max := by
  simp only [nivelParaSancion] at ht
  have : t = ⟨⟨30, 30⟩, 300, 0⟩ := by
    have h := negativa_grado_maximo
    simp only [nivelParaSancion] at h
    rw [h] at ht; exact (Option.some.inj ht).symm
  subst this
  unfold embriaguez at hs
  by_cases h1 : n < 30 <;> by_cases h2 : n ≤ 80 <;> by_cases h3 : n ≤ 120 <;>
    simp [h1, h2, h3] at hs <;> subst hs <;> decide

/-- Art. 465, numeral 3: la copia del acta, las muestras y los resultados "serán remitidos dentro de
las siguientes veinticuatro horas al personal del Sistema especializado integral de investigación".
-/
def horasRemisionExamenes : Nat := 24

/-- Art. 466, numeral 3: "La persona por identificar será puesta entre un mínimo de diez personas de
similares características." -/
def minimoFilaReconocimiento : Nat := 10

def filaValida (personasEnFila : Nat) : Bool := decide (minimoFilaReconocimiento ≤ personasEnFila)

example : filaValida 10 = true ∧ filaValida 9 = false := by decide

end LeyesEcuador.COIP
