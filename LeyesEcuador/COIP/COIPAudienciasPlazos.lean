import LeyesEcuador.COIP.COIPCaucionProteccion
import LeyesEcuador.COGEP.Terminos

/-!
# Audiencias, excusas, plazos, notificación y sentencia (COIP, Arts. 563 a 637)

Autor: Daniel Sánchez

Los plazos para reducir a escrito la sentencia, reanudar una audiencia y notificar (Arts. 563, 568,
575, 612 y 621), las causas de excusa con grado o con tiempo (Art. 572), cómo se cuentan los días en
materia penal (Arts. 573 y 574), cuándo concluye la instrucción (Art. 599), el fin de la suspensión
condicional (Arts. 632 a 633.1) y la audiencia del procedimiento abreviado (Art. 637).
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 563, 568, 612 y 621: audiencias y sentencia escrita -/

/-- Art. 563, numeral 5: "Las sentencias se reducirán a escrito y se notificará dentro del plazo de
diez días."

Art. 621: "El tribunal ordenará se notifique con el contenido de la sentencia dentro del plazo de
diez días posteriores a la finalización de la audiencia". -/
def sentenciaNotificadaATiempo (diasDesdeLaAudiencia : Nat) : Bool :=
  decide (diasDesdeLaAudiencia ≤ 10)

/-- Art. 563, numeral 12: si la audiencia de juicio no se realiza por inasistencia de la persona
procesada o de sus defensores, "dicha inasistencia suspenderá de pleno derecho el decurso de los
plazos de la caducidad de la prisión preventiva hasta la fecha en que efectivamente se realice la
audiencia de juicio."

Es la demora del procesado del Art. 541, numeral 6. `fallida` y `realizada` son días de prisión. -/
def suspensionPorInasistencia (fallida realizada : Nat) : TiempoExcluido :=
  ⟨realizada - fallida, 0, 0⟩

/-- Un delito de hasta cinco años: la audiencia fracasa el día 170 porque el defensor no llega y se
realiza el día 200. Sin la suspensión la prisión habría caducado el día 181; con ella, no. -/
example : prisionCaducada (anios 5) 200 (suspensionPorInasistencia 170 200) false = false ∧
    prisionCaducada (anios 5) 200 ⟨0, 0, 0⟩ false = true := by decide

/-- Art. 568: la reanudación "deberá realizarse en un plazo no mayor a cinco días desde la fecha en
que se suspende la audiencia."

Art. 612: si falta un perito o un testigo relevante, la audiencia de juicio se reanuda "de manera
inmediata, en un plazo no mayor a diez días." -/
def diasParaReanudar (juicioPorTestigoAusente : Bool) : Nat :=
  if juicioPorTestigoAusente then 10 else 5

/-- Art. 568: la o el juzgador "podrá ordenar un receso de hasta dos horas, siempre que la audiencia
se reanude el mismo día." -/
def recesoValido (minutos : Nat) (reanudaElMismoDia : Bool) : Bool :=
  decide (minutos ≤ 120) && reanudaElMismoDia

/-- Art. 612: "En caso de no comparecer a la instalación de la audiencia, la acusación particular, se
entenderá abandonada." La comparecencia puede ser por procurador judicial.

El Art. 433, numeral 6, dice lo contrario para la audiencia de juicio: el acusador "deberá estar
presente, caso contrario se declarará abandonada la acusación particular". El modelo aplica el
Art. 612 (I-542). -/
def acusacionAbandonada (compareceElAcusador compareceElProcurador : Bool) : Bool :=
  !(compareceElAcusador || compareceElProcurador)

/-! ## Art. 572: excusa y recusación -/

/-- Art. 572, numeral 3: "Tener juicio con alguna de las partes o haberlo tenido dentro de los dos
años precedentes si el juicio es civil y cinco años si el juicio es penal."

`diasDesdeQueTermino` es `none` mientras el juicio sigue. La misma regla vale para el juicio con el
cónyuge o los parientes del juzgador. -/
def juicioPrevioImpide (penal : Bool) (diasDesdeQueTermino : Option Nat) : Bool :=
  match diasDesdeQueTermino with
  | none => true
  | some d => decide (d ≤ if penal then anios 5 else anios 2)

/-- Las causas de excusa que dependen de un grado, una fecha o un tiempo. -/
structure CausasDeExcusa where
  /-- Art. 572, numeral 1: "Ser cónyuge, pareja en unión de hecho o pariente dentro del cuarto grado
  de consanguinidad o segundo de afinidad de alguna de las partes". -/
  conyugeOPareja : Bool
  consanguinidad : Option Nat
  afinidad : Option Nat
  /-- Art. 572, numeral 2: hay causa por un crédito "solo cuando conste el crédito por documento
  público o por documento privado reconocido o inscrito, con fecha anterior al juicio." -/
  creditoDocumentadoAnterior : Bool
  creditoConEntidadExceptuada : Bool
  /-- Si el juicio con una parte es penal, y los días desde que terminó. -/
  juicioConParte : Option (Bool × Option Nat)
  plazoLegalDias : Nat
  diasSinSustanciar : Nat
  deriving Repr, DecidableEq

/-- Art. 572, numeral 12: "No sustanciar el proceso en el triple del tiempo señalado por la ley."

Las demás causas (interés, amistad íntima, haber opinado) son hechos que aprecia quien resuelve. -/
def debeExcusarse (c : CausasDeExcusa) : Bool :=
  c.conyugeOPareja || COGEP.parienteImpedido c.consanguinidad c.afinidad ||
    (c.creditoDocumentadoAnterior && !c.creditoConEntidadExceptuada) ||
    (match c.juicioConParte with
      | some (penal, d) => juicioPrevioImpide penal d
      | none => false) ||
    decide (3 * c.plazoLegalDias < c.diasSinSustanciar)

/-- Un juicio civil terminado hace tres años no obliga a excusarse; uno penal, sí. -/
example : debeExcusarse ⟨false, none, none, false, false, some (false, some (anios 3)), 10, 0⟩ =
      false ∧
    debeExcusarse ⟨false, none, none, false, false, some (true, some (anios 3)), 10, 0⟩ = true := by
  decide

/-- Los parientes por los que el juez se excusa (Art. 572) son los mismos que no pueden ser llamados
a declarar contra la persona procesada (Art. 502, numeral 4). -/
theorem mismo_parentesco_excusa_y_testimonio (cp : Bool) (c a : Option Nat) :
    debeExcusarse ⟨cp, c, a, false, false, none, 0, 0⟩ =
      !puedeSerLlamadoADeclarar cp c a false := by
  simp [debeExcusarse, puedeSerLlamadoADeclarar]

/-! ## Arts. 573 y 574: días y horas hábiles -/

/-- Art. 573: "Para el trámite de los procesos penales y la práctica de los actos procesales son
hábiles todos los días y horas, excepto en lo que se refiere a la interposición y fundamentación de
recursos."

Días que cuentan para un plazo entre el día `desde` y `n` días después: todos, salvo en los recursos,
donde solo cuentan los hábiles del calendario (I-531). -/
def diasDelPlazoPenal (cal : COGEP.Calendario) (esRecurso : Bool) (desde n : Nat) : Nat :=
  if esRecurso then COGEP.habilesTranscurridos cal desde n else n

def actoPenalATiempo (cal : COGEP.Calendario) (esRecurso : Bool) (desde n plazo : Nat) : Bool :=
  decide (diasDelPlazoPenal cal esRecurso desde n ≤ plazo)

/-- Quien recurre nunca tiene menos tiempo que quien cumple otro acto con el mismo número de días. -/
theorem recurso_no_acorta (cal : COGEP.Calendario) (desde n plazo : Nat)
    (h : actoPenalATiempo cal false desde n plazo = true) :
    actoPenalATiempo cal true desde n plazo = true := by
  have hle := COGEP.habiles_le cal desde n
  have h' : n ≤ plazo := by simpa [actoPenalATiempo, diasDelPlazoPenal] using h
  simpa [actoPenalATiempo, diasDelPlazoPenal] using Nat.le_trans hle h'

/-- Con una notificación en jueves (día 3), el plazo de tres días para apelar alcanza hasta el martes
siguiente (cinco días después); un plazo de tres días que no es de recurso vence el domingo. -/
example : actoPenalATiempo (COGEP.semanaHabil []) true 3 5 3 = true ∧
    actoPenalATiempo (COGEP.semanaHabil []) true 3 6 3 = false ∧
    actoPenalATiempo (COGEP.semanaHabil []) false 3 4 3 = false := by decide

/-- Art. 574, numeral 2: "Las audiencias se llevarán a cabo dentro del horario judicial establecido
por el Consejo de la Judicatura." La o el juzgador puede autorizar otra hora "mediante resolución
debidamente motivada".

Art. 574, numeral 3: las audiencias de formulación de cargos en infracción flagrante "Podrán
realizarse fuera del horario judicial." -/
def horaDeAudienciaValida (dentroDelHorario autorizadaConMotivacion cargosEnFlagrancia : Bool) :
    Bool :=
  dentroDelHorario || autorizadaConMotivacion || cargosEnFlagrancia

/-! ## Art. 575: anticipación de la notificación -/

/-- Lo que se notifica, según la anticipación que pide el Art. 575. -/
inductive ConvocatoriaPenal where
  | audiencia
  | cargosTrasDetencionInvestigativa
  | delitoFlagrante
  deriving Repr, DecidableEq

/-- Art. 575, numeral 1: la convocatoria a una audiencia "deberá notificarse al menos con setenta y
dos horas de anticipación a las partes, testigos, peritos y demás personas que intervendrán en la
actuación, salvo en los casos de delitos flagrantes."

Art. 575, numeral 2: tras la detención con fines investigativos, la audiencia de formulación de
cargos "deberá notificarse directamente a la persona con al menos veinticuatro horas de
anticipación." -/
def horasDeAnticipacion : ConvocatoriaPenal → Nat
  | .audiencia => 72
  | .cargosTrasDetencionInvestigativa => 24
  | .delitoFlagrante => 0

/-- La detención investigativa dura como máximo veinticuatro horas (Art. 532): para cumplir la
anticipación dentro de ella, la notificación tiene que hacerse al momento de la detención. -/
theorem notificacion_agota_la_detencion (horaNotificacion horaAudiencia : Nat)
    (hd : detencionValida horaAudiencia = true)
    (hn : horaNotificacion + horasDeAnticipacion .cargosTrasDetencionInvestigativa ≤
      horaAudiencia) : horaNotificacion = 0 := by
  simp only [detencionValida, decide_eq_true_eq] at hd
  simp only [horasDeAnticipacion] at hn
  omega

/-! ## Art. 599: conclusión de la instrucción -/

/-- Art. 599, numeral 1: la instrucción concluye por "Cumplimiento del plazo determinado en este
Código."

Art. 599, numeral 2: por decisión fiscal, "aun antes del cumplimiento del plazo, siempre y cuando no
existan petitorios pendientes de la parte procesada."

Art. 599, numeral 3: por decisión judicial, "cuando transcurrido el plazo, la o el fiscal no ha
concluido la instrucción." -/
def instruccionConcluida (dia plazo : Nat) (decisionFiscal petitoriosPendientes : Bool) : Bool :=
  decide (plazo < dia) || (decisionFiscal && !petitoriosPendientes)

/-- Si el fiscal no la cierra antes, la instrucción está abierta exactamente los días en que las
diligencias valen (Art. 592). -/
theorem abierta_mientras_valen_diligencias (dia plazo : Nat) (p : Bool) :
    instruccionConcluida dia plazo false p = !diligenciaValida dia plazo := by
  by_cases h : plazo < dia
  · have h' : ¬dia ≤ plazo := by omega
    simp [instruccionConcluida, diligenciaValida, h, h']
  · have h' : dia ≤ plazo := by omega
    simp [instruccionConcluida, diligenciaValida, h, h']

/-- Con pedidos de la defensa pendientes, el fiscal no puede cerrar la instrucción antes. -/
example : instruccionConcluida 40 90 true true = false ∧ instruccionConcluida 40 90 true false = true :=
  by decide

/-! ## Arts. 632 a 633.1: fin de la suspensión condicional -/

inductive EstadoDeLaCondena where
  | suspendida
  | seEjecuta
  | extinguida
  deriving Repr, DecidableEq

/-- Art. 632: "Cuando la persona sentenciada incumpla cualquiera de las condiciones impuestas o
transgreda el plazo pactado, la o el juzgador de garantías penitenciarias ordenará inmediatamente la
ejecución de la pena privativa de libertad."

Art. 633: "Una vez que la persona sentenciada haya cumplido con las condiciones y plazos establecidos
en la suspensión condicional de la pena, la condena quedará extinguida, previa resolución de la o el
juzgador de Garantías Penitenciarias." -/
def estadoTrasSuspension (condicionesCumplidas : List Bool) (transgredePlazo periodoTerminado : Bool) :
    EstadoDeLaCondena :=
  if !condicionesCumplidas.all id || transgredePlazo then .seEjecuta
  else if periodoTerminado then .extinguida else .suspendida

/-- Basta incumplir una condición para que la pena se ejecute, aunque el período ya termine. -/
theorem una_condicion_incumplida (l : List Bool) (t p : Bool) (h : false ∈ l) :
    estadoTrasSuspension l t p = .seEjecuta := by
  have : l.all id = false := by
    rw [List.all_eq_false]; exact ⟨false, h, by simp⟩
  simp [estadoTrasSuspension, this]

/-- Art. 633.1: con la deportación por grave conmoción interna, las penas "quedarán suspendidas ipso
iure bajo la única condición de que la persona extranjera no retorne al país en el plazo previsto en
el citado articulo."

El plazo es el de la Ley Orgánica de Movilidad Humana y se recibe como dato. -/
def estadoTrasDeportacion (retornoAntesDelPlazo plazoTerminado : Bool) : EstadoDeLaCondena :=
  estadoTrasSuspension [!retornoAntesDelPlazo] false plazoTerminado

example : estadoTrasDeportacion false true = .extinguida ∧
    estadoTrasDeportacion true false = .seEjecuta := by decide

/-! ## Art. 637: audiencia del abreviado -/

/-- Art. 637: recibida la solicitud, la o el juzgador convoca "dentro de las veinticuatro horas
siguientes, a audiencia oral y pública en la que se definirá si se acepta o rechaza el procedimiento
abreviado."

Art. 637: si la solicitud se presenta en la audiencia de flagrancia, de formulación de cargos o
preparatoria de juicio, "se podrá adoptar el procedimiento abreviado en la misma audiencia, sin que
para tal propósito se realice una nueva." -/
def horasConvocatoriaAbreviado (pedidoEnAudiencia : Bool) : Nat := if pedidoEnAudiencia then 0 else 24

end LeyesEcuador.COIP
