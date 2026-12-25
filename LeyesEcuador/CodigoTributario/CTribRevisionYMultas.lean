import LeyesEcuador.CodigoTributario.Reclamos
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Pago en exceso, recurso de revisión y multas en remuneraciones básicas (Código Tributario, Arts. 123, 145, 147 y 349, y los innumerados tras los Arts. 143, 147, 305 y 351)

Autor: Daniel Sánchez

Artículos que cambió o agregó la Ley Orgánica Reformatoria al Código Tributario
(R.O.-9S. 392, 19-X-2026). El consolidado de Lexis es anterior: las citas de lo
reformado se comparan con la transcripción de esa edición
(`data/reformas/codigo-tributario.txt`).

Los días son hábiles (Art. 12, numeral 2), también cuando el artículo dice solo
"días" (I-422).
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Art. 123: pago en exceso -/

/-- Art. 123: "Si el contribuyente no recibe la devolución dentro del plazo
máximo de ciento veinte (120) días de presentada la solicitud, o si considera
que lo recibido no es la cantidad correcta, tendrá derecho a presentar un
reclamo dentro de los veinte (20) días hábiles a partir del día siguiente al de
la notificación del acto que niega en todo o en parte la devolución". -/
def diasParaDevolverElExceso : Nat := 120

/-- La administración ya está en mora de devolver el día `hoy` (I-422). -/
def devolucionVencida (feriados : List Fecha) (solicitud hoy : Fecha) : Bool :=
  !(hoy.noDespues (vencimientoEnDias feriados solicitud diasParaDevolverElExceso))

/-- El reclamo contra la negativa se presenta en veinte días hábiles: es el plazo
general del Art. 115. -/
def reclamoPorExcesoOportuno (feriados : List Fecha) (negativa reclamo : Fecha) : Bool :=
  reclamoOportuno feriados negativa reclamo

/-- La administración tiene para devolver el mismo tiempo que para resolver un
reclamo (Art. 132), y seis veces el que tiene el contribuyente para reclamar. -/
theorem devolver_toma_seis_veces_reclamar :
    diasParaDevolverElExceso = 6 * diasParaReclamar := rfl

/-! ## Innumerado tras el Art. 143: admisión del recurso de revisión -/

/-- Innumerado tras el Art. 143 (`innumerado-tras-143-1`): "Si el escrito fuere
oscuro o no reuniere los requisitos establecidos en el presente artículo, la
autoridad administrativa competente dispondrá que se lo aclare o complete en el
plazo de diez (10) días; y de no hacerlo se tendrá por no presentado y se
ordenará su archivo." Es la regla del reclamo incompleto. -/
def revisionSubsiste (feriados : List Fecha) (orden : Fecha) (completado : Option Fecha) : Bool :=
  reclamoSubsiste feriados orden completado

/-- Sin completar el escrito, la revisión se archiva. -/
theorem revision_sin_completar_se_archiva (fs : List Fecha) (o : Fecha) :
    revisionSubsiste fs o none = false := rfl

/-! ## Art. 145: cuándo no procede la revisión -/

/-- Causal del Art. 143 que se invoca, agrupada como en el Art. 145. -/
inductive CausalDeRevision where
  /-- Numerales 1 a 4: error evidente y documentos nuevos, nulos o falsos. -/
  | errorODocumentos
  /-- Numerales 5 y 6: falso testimonio o delito de funcionarios, declarados en
  la sentencia que se ejecutorió el día dado. -/
  | delitoDeclarado (ejecutoria : Fecha)
  /-- Ninguna de las causales. -/
  | ninguna
  deriving DecidableEq, Repr

/-- Art. 145: no procede la revisión "Cuando desde la fecha en que se notificó el
acto o resolución hubiere transcurrido más de un (1) año en los casos de los
numerales 1, 2, 3 y 4 del artículo 143"; "Cuando en los casos de los numerales 5
y 6 del mismo artículo hubieren transcurrido treinta (30) días desde que se
ejecutorió la respectiva sentencia y siempre que hasta entonces no hubieren
transcurrido cinco (5) años desde la notificación de la resolución o del acto de
que se trate"; "Cuando no se configure ninguna de las causales previstas en el
artículo 143 de este Código."

Si la revisión pedida el día `pedido` está a tiempo. Los cinco años son un tope
para pedirla, no una excepción que la reabra (I-423). Art. 12: los plazos que
vencen en día inhábil "se entenderán prorrogados hasta el primer día hábil
siguiente." -/
def revisionATiempo (feriados : List Fecha) (notificacion pedido : Fecha) :
    CausalDeRevision → Bool
  | .errorODocumentos => pedido.noDespues (vencimientoEnAnios feriados notificacion 1)
  | .delitoDeclarado ejecutoria =>
    pedido.noDespues (vencimientoEnDias feriados ejecutoria 30) &&
      pedido.noDespues (vencimientoEnAnios feriados notificacion 5)
  | .ninguna => false

/-- Art. 145: tampoco procede "Cuando el fondo del asunto controvertido hubiere
sido resuelto en sede judicial"; ni "Cuando el asunto controvertido hubiere sido
resuelto mediante resolución expedida por la máxima autoridad de la
Administración Tributaria respectiva". -/
def procedeLaRevision (feriados : List Fecha) (notificacion pedido : Fecha)
    (causal : CausalDeRevision) (resueltoPorJuez resueltoPorMaximaAutoridad : Bool) : Bool :=
  revisionATiempo feriados notificacion pedido causal && !resueltoPorJuez
    && !resueltoPorMaximaAutoridad

/-- El Art. 145, numeral 3, leído al pie de la letra: la revisión se cierra si
pasaron los treinta días y, a la vez, no habían pasado los cinco años. -/
def revisionATiempoLiteral (pasaronTreintaDias pasaronCincoAnios : Bool) : Bool :=
  !(pasaronTreintaDias && !pasaronCincoAnios)

/-- Con la lectura literal, a quien se le venció el plazo de treinta días le
convendría que hubieran pasado cinco años: la revisión cerrada se reabre. Por eso
el modelo no la usa (I-423). -/
theorem lectura_literal_reabre_a_los_cinco_anios :
    revisionATiempoLiteral true false = false ∧ revisionATiempoLiteral true true = true := by
  decide

/-- Un asunto que ya decidió un juez no se revisa, sea cual sea la causal. -/
theorem lo_juzgado_no_se_revisa (fs : List Fecha) (n p : Fecha) (c : CausalDeRevision)
    (m : Bool) : procedeLaRevision fs n p c true m = false := by
  simp [procedeLaRevision]

set_option maxRecDepth 4000 in
/-- Acto notificado el 10 de noviembre de 2026: por error evidente se puede pedir
la revisión hasta el 10 de noviembre de 2027. -/
example : procedeLaRevision [] ⟨2026, 11, 10⟩ ⟨2027, 11, 10⟩ .errorODocumentos false false = true ∧
    procedeLaRevision [] ⟨2026, 11, 10⟩ ⟨2027, 11, 11⟩ .errorODocumentos false false = false := by
  decide

set_option maxRecDepth 4000 in
/-- La sentencia quedó firme dentro de los cinco años, pero la revisión se pidió
después: llega tarde. -/
example : revisionATiempo [] ⟨2021, 11, 10⟩ ⟨2026, 12, 1⟩ (.delitoDeclarado ⟨2026, 11, 5⟩) = false := by
  decide

set_option maxRecDepth 4000 in
/-- El año vence un sábado: se puede pedir hasta el lunes (Art. 12). -/
example : revisionATiempo [] ⟨2026, 11, 13⟩ ⟨2027, 11, 15⟩ .errorODocumentos = true := by decide

/-! ## Art. 147 y su innumerado: plazo y silencio -/

/-- Art. 147: "La autoridad administrativa correspondiente deberá emitir
resolución motivada dentro del plazo de ciento ochenta (180) días, contados desde
la presentación del recurso de revisión." -/
def diasParaResolverRevision : Nat := 180

/-- Innumerado tras el Art. 147 (`innumerado-tras-147-1`): "Si en el plazo
previsto en el artículo anterior la autoridad tributaria correspondiente no
emitiere y notificare la respectiva resolución motivada, se entenderá ratificado
el acto administrativo objeto del recurso de revisión." `notificada` es el día en
que se notificó la resolución, si la hubo. -/
def actoRatificadoPorSilencio (feriados : List Fecha) (presentacion hoy : Fecha)
    (notificada : Option Fecha) : Bool :=
  let limite := vencimientoEnDias feriados presentacion diasParaResolverRevision
  !(hoy.noDespues limite) &&
    match notificada with
    | none => true
    | some f => !(f.noDespues limite)

/-- El silencio vale lo contrario en el reclamo y en la revisión. Vencido el
plazo sin resolución, el reclamo se entiende aceptado (Art. 104) y el acto que se
pidió revisar, ratificado. -/
theorem silencio_opuesto_en_reclamo_y_revision (fs : List Fecha) (p hoy : Fecha)
    (h1 : hoy.noDespues (vencimientoEnDias fs p 120) = false)
    (h : hoy.noDespues (vencimientoEnDias fs p diasParaResolverRevision) = false) :
    aceptacionTacita fs p 120 none hoy = true ∧
      actoRatificadoPorSilencio fs p hoy none = true := by
  simp [aceptacionTacita, actoRatificadoPorSilencio, h, h1]

/-- Una resolución notificada dentro del plazo impide la ratificación. -/
theorem resolucion_a_tiempo_impide_ratificar (fs : List Fecha) (p hoy f : Fecha)
    (h : f.noDespues (vencimientoEnDias fs p diasParaResolverRevision) = true) :
    actoRatificadoPorSilencio fs p hoy (some f) = false := by
  simp [actoRatificadoPorSilencio, h]

/-! ## Innumerado tras el Art. 305: devolución en el mismo acto -/

/-- Innumerado tras el Art. 305 (`innumerado-tras-305-1`): si al resolver un
reclamo o recurso hay valores a favor del contribuyente, "deberá ordenarse la
devolución en el mismo acto que atiende el reclamo o recurso, siempre que entre
la fecha del pago y la de la presentación de la acción o recurso no hubiesen
transcurrido más de tres (3) años." Si los tres años vencen en día inhábil se
prorrogan (Art. 12), igual que en `pagoIndebidoPrescrito`. -/
def devolucionEnElMismoActo (feriados : List Fecha) (valoresAFavor : Nat) (pago presentacion : Fecha) : Bool :=
  decide (0 < valoresAFavor) && presentacion.noDespues (vencimientoEnAnios feriados pago 3)

example : devolucionEnElMismoActo [] 50000 ⟨2024, 3, 15⟩ ⟨2027, 3, 15⟩ = true ∧
    devolucionEnElMismoActo [] 50000 ⟨2024, 3, 15⟩ ⟨2027, 3, 16⟩ = false := by decide

/-- Los tres años vencen el sábado 15 de mayo de 2027: vale presentar el lunes 17. -/
example : devolucionEnElMismoActo [] 50000 ⟨2024, 5, 15⟩ ⟨2027, 5, 17⟩ = true := by decide

/-! ## Art. 349 e innumerado tras el Art. 351: multas -/

/-- Si una multa está entre el 6 % de una remuneración básica unificada y el
número de remuneraciones que se da como máximo. Se compara sin redondear. -/
def multaEnRango (maximoDeRemuneraciones : Nat) (sbu multa : Nat) : Bool :=
  decide (6 * sbu ≤ 100 * multa) && decide (multa ≤ maximoDeRemuneraciones * sbu)

/-- Art. 349: "una multa que no sea inferior al seis por ciento (6%) de una
remuneración básica unificada del trabajador en general ni exceda de tres
remuneraciones básicas unificadas del trabajador en general". Contravenciones. -/
def multaPorContravencionValida (sbu multa : Nat) : Bool := multaEnRango 3 sbu multa

/-- Innumerado tras el Art. 351 (`innumerado-tras-351-1`): "una multa que no sea
inferior al seis por ciento (6%) de una remuneración básica unificada del
trabajador en general ni exceda de dos remuneraciones básicas unificadas del
trabajador en general". Faltas reglamentarias. -/
def multaPorFaltaReglamentariaValida (sbu multa : Nat) : Bool := multaEnRango 2 sbu multa

/-- Toda multa válida para una falta reglamentaria lo es para una contravención. -/
theorem falta_cabe_en_contravencion (sbu m : Nat)
    (h : multaPorFaltaReglamentariaValida sbu m = true) :
    multaPorContravencionValida sbu m = true := by
  simp only [multaPorFaltaReglamentariaValida, multaPorContravencionValida, multaEnRango,
    Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- El tope de la contravención creció con la reforma siempre que tres
remuneraciones básicas superen los US$ 1.500 de antes, es decir, con un salario
básico mayor que US$ 500. En centavos. -/
theorem tope_anterior_se_supera_desde_500 (sbu : Nat) :
    150000 < 3 * sbu ↔ 50000 < sbu := by omega

/-- Con el salario básico de 2026, la multa mínima es de US$ 28,92, menos que los
US$ 30 anteriores, y la máxima de una contravención es de US$ 1.446. -/
example : (Acuerdos.salarioBasico 2026).map (multaPorContravencionValida · 2892) = some true ∧
    (Acuerdos.salarioBasico 2026).map (multaPorContravencionValida · 2891) = some false ∧
    (Acuerdos.salarioBasico 2026).map (multaPorContravencionValida · (usd 1446)) = some true ∧
    (Acuerdos.salarioBasico 2026).map (multaPorContravencionValida · (usd 1447)) = some false := by
  decide

end LeyesEcuador.CodigoTributario
