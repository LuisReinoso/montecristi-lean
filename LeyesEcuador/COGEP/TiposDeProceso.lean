import LeyesEcuador.COGEP.Recursos
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Procedimientos: ordinario, sumario, voluntario, ejecutivo y monitorio (COGEP, Arts. 291 a 293, 295, 297, 333, 335, 336, 351 a 354 y 356 a 360)

Autor: Daniel Sánchez

Cada procedimiento tiene su término para contestar y sus audiencias. Solo el monitorio tiene un
límite de cuantía: cincuenta salarios básicos unificados (Art. 356). El sumario del texto vigente
ya no depende de la cuantía; sus causas están en la lista del Art. 332.

Los términos corren en días hábiles (Art. 73). El salario básico es el del año en que se presenta
la demanda (I-607).
-/

namespace LeyesEcuador.COGEP

open Acuerdos

/-! ## Términos para contestar -/

/-- Procedimientos de conocimiento y ejecutivos del Libro IV. -/
inductive Procedimiento where
  | ordinario
  | sumario
  | ejecutivo
  | monitorio
  deriving Repr, DecidableEq

/-- Quién contesta en un sumario y de qué trata. -/
inductive CausaSumaria where
  /-- Cualquier causa sin término especial. -/
  | general
  /-- Niñez y adolescencia, o despido intempestivo de mujeres embarazadas o en período de
  lactancia y de dirigentes sindicales. -/
  | reducida
  /-- La parte demandada es el Estado o una institución del sector público. -/
  | sectorPublico
  deriving Repr, DecidableEq

/-- Art. 291: "La o el demandado tendrá treinta días para presentar su contestación a la
demanda." -/
def terminoContestacionOrdinario : Nat := 30

/-- Art. 333, numeral 3: "Para contestar la demanda y la reconvención se tendrá un término de
quince días a excepción de la materia de niñez y adolescencia y del despido intempestivo de mujeres
embarazadas o en período de lactancia y los dirigentes sindicales que será de 10 días. El Estado y
las instituciones del Sector Público contestarán la demanda en el término previsto en el artículo
291 de este Código." -/
def terminoContestacionSumario : CausaSumaria → Nat
  | .general => 15
  | .reducida => 10
  | .sectorPublico => terminoContestacionOrdinario

/-- Art. 351: "El demandado contestará la demanda en el término de quince días." -/
def terminoContestacionEjecutivo : Nat := 15

/-- Art. 358: la o el juzgador "concederá el término de quince días para el pago y mandará que se
cite a la o al deudor." -/
def terminoPagoMonitorio : Nat := 15

/-- Término para contestar (o, en el monitorio, para pagar u oponerse). -/
def terminoParaContestar : Procedimiento → CausaSumaria → Nat
  | .ordinario, _ => terminoContestacionOrdinario
  | .sumario, c => terminoContestacionSumario c
  | .ejecutivo, _ => terminoContestacionEjecutivo
  | .monitorio, _ => terminoPagoMonitorio

/-- Ningún procedimiento da más término para contestar que el ordinario. -/
theorem ordinario_el_mas_largo (p : Procedimiento) (c : CausaSumaria) :
    terminoParaContestar p c ≤ terminoParaContestar .ordinario c := by
  cases p <;> cases c <;> decide

/-- En el sumario, el sector público contesta en el mismo término que en el ordinario. -/
theorem sector_publico_como_ordinario :
    terminoParaContestar .sumario .sectorPublico = terminoParaContestar .ordinario .general := rfl

/-- La contestación es oportuna si se presenta dentro del término, contado desde la última
citación (Art. 291: "Este término se contará desde que se practicó la última citación, cuando las
o los demandados son varios."). -/
def contestacionOportuna (cal : Calendario) (p : Procedimiento) (c : CausaSumaria)
    (citaciones : List Nat) (dia : Nat) : Bool :=
  enTermino cal (terminoParaContestar p c) (inicioComun citaciones) dia

/-- Dos demandados citados el lunes (día 0) y el miércoles (día 2) de la primera semana: en un
sumario la contestación del miércoles de la cuarta semana (día 23) está a tiempo y la del jueves
(día 24), no. -/
example : contestacionOportuna (semanaHabil []) .sumario .general [0, 2] 23 = true ∧
    contestacionOportuna (semanaHabil []) .sumario .general [0, 2] 24 = false := by decide

/-! ## Procedimiento ordinario: Arts. 291 a 293, 295 y 297 -/

/-- Art. 292: con la contestación o sin ella, "en el término de tres días posteriores al
vencimiento de los términos previstos en el artículo anterior, la o el juzgador convocará a la
audiencia preliminar, la que deberá realizarse en un término no menor a diez ni mayor a veinte
días." -/
def audienciaPreliminarEnTermino (diasDesdeLaConvocatoria : Nat) : Bool :=
  decide (10 ≤ diasDesdeLaConvocatoria) && decide (diasDesdeLaConvocatoria ≤ 20)

example : audienciaPreliminarEnTermino 9 = false := by decide

example : audienciaPreliminarEnTermino 10 = true ∧ audienciaPreliminarEnTermino 20 = true := by
  decide

/-- Art. 297: "La audiencia de juicio se realizará en el término máximo de treinta días contados
a partir de la culminación de la audiencia preliminar". -/
def terminoMaximoAudienciaDeJuicio : Nat := 30

/-- Días hábiles, como máximo, entre la última citación y la audiencia de juicio de un
ordinario sin reconvención: contestar, convocar, audiencia preliminar y audiencia de juicio. -/
def maximoHastaElJuicioOrdinario : Nat :=
  terminoContestacionOrdinario + 3 + 20 + terminoMaximoAudienciaDeJuicio

theorem juicio_ordinario_en_83_dias : maximoHastaElJuicioOrdinario = 83 := rfl

/-- Art. 291: si se reconviene al actor, "la o el juzgador en los tres días siguientes notificará
y concederá a la o al actor el término de treinta días para contestarla." La reconvención agrega a
lo sumo 33 días hábiles. -/
def maximoHastaElJuicioOrdinarioConReconvencion : Nat := maximoHastaElJuicioOrdinario + 3 + 30

theorem reconvencion_agrega_33 :
    maximoHastaElJuicioOrdinarioConReconvencion - maximoHastaElJuicioOrdinario = 33 := rfl

/-- Art. 293: "Las partes, por una sola vez y de mutuo acuerdo, podrán diferir la audiencia y se
fijará nuevo día y hora para su celebración." -/
def puedenDiferirLaAudiencia (diferimientosPrevios : Nat) (mutuoAcuerdo : Bool) : Bool :=
  mutuoAcuerdo && decide (diferimientosPrevios = 0)

/-- Excepción previa aceptada en la audiencia preliminar (Art. 295). -/
inductive ExcepcionAceptada where
  /-- Art. 295, numeral 1: no subsanable, "se declarará sin lugar la demanda y se ordenará su archivo." -/
  | noSubsanable
  /-- Defecto en la forma de proponer la demanda. -/
  | defectoDeForma
  /-- Falta de capacidad, de personería o incompleta conformación del litis consorcio. -/
  | capacidadOPersoneria
  deriving Repr, DecidableEq

/-- Art. 295, numeral 2: la parte actora subsana "dentro del término de seis días, otorgando a la
parte demandada el término de diez días para completar o reemplazar su contestación". Numeral 3:
"se concederá un término de diez días para subsanar el defecto". Término para que el actor
subsane; `none` si no hay subsanación posible. -/
def terminoParaSubsanar : ExcepcionAceptada → Option Nat
  | .noSubsanable => none
  | .defectoDeForma => some 6
  | .capacidadOPersoneria => some 10

/-- Art. 295: la demanda sigue si el defecto se subsana a tiempo. -/
def demandaSubsiste (e : ExcepcionAceptada) (diasHastaSubsanar : Option Nat) : Bool :=
  match terminoParaSubsanar e, diasHastaSubsanar with
  | some t, some d => decide (d ≤ t)
  | _, _ => false

/-- Una excepción no subsanable termina el proceso, se haga lo que se haga. -/
theorem no_subsanable_archiva (d : Option Nat) : demandaSubsiste .noSubsanable d = false := rfl

/-! ## Procedimiento sumario: Art. 333 -/

/-- Art. 333, numerales 1 y 2: "No procede la reforma de la demanda." "Solo se admitirá la
reconvención conexa." Art. 359, en el monitorio: "En este proceso no procede la reforma a la
demanda, ni la reconvención." El ejecutivo sigue al sumario. Art. 355: "En todo lo no previsto en
este Título serán aplicables las normas del procedimiento sumario." -/
def reformaDeDemandaProcede : Procedimiento → Bool
  | .sumario | .ejecutivo | .monitorio => false
  | .ordinario => true

/-- Art. 333, numeral 4: la audiencia única "se realizará en el término máximo de treinta días a
partir de la contestación a la demanda." En niñez y adolescencia y en el despido intempestivo
protegido, "la audiencia única se realizará en el término máximo de veinte días contados a partir
de la citación." Término máximo y si cuenta desde la citación (`true`) o desde la contestación. -/
def audienciaUnicaSumario : CausaSumaria → Nat × Bool
  | .reducida => (20, true)
  | _ => (30, false)

/-- Días hábiles, como máximo, entre la última citación y la audiencia única del sumario. -/
def maximoHastaLaAudienciaSumaria (c : CausaSumaria) : Nat :=
  if (audienciaUnicaSumario c).2 then (audienciaUnicaSumario c).1
  else terminoContestacionSumario c + (audienciaUnicaSumario c).1

example : maximoHastaLaAudienciaSumaria .general = 45 := rfl

example : maximoHastaLaAudienciaSumaria .reducida = 20 := rfl

example : maximoHastaLaAudienciaSumaria .sectorPublico = 60 := rfl

/-- El sumario llega a la audiencia de prueba antes que el ordinario. -/
theorem sumario_mas_rapido (c : CausaSumaria) :
    maximoHastaLaAudienciaSumaria c < maximoHastaElJuicioOrdinario := by
  cases c <;> decide

/-- Art. 333, numeral 4: "En materia tributaria, en acción especial por clausura de
establecimientos, la audiencia única se realizará en el término máximo de cuarenta y ocho
horas." -/
def horasMaximasAudienciaPorClausura : Nat := 48

/-! ## Procedimientos voluntarios: Arts. 335 y 336 -/

/-- Art. 335: "La o el juzgador convocará a audiencia en un término no menor a diez días ni mayor
a veinte días siguientes a la citación." El mismo rango que la audiencia preliminar. -/
def audienciaVoluntariaEnTermino (diasDesdeLaCitacion : Nat) : Bool :=
  audienciaPreliminarEnTermino diasDesdeLaCitacion

/-- Art. 336: con la oposición "se entenderá que ha surgido una controversia que deberá
sustanciarse por la vía sumaria". Y: "la o el juzgador concederá a las partes el término de quince
días para que anuncien las pruebas". Qué procedimiento sigue y el término para anunciar prueba. -/
def trasLaOposicion (oposicionAdmitida : Bool) : Option (Procedimiento × Nat) :=
  if oposicionAdmitida then some (.sumario, 15) else none

/-! ## Procedimiento ejecutivo: Arts. 351 a 354 -/

/-- Art. 351: "La o el juzgador calificará la demanda en el término de tres días." -/
def terminoCalificacionEjecutivo : Nat := 3

/-- Qué hace la o el deudor en el procedimiento ejecutivo. -/
inductive RespuestaEjecutiva where
  /-- Paga o cumple la obligación. -/
  | paga
  /-- Se opone con alguna de las excepciones del Art. 353. -/
  | excepcionPermitida
  /-- Se opone con excepciones distintas a las del Art. 353. -/
  | excepcionNoPermitida
  /-- No contesta en el término. -/
  | silencio
  deriving Repr, DecidableEq

/-- Qué sigue en el procedimiento ejecutivo. -/
inductive PasoEjecutivo where
  | archivo
  | sentenciaInmediata
  | audienciaUnica
  deriving Repr, DecidableEq

/-- Art. 352: "Si la o el deudor dentro del respectivo término no cumple la obligación, ni propone
excepciones o si las excepciones propuestas son distintas a las permitidas en este Código para
este tipo de procesos, la o el juzgador en forma inmediata pronunciará sentencia mandando que la o
el deudor cumpla con la obligación." Art. 354: "Si se formula oposición debidamente fundamentada"
se convoca a audiencia única. -/
def siguientePasoEjecutivo : RespuestaEjecutiva → PasoEjecutivo
  | .paga => .archivo
  | .excepcionPermitida => .audienciaUnica
  | .excepcionNoPermitida | .silencio => .sentenciaInmediata

/-- Art. 352: la sentencia por falta de contestación "no será susceptible de recurso alguno." -/
def sentenciaEjecutivaRecurrible (p : PasoEjecutivo) : Bool :=
  p != .sentenciaInmediata

/-- Oponerse con excepciones no permitidas equivale a no contestar. -/
theorem excepcion_no_permitida_como_silencio :
    siguientePasoEjecutivo .excepcionNoPermitida = siguientePasoEjecutivo .silencio := rfl

/-- Art. 354: la audiencia única "deberá realizarse en el término máximo de veinte días contados
a partir de la fecha en que concluyó el término para presentar la oposición o para contestar la
reconvención". Y: "De la sentencia cabrá apelación únicamente con efecto no suspensivo". -/
def efectoApelacionEjecutivo : Efecto := efectoDeLaApelacion .poneFin true

theorem ejecutivo_sin_efecto_suspensivo : efectoApelacionEjecutivo = .noSuspensivo := rfl

/-- Art. 354: "No será admisible el recurso de casación para este tipo de procesos." Art. 359, en el
monitorio: "dictará sentencia, contra la cual solo caben la ampliación, aclaración y el recurso de
apelación." -/
def casacionAdmisible : Procedimiento → Bool
  | .ejecutivo | .monitorio => false
  | _ => true

/-! ## Procedimiento monitorio: Arts. 356 a 360 -/

/-- Art. 356: puede iniciar el monitorio quien pretenda cobrar una deuda "cuyo monto no exceda de
cincuenta salarios básicos unificados del trabajador en general, que no conste en título
ejecutivo". Con el salario básico del año de la demanda (I-607). -/
def cuantiaMaximaMonitorio (salarioBasico : Centavos) : Centavos := 50 * salarioBasico

/-- Art. 356: la deuda debe ser "determinada de dinero, líquida, exigible y de plazo vencido" y no
constar en título ejecutivo. -/
def monitorioProcede (salarioBasico monto : Centavos)
    (liquidaExigibleYVencida constaEnTituloEjecutivo : Bool) : Bool :=
  liquidaExigibleYVencida && !constaEnTituloEjecutivo &&
    decide (monto ≤ cuantiaMaximaMonitorio salarioBasico)

/-- Art. 357: "Si la cantidad demandada no excede de los tres salarios básicos unificados del
trabajador en general no se requerirá el patrocinio de un abogado." -/
def monitorioRequiereAbogado (salarioBasico monto : Centavos) : Bool :=
  decide (3 * salarioBasico < monto)

/-- Toda deuda que se puede cobrar sin abogado cabe en el monitorio por su cuantía. -/
theorem sin_abogado_cabe_en_monitorio {s m : Nat} (h : monitorioRequiereAbogado s m = false) :
    m ≤ cuantiaMaximaMonitorio s := by
  simp only [monitorioRequiereAbogado, decide_eq_false_iff_not, Nat.not_lt] at h
  simp only [cuantiaMaximaMonitorio]
  omega

/-- Con más salario básico, nunca cabe menos en el monitorio. -/
theorem monitorio_mono_salario {s₁ s₂ : Nat} (h : s₁ ≤ s₂) :
    cuantiaMaximaMonitorio s₁ ≤ cuantiaMaximaMonitorio s₂ :=
  Nat.mul_le_mul_left 50 h

/-- Cuantía máxima del monitorio en un año, si se conoce el salario básico de ese año. -/
def cuantiaMaximaMonitorioDelAnio (anio : Nat) : Option Centavos :=
  (salarioBasico anio).map cuantiaMaximaMonitorio

/-- Con el salario básico de 2026 (US$ 482), el monitorio llega a US$ 24.100 y no requiere
abogado hasta US$ 1.446. -/
example : cuantiaMaximaMonitorioDelAnio 2026 = some (usd 24100) := by decide

example : monitorioRequiereAbogado (usd 482) (usd 1446) = false ∧
    monitorioRequiereAbogado (usd 482) (usd 1446 + 1) = true := by decide

/-- Una deuda de US$ 24.101 en 2026 ya no cabe en el monitorio. -/
example : monitorioProcede (usd 482) (usd 24101) true false = false := by decide

example : monitorioProcede (usd 482) (usd 24100) true false = true := by decide

/-- Qué hace la o el deudor citado en el monitorio. -/
inductive RespuestaMonitoria where
  | paga
  | noComparece
  | compareceSinOponerse
  | formulaExcepciones
  deriving Repr, DecidableEq

/-- Qué sigue en el monitorio. -/
inductive PasoMonitorio where
  | archivo
  | ejecucion
  | audienciaUnica
  deriving Repr, DecidableEq

/-- Art. 358: "Si la o el deudor no comparece dentro del término concedido para el efecto o si lo
hace sin manifestar oposición, el auto interlocutorio al que se refiere el inciso primero quedará
en firme, tendrá el efecto de cosa juzgada y se procederá a la ejecución". Art. 359: si "formula
excepciones, la o el juzgador convocará a audiencia única". Art. 361: si paga, "ordenará el
archivo". -/
def siguientePasoMonitorio : RespuestaMonitoria → PasoMonitorio
  | .paga => .archivo
  | .noComparece | .compareceSinOponerse => .ejecucion
  | .formulaExcepciones => .audienciaUnica

/-- Callar en el monitorio lleva directo a la ejecución. -/
theorem silencio_monitorio_ejecuta : siguientePasoMonitorio .noComparece = .ejecucion := rfl

/-- Art. 360: "Desde que se cite el reclamo, la deuda devengará el máximo interés convencional y de
mora legalmente permitido. Salvo que existan intereses compensatorios pactados que ya estuviesen
devengándose." Día desde el que corren los intereses. -/
def inicioDeInteresesMonitorio (citacion : Nat) (compensatoriosDesde : Option Nat) : Nat :=
  compensatoriosDesde.getD citacion

end LeyesEcuador.COGEP
