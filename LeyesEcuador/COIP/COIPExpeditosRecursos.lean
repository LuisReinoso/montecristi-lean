import LeyesEcuador.COIP.COIPAudienciasPlazos
import LeyesEcuador.COIP.COIPLibertadSexual

/-!
# Procedimiento expedito, acción privada, violencia de género y recursos (COIP, Arts. 642 a 665)

Autor: Daniel Sánchez

Los plazos del procedimiento expedito de contravenciones (Arts. 642 a 645), de la querella
(Arts. 648 y 651) y del procedimiento unificado de violencia (Arts. 651.1, 651.3 y 651.6); los
plazos de la apelación, la casación, la revisión y el recurso de hecho (Arts. 654 a 661), y el
cumplimiento de la conciliación (Art. 665).

Los días para interponer un recurso se cuentan como días hábiles (Art. 573, I-531).
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 642 y 643: contravenciones penales y de violencia -/

/-- Art. 642, numeral 2: la audiencia de juzgamiento "deberá realizarse en un plazo máximo de diez
días".

Art. 643, numeral 11: la audiencia "tendrá lugar en un plazo máximo de diez días contados a partir de
la fecha de notificación". -/
def plazoAudienciaContravencion : Nat := 10

/-- Art. 642, numeral 3: "Hasta tres días antes de la audiencia, las partes realizarán el anuncio de
pruebas por escrito, salvo en el caso de contravenciones flagrantes." -/
def anuncioDePruebasATiempo (diaDelAnuncio diaDeLaAudiencia : Nat) (flagrante : Bool) : Bool :=
  if flagrante then decide (diaDelAnuncio ≤ diaDeLaAudiencia)
  else decide (diaDelAnuncio + 3 ≤ diaDeLaAudiencia)

example : anuncioDePruebasATiempo 7 10 false = true ∧ anuncioDePruebasATiempo 8 10 false = false ∧
    anuncioDePruebasATiempo 10 10 true = true := by decide

/-- Art. 642, numeral 4: si la persona procesada no asiste, se dispone "su detención que no excederá
de veinticuatro horas con el único fin de que comparezca a ella."

Art. 643, numeral 12: "La detención no excederá de veinticuatro horas, y tendrá como único fin su
comparecencia a la audiencia."

Es el mismo tope de toda detención (Art. 532). -/
def detencionParaComparecer (horas : Nat) : Bool := detencionValida horas

/-- Art. 643, numeral 11: "No podrá diferirse la audiencia sino a solicitud expresa y conjunta de
ambas partes por una sola vez, indicando día y hora para su continuación, la que no excederá de
quince días a partir de la fecha de su inicio." -/
def diferimientoValido (solicitudConjunta : Bool) (diferimientosPrevios diasHastaContinuar : Nat) :
    Bool :=
  solicitudConjunta && decide (diferimientosPrevios = 0) && decide (diasHastaContinuar ≤ 15)

/-- Art. 643, numeral 4: los agentes de policía elaboran el parte y los informes "dentro de las
veinte y cuatro horas de producido el incidente". Es el plazo de remisión del Art. 558. -/
def horasParteContravencion : Nat := 24

theorem parte_como_art558 : horasParteContravencion = horasParteDeViolencia := rfl

/-! ## Arts. 644 y 645: contravenciones de tránsito -/

inductive EstadoBoleta where
  | impugnada
  | aceptada
  | pendiente
  deriving Repr, DecidableEq

/-- Art. 644: la boleta se puede impugnar "dentro del término de tres días contados a partir de la
citación".

Art. 644: "Las boletas de citación que no sean impugnadas dentro del término de tres días se
entenderán aceptadas voluntariamente". Los días son hábiles porque el artículo dice "término"
(I-531). -/
def estadoBoleta (diaHabilDeImpugnacion : Option Nat) (diasHabilesDesdeLaCitacion : Nat) :
    EstadoBoleta :=
  match diaHabilDeImpugnacion with
  | some d => if d ≤ 3 then .impugnada else .aceptada
  | none => if diasHabilesDesdeLaCitacion ≤ 3 then .pendiente else .aceptada

/-- Impugnar al cuarto día hábil no evita que la boleta quede aceptada. -/
example : estadoBoleta (some 4) 4 = .aceptada ∧ estadoBoleta (some 3) 4 = .impugnada ∧
    estadoBoleta none 3 = .pendiente := by decide

/-- Art. 644: la multa aceptada se paga "dentro del plazo de diez días siguientes a la emisión de la
boleta."

Art. 644: la sentencia "podrá ser apelada ante la Corte Provincial, únicamente si la pena es
privativa de libertad."

Art. 645: el detenido por una contravención de tránsito con pena privativa de libertad es puesto a
órdenes del juzgador "dentro de las veinticuatro horas siguientes, para su juzgamiento en una sola
audiencia donde se presentará la prueba." -/
def plazoPagoBoleta : Nat := 10

def sentenciaTransitoApelable (s : SancionTransito) : Bool := decide (0 < s.prision.max)

def horasJuzgamientoTransito : Nat := 24

/-- La sentencia por conducir en el grado máximo de embriaguez es apelable. -/
example : (embriaguez 121 false).map sentenciaTransitoApelable = some true := by decide

/-! ## Arts. 648 y 651: ejercicio privado de la acción -/

/-- Art. 648: "Citado la o el querellado la contestará en un plazo de diez días. Una vez contestada,
la o el juzgador concederá un plazo de seis días para que las partes presenten y soliciten prueba
documental". -/
def plazoContestarQuerella : Nat := 10

def plazoPruebaQuerella : Nat := 6

/-- Art. 651: la querella se entiende abandonada "si la o el querellante deja de impulsarla por
treinta días, contados desde la última petición o reclamación que se ha presentado a la o al
juzgador".

Art. 651: "La o el juzgador declarará abandonada la querella únicamente a petición de la o el
querellado." No hay abandono si el estado del proceso ya no necesita el impulso del querellante. -/
def querellaAbandonada (diasSinImpulso : Nat) (necesitaImpulso pideElQuerellado : Bool) : Bool :=
  decide (30 ≤ diasSinImpulso) && necesitaImpulso && pideElQuerellado

/-- Sin pedido del querellado no hay abandono, por larga que sea la inactividad. -/
theorem abandono_a_peticion (d : Nat) (n : Bool) : querellaAbandonada d n false = false := by
  simp [querellaAbandonada]

/-! ## Arts. 651.1, 651.3 y 651.6: delitos de violencia contra la mujer o el núcleo familiar -/

/-- Art. 651.1, numeral 7: el juez deprecado practica las diligencias "en un término máximo de tres
días."

Art. 651.1, numeral 13: ante el pedido de procedimiento abreviado, "el juez convocará tres días
después la audiencia oral y pública en la que se definirá si se acepta o rechaza el procedimiento
abreviado."

Art. 651.1, numeral 14: la audiencia de formulación de cargos y la preparatoria de juicio "tendrá
lugar en un plazo máximo de cinco días contados a partir de la solicitud del fiscal." -/
def terminoDeprecatorioViolencia : Nat := 3

def diasAudienciaAbreviadoViolencia : Nat := 3

def plazoAudienciaCargosViolencia : Nat := 5

/-- Etapas del procedimiento unificado y quién las conoce. -/
inductive EtapaViolencia where
  | instruccion
  | evaluacionYPreparatoria
  | juicio
  deriving Repr, DecidableEq

/-- Art. 651.1, numeral 2: la o el juez de violencia es competente "hasta la etapa de evaluación y
preparatoria de juicio. El tribunal de garantías penales conocerá la etapa de juicio." Dice si conoce
el juez de violencia. -/
def conoceJuezDeViolencia : EtapaViolencia → Bool
  | .juicio => false
  | _ => true

/-- La clase de violencia para la suspensión del proceso del Art. 651.3. -/
inductive ViolenciaSuspendible where
  | fisica (diasIncapacidad : Nat)
  | psicologica (penaMaximaDias : Nat)
  deriving Repr, DecidableEq

/-- Art. 651.3: la suspensión cabe en la violencia física "cuando la lesión no supere 30 días de
incapacidad o enfermedad o delitos de violencia psicológica contra la mujer o miembros del núcleo
familiar, cuya pena máxima sea de un año." El tope de un año es solo de la violencia psicológica
(I-532). -/
def claseSuspendible : ViolenciaSuspendible → Bool
  | .fisica d => decide (d ≤ 30)
  | .psicologica p => decide (p ≤ anios 1)

/-- Art. 651.3: "Podrá suspenderse la sustanciación del proceso a petición de la víctima y deberá
contar con la autorización de la o el fiscal y se podrá solicitar hasta la audiencia preparatoria de
juicio".

Art. 651.3: "La persona procesada no debe tener otra sentencia o proceso en curso por delitos de
violencia contra la mujer y miembros del núcleo familiar, ni que haya sido beneficiada por una salida
alternativa en otra causa". -/
def suspensionDelProcesoProcede (v : ViolenciaSuspendible) (pideLaVictima autorizaElFiscal
    antesDeLaPreparatoria otraCausaDeViolencia salidaAlternativaPrevia : Bool) : Bool :=
  claseSuspendible v && pideLaVictima && autorizaElFiscal && antesDeLaPreparatoria &&
    !otraCausaDeViolencia && !salidaAlternativaPrevia

/-- La violencia psicológica simple admite la suspensión; la agravada, con pena de hasta tres años,
no. -/
example : claseSuspendible (.psicologica (violenciaPsicologica false).max) = true ∧
    claseSuspendible (.psicologica (violenciaPsicologica true).max) = false := by decide

/-- Fundamento de I-532: una lesión de nueve a treinta días, aumentada en un tercio por el Art. 156,
pasa de un año. Si el tope de un año también valiera para la violencia física, el límite real sería
de ocho días y no de treinta. -/
theorem tope_de_un_anio_bajaria_a_ocho_dias :
    (lesionesPorDias 30).map (fun r => decide ((violenciaFisica r).max ≤ anios 1)) = some false ∧
      (lesionesPorDias 9).map (fun r => decide ((violenciaFisica r).max ≤ anios 1)) = some false ∧
      (lesionesPorDias 8).map (fun r => decide ((violenciaFisica r).max ≤ anios 1)) = some true ∧
      claseSuspendible (.fisica 30) = true := by decide

/-- Art. 651.6, numeral 3: la justicia restaurativa "Se realizará únicamente por petición de la
víctima y siempre que la parte acusada esté de acuerdo. No reemplazará la sanción de privación de
libertad ni será un elemento para reducir la pena."

Art. 651.6, numeral 4: "Cuando la víctima sea mayor de 12 años, su consentimiento debe ser libre y
voluntario y deberá contar con autorización de su representante legal o tutor." La autorización se
pide hasta los dieciocho años (I-533). -/
def faseRestaurativaProcede (edadVictima : Nat) (pideLaVictima aceptaLaPersonaSentenciada
    autorizaElRepresentante : Bool) : Bool :=
  pideLaVictima && aceptaLaPersonaSentenciada &&
    (decide (18 ≤ edadVictima) || autorizaElRepresentante)

/-- La fase restaurativa no cambia la pena. -/
def penaTrasFaseRestaurativa (pena : Nat) (_acuerdo : Bool) : Nat := pena

example : faseRestaurativaProcede 15 true true false = false ∧
    faseRestaurativaProcede 15 true true true = true ∧
    faseRestaurativaProcede 30 true true false = true := by decide

/-! ## Arts. 654 a 661: recursos -/

inductive Recurso where
  | apelacion
  | casacion
  | deHecho
  deriving Repr, DecidableEq

/-- Art. 654, numeral 1: la apelación "Se interpondrá ante la o el juzgador o tribunal dentro de los
tres días de notificado el auto o sentencia."

Art. 657, numeral 1: la casación, "Dentro de los cinco días hábiles contados a partir de la
notificación de la sentencia."

Art. 661: el recurso de hecho, "dentro los tres días posteriores a la notificación del auto que lo
niegue". -/
def diasParaInterponer : Recurso → Nat
  | .apelacion => 3
  | .casacion => 5
  | .deHecho => 3

/-- El recurso se interpone a tiempo si los días hábiles desde la notificación no pasan del plazo. -/
def recursoATiempo (cal : COGEP.Calendario) (r : Recurso) (notificacion n : Nat) : Bool :=
  actoPenalATiempo cal true notificacion n (diasParaInterponer r)

/-- Con una sentencia notificada un viernes (día 4), la apelación llega hasta el miércoles y la
casación hasta el viernes siguiente. -/
example : recursoATiempo (COGEP.semanaHabil []) .apelacion 4 5 = true ∧
    recursoATiempo (COGEP.semanaHabil []) .apelacion 4 6 = false ∧
    recursoATiempo (COGEP.semanaHabil []) .casacion 4 7 = true ∧
    recursoATiempo (COGEP.semanaHabil []) .casacion 4 10 = false := by decide

/-- Art. 654, numeral 2: "La o el juzgador o tribunal, resolverá sobre la admisión del recurso en el
plazo de tres días contados desde su interposición."

Art. 654, numeral 3: el proceso se remite a la Sala "en el plazo de tres días contados desde que se
encuentra ejecutoriada la providencia que lo conceda."

Art. 654, numeral 4: la sala convoca a audiencia "dentro del plazo de cinco días subsiguientes a la
recepción del expediente".

Art. 654, numeral 7: la resolución se reduce a escrito y se notifica "en el plazo de tres días
después de ser anunciada en audiencia." -/
def etapasApelacion : List Nat := [3, 3, 5, 3]

/-- Art. 657, numeral 1: el proceso se remite a la Corte Nacional "en el plazo máximo de tres días
hábiles, una vez ejecutoriada la providencia que la conceda."

Art. 657, numeral 2: "El tribunal designado por sorteo, dentro del plazo de tres días convocará a
audiencia."

Art. 657, numeral 3: la audiencia "se realizará dentro del plazo de cinco días contados desde la
convocatoria."

Art. 657, numeral 7: "La sentencia se notifica dentro de los tres días de finalizada la audiencia." -/
def etapasCasacion : List Nat := [3, 3, 5, 3]

/-- Sumados, los plazos internos de la apelación y de la casación son los mismos: catorce días. No
cuentan la ejecutoria de las providencias ni el tiempo entre la convocatoria y la audiencia de
apelación, que el Código no fija. -/
theorem apelacion_y_casacion_catorce_dias :
    etapasApelacion.sum = 14 ∧ etapasCasacion = etapasApelacion := by decide

/-- Art. 655: "Si la Sala respectiva no resuelve la apelación del auto de sobreseimiento, en el plazo
máximo de sesenta días desde la fecha de recepción del proceso, este quedará confirmado en todas sus
partes". `resolucion` es lo que decidió la Sala: `some true` si confirma. -/
def sobreseimientoConfirmado (resolucion : Option Bool) (diasDesdeLaRecepcion : Nat) : Bool :=
  match resolucion with
  | some confirma => confirma
  | none => decide (60 < diasDesdeLaRecepcion)

example : sobreseimientoConfirmado none 60 = false ∧ sobreseimientoConfirmado none 61 = true := by
  decide

/-- Art. 658: las tres causas de la revisión. -/
inductive CausaRevision where
  /-- Art. 658, numeral 1: "Si se comprueba la existencia de la persona que se creía muerta." -/
  | personaViva
  /-- Art. 658, numeral 2: "Si existen, simultáneamente, dos sentencias condenatorias sobre una misma
  infracción contra diversas personas sentenciadas que, por ser contradictorias, revelen que una de
  ellas está errada." -/
  | sentenciasContradictorias
  /-- Art. 658, numeral 3: "Si la sentencia se ha dictado en virtud de documentos o testigos falsos o
  de informes periciales maliciosos o errados." -/
  | pruebaFalsa
  deriving Repr, DecidableEq

/-- Art. 658: "El recurso de revisión podrá proponerse en cualquier tiempo, ante la Corte Nacional de
Justicia, después de ejecutoriada la sentencia condenatoria".

Art. 658: "La revisión solo podrá declararse en virtud de nuevas pruebas que demuestren el error de
hecho de la sentencia impugnada."

Art. 660, numeral 4: "El rechazo de la revisión, no impedirá que pueda proponerse una nueva,
fundamentada en una causa diferente." -/
def revisionAdmisible (condenaEjecutoriada pruebasNuevas : Bool) (causa : CausaRevision)
    (causasRechazadas : List CausaRevision) : Bool :=
  condenaEjecutoriada && pruebasNuevas && !causasRechazadas.contains causa

/-- La revisión se puede rechazar a lo más tres veces: con las tres causas usadas ya no cabe otra. -/
theorem revision_se_agota (c p : Bool) (causa : CausaRevision) :
    revisionAdmisible c p causa [.personaViva, .sentenciasContradictorias, .pruebaFalsa] = false := by
  cases c <;> cases p <;> cases causa <;> decide

/-- Art. 660, numeral 1: la recepción se pone en conocimiento de las partes "en el plazo máximo de
cinco días".

Art. 660, numeral 3: "La resolución se anunciará en la misma audiencia, debiendo notificarla dentro
de los tres días siguientes." -/
def plazoRecepcionRevision : Nat := 5

def plazoNotificarRevision : Nat := 3

/-- Art. 661, numeral 3: si el recurso de hecho fue infundado, "se suspenderán los plazos de
prescripción de la acción y caducidad de la prisión preventiva."

Días de prisión que cuentan para la caducidad cuando hubo un recurso de hecho. -/
def diasContablesTrasRecursoDeHecho (diasPreso diasDelRecurso : Nat) (infundado : Bool) : Nat :=
  if infundado then diasPreso - diasDelRecurso else diasPreso

/-! ## Art. 665: cumplimiento de la conciliación -/

inductive EstadoConciliacion where
  | accionExtinguida
  | enCumplimiento
  | revocable
  deriving Repr, DecidableEq

/-- Art. 665, numeral 5: "Cumplido el acuerdo, la o el juzgador declarará la extinción del ejercicio
de la acción penal."

Art. 665, numeral 8: "El plazo máximo para cumplir con los acuerdos de conciliación será de ciento
ochenta días."

Art. 665, numeral 10: "No se admitirá prórroga del término para cumplir el acuerdo." El plazo pactado
no puede pasar de ciento ochenta días. -/
def estadoConciliacion (plazoPactado diasTranscurridos : Nat) (cumplido : Bool) :
    EstadoConciliacion :=
  if cumplido then .accionExtinguida
  else if diasTranscurridos ≤ min plazoPactado 180 then .enCumplimiento
  else .revocable

/-- Pactar un año no da más que ciento ochenta días. -/
example : estadoConciliacion 365 181 false = .revocable ∧
    estadoConciliacion 365 180 false = .enCumplimiento := by decide

/-- Art. 665, numeral 9: "Durante el plazo para el cumplimiento de los acuerdos de conciliación se
suspenderá el tiempo imputable a la prescripción del ejercicio de la acción penal".

Art. 665, numeral 11: "Revocada el acta o resolución de conciliación no podrá volver a concedérsela."
-/
def accionPrescritaConConciliacion (c : Categoria) (plazo diasTranscurridos diasEnConciliacion :
    Nat) : Bool :=
  accionPrescrita c plazo (diasTranscurridos - diasEnConciliacion)

/-- La conciliación nunca adelanta la prescripción. -/
theorem conciliacion_no_adelanta_prescripcion (c : Categoria) (plazo d e : Nat)
    (h : accionPrescritaConConciliacion c plazo d e = true) : accionPrescrita c plazo d = true := by
  simp only [accionPrescritaConConciliacion, accionPrescrita, Bool.and_eq_true,
    decide_eq_true_eq] at h ⊢
  exact ⟨h.1, by omega⟩

end LeyesEcuador.COIP
