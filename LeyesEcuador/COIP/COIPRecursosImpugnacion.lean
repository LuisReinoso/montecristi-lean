import LeyesEcuador.COIP.COIPInvestigacionJuicio
import LeyesEcuador.COIP.COIPExpeditosRecursos

/-!
# Expedito, querella, violencia y recursos (COIP, Arts. 641 a 662)

Autor: Daniel Sánchez

Las condiciones del procedimiento expedito (Art. 641), de la querella (Arts. 647 y 650) y de la revocatoria de la
suspensión en los delitos de violencia (Art. 651.4), y las reglas de los recursos: a quién benefician, cuándo se
abandonan, qué anula el proceso (Art. 652), qué decisión admite cada recurso (Arts. 638, 653 y 656) y quién puede
pedir la revisión (Art. 659). Al final, las reglas de la conciliación (Art. 662).

Los plazos de los recursos están en `COIPExpeditosRecursos.lean`.
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 641, 647 y 650: expedito y querella -/

/-- Las infracciones, para saber si van por el procedimiento expedito. -/
inductive ClaseParaExpedito where
  | contravencionPenal
  | contravencionDeTransito
  | contraConsumidores
  | delito
  deriving Repr, DecidableEq

/-- Art. 641: las contravenciones penales, de tránsito y las infracciones contra consumidores "serán susceptibles
de procedimiento expedito. El procedimiento se desarrollará en una sola audiencia ante la o el juzgador
competente". -/
def vaPorExpedito : ClaseParaExpedito → Bool
  | .delito => false
  | _ => true

/-- Art. 641: en la audiencia la víctima y el denunciado "podrán llegar a una conciliación, salvo el caso de
violencia contra la mujer o miembros del núcleo familiar." -/
def conciliacionEnExpedito (c : ClaseParaExpedito) (violenciaIntrafamiliar : Bool) : Bool :=
  vaPorExpedito c && !violenciaIntrafamiliar

inductive Querellante where
  | victima
  | apoderadoEspecial
  | otraPersona
  deriving Repr, DecidableEq

/-- Art. 647, numeral 1: la querella se propone "por sí o mediante apoderada o apoderado especial ante la o el juez
garantías penales."

Art. 647, numeral 5: "Cualquier persona podrá presentar una querella en el caso de delitos de acción privada
contra animales que forman parte del ámbito de la fauna urbana."

El numeral 5 es la excepción a la regla del Art. 410, que reserva la querella a la víctima. -/
def puedeQuerellar (q : Querellante) (contraFaunaUrbana : Bool) : Bool :=
  contraFaunaUrbana || q != .otraPersona

/-- Un vecino puede querellar por el maltrato de un perro ajeno, pero no por la calumnia contra otro. -/
example : puedeQuerellar .otraPersona true = true ∧ puedeQuerellar .otraPersona false = false := by decide

/-- Art. 647, numeral 4: en la acción privada "no se ordenarán medidas cautelares y podrán concluir por abandono,
desistimiento, remisión o cualquier otra forma permitida por este Código." -/
def cautelarPuedeOrdenarse (a : Accion) (i : Infraccion) (pideElFiscal : Bool) : Bool :=
  a == .publica && medidaPuedeOrdenarse .cautelar i pideElFiscal

/-- La prohibición concuerda con el Art. 539, que también excluye la prisión preventiva en la acción privada. -/
theorem querella_sin_cautelares (p : PedidoPrisionPreventiva) (f : Bool) (h : p.accion = .privada) :
    cautelarPuedeOrdenarse p.accion p.infraccion f = false ∧ prisionPreventivaImprocedente p = true := by
  simp [cautelarPuedeOrdenarse, prisionPreventivaImprocedente, h]

/-- Art. 650: si el querellante "no asiste de manera injustificada a la audiencia, la o el juzgador, de oficio
declarará desierta la querella con los mismos efectos del abandono". -/
def querellaDesierta (asiste justifica : Bool) : Bool := !asiste && !justifica

/-- Cómo termina la querella por inactividad: por falta a la audiencia, de oficio; por treinta días sin impulso,
solo a pedido del querellado (Art. 651). -/
def querellaTerminada (asiste justifica : Bool) (diasSinImpulso : Nat)
    (necesitaImpulso pideElQuerellado : Bool) : Bool :=
  querellaDesierta asiste justifica || querellaAbandonada diasSinImpulso necesitaImpulso pideElQuerellado

example : querellaTerminada false false 0 true false = true ∧
    querellaTerminada true false 60 true false = false := by decide

/-! ## Art. 651.4: revocatoria de la suspensión en violencia -/

/-- Art. 651.4: "Cuando la persona procesada incumpla cualquiera de las condiciones impuestas o transgreda los plazos
pactados", se convoca a la audiencia de revocatoria "a petición del fiscal o la víctima". -/
def suspensionSeRevoca (condicionesCumplidas : List Bool) (transgredePlazos pideFiscalOVictima : Bool) : Bool :=
  (!condicionesCumplidas.all id || transgredePlazos) && pideFiscalOVictima

/-- Art. 651.4: "Revocada la suspensión condicional, esta no podrá volver a concederse." -/
def suspensionPuedeConcederse (v : ViolenciaSuspendible) (pideLaVictima autorizaElFiscal
    antesDeLaPreparatoria otraCausa salidaPrevia yaRevocada : Bool) : Bool :=
  suspensionDelProcesoProcede v pideLaVictima autorizaElFiscal antesDeLaPreparatoria otraCausa salidaPrevia &&
    !yaRevocada

theorem revocada_no_vuelve (v : ViolenciaSuspendible) (a b c d e : Bool) :
    suspensionPuedeConcederse v a b c d e true = false := by simp [suspensionPuedeConcederse]

/-! ## Art. 652: reglas de la impugnación -/

/-- Art. 652, numeral 5: "el recurso interpuesto por una de ellas, beneficiará a las demás, siempre que la decisión no
se funde en motivos exclusivamente personales. Este beneficio será exigible aunque medie sentencia ejecutoriada
que declarará la culpabilidad."

Pena de quien no recurrió, según la que obtuvo quien sí lo hizo. Como es un beneficio, nunca sube. -/
def penaDeQuienNoRecurrio (impuesta nueva : Nat) (motivosPersonales : Bool) : Nat :=
  if motivosPersonales then impuesta else min impuesta nueva

theorem recurso_ajeno_no_empeora (i n : Nat) (m : Bool) : penaDeQuienNoRecurrio i n m ≤ i := by
  cases m <;> simp only [penaDeQuienNoRecurrio, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Art. 652, numeral 7: el tribunal "no empeorará la situación jurídica de la persona sentenciada cuando sea la única
recurrente."

Es la regla del Art. 5, numeral 7. Entre dos condenados, si la única recurrente baja de diez a siete años, la otra
baja también, salvo que el motivo sea personal. -/
example : penaTrasRecurso (anios 10) (anios 7) true = anios 7 ∧
    penaTrasRecurso (anios 10) (anios 13) true = anios 10 ∧
    penaDeQuienNoRecurrio (anios 10) (anios 7) false = anios 7 ∧
    penaDeQuienNoRecurrio (anios 10) (anios 7) true = anios 10 := by decide

inductive SuerteDelRecurso where
  | abandonado
  | desistido
  | seResuelve
  deriving Repr, DecidableEq

/-- Art. 652, numeral 8: la falta de comparecencia "dará lugar a que se declare el abandono del recurso respecto de los
ausentes y continuará la audiencia con relación a los presentes."

Art. 652, numeral 9: "En caso de que el recurrente no fundamente el recurso, se entenderá su desistimiento." -/
def suerteDelRecurso (comparece fundamenta : Bool) : SuerteDelRecurso :=
  if !comparece then .abandonado else if !fundamenta then .desistido else .seResuelve

/-- Art. 652, numeral 2: "La o el defensor público o privado no podrá desistir de los recursos sin mandato expreso de la
persona procesada." -/
def desistimientoDelRecursoValido (loHaceElDefensor mandatoExpreso : Bool) : Bool :=
  !loHaceElDefensor || mandatoExpreso

/-- Las causas que vician el procedimiento, del numeral 10. -/
inductive CausaDeNulidad where
  /-- Art. 652, numeral 10, literal a: "La falta de competencia de la o el juzgador, cuando no pueda subsanarse con la
  inhibición." -/
  | incompetencia (subsanable : Bool)
  /-- Art. 652, numeral 10, literal b: "Cuando la sentencia no reúna los requisitos establecidos en este Código." -/
  | sentenciaSinRequisitos
  /-- Art. 652, numeral 10, literal c: "Cuando exista violación de trámite, siempre que conlleve una violación al derecho
  a la defensa."

  La sentencia 025-17-SEP-CC de la Corte Constitucional pide además que el juez nombre la norma procesal inobservada; no
  basta invocar la Constitución. -/
  | violacionDeTramite (nombraLaNormaProcesal violaLaDefensa : Bool)
  deriving Repr, DecidableEq

def CausaDeNulidad.vicia : CausaDeNulidad → Bool
  | .incompetencia s => !s
  | .sentenciaSinRequisitos => true
  | .violacionDeTramite n d => n && d

/-- Art. 652, numeral 10: "Habrá lugar a esta declaratoria de nulidad, únicamente si la causa que la provoca tiene
influencia en la decisión del proceso." -/
def nulidadEnRecurso (c : CausaDeNulidad) (influyeEnLaDecision : Bool) : Bool :=
  c.vicia && influyeEnLaDecision

/-- En la preparatoria basta la indefensión (Art. 604); en el recurso, además, el vicio tiene que haber influido. Lo
que anula en el recurso también anulaba en la preparatoria. -/
theorem nulidad_en_recurso_mas_estricta (c : CausaDeNulidad) (i d : Bool) (h : nulidadEnRecurso c i = true) :
    nulidadEnPreparatoria c.vicia i d = true := by
  simp only [nulidadEnRecurso, Bool.and_eq_true] at h
  simp [nulidadEnPreparatoria, h.1, h.2]

/-! ## Arts. 638, 653 y 656: qué decisión admite cada recurso -/

/-- Las decisiones que se quieren impugnar. -/
inductive DecisionImpugnada where
  | prescripcionDeAccionOPena
  /-- La Corte Nacional (Res. 14-2020) resolvió que el auto de nulidad dictado en apelación o casación no se apela. -/
  | autoDeNulidad (dictadoAlResolverUnRecurso : Bool)
  | sobreseimiento (huboAcusacionFiscal : Bool)
  | sentencia (enAbreviado : Bool)
  | prisionPreventiva (enCargosOInstruccion : Bool)
  | negativaDeSuspensionCondicional
  /-- Art. 670, incidentes de la ejecución de la pena: "Contra la resolución procederá el recurso de
  apelación". -/
  | incidenteDeEjecucion
  /-- Art. 644: la sentencia de una contravención de tránsito se apela "únicamente si la pena es
  privativa de libertad". -/
  | sentenciaDeTransito (penaPrivativaDeLibertad : Bool)
  | otra
  deriving Repr, DecidableEq

/-- Art. 653, numeral 3: "Del auto de sobreseimiento, si existió acusación fiscal."

Art. 653, numeral 5: "De la resolución que conceda o niegue la prisión preventiva siempre que esta decisión haya sido
dictada en la formulación de cargos o durante la instrucción fiscal."

Art. 652, numeral 1: las decisiones "serán impugnables solo en los casos y formas expresamente determinados en este
Código", así que lo que ni el Art. 653 ni otro artículo del Código permite no se apela; `otra` es ese caso. -/
def apelable : DecisionImpugnada → Bool
  | .prescripcionDeAccionOPena | .sentencia _ | .negativaDeSuspensionCondicional => true
  | .autoDeNulidad enRecurso => !enRecurso
  | .sobreseimiento acuso => acuso
  | .prisionPreventiva temprana => temprana
  | .incidenteDeEjecucion => true
  | .sentenciaDeTransito prision => prision
  | .otra => false

/-- Art. 656: la casación "procederá contra las sentencias, cuando se haya violado la ley, ya por contravenir
expresamente a su texto, ya por haber hecho una indebida aplicación de ella, o por haberla interpretado
erróneamente."

Art. 656: "No son admisibles los recursos que contengan pedidos de revisión de los hechos del caso concreto, ni de nueva
valoración de la prueba."

Art. 638: en el abreviado "La sentencia sólo será impugnable por apelación." -/
def casable (d : DecisionImpugnada) (violaLaLey pideRevisarHechosOPrueba : Bool) : Bool :=
  match d with
  | .sentencia abreviado => !abreviado && violaLaLey && !pideRevisarHechosOPrueba
  | _ => false

/-- Todo lo que admite casación admitía apelación. -/
theorem casable_implica_apelable (d : DecisionImpugnada) (v p : Bool) (h : casable d v p = true) :
    apelable d = true := by
  cases d <;> simp_all [casable, apelable]

/-- La sentencia del abreviado se apela pero no se casa; el sobreseimiento sin acusación no se apela. -/
example : apelable (.sentencia true) = true ∧ casable (.sentencia true) true false = false ∧
    casable (.sentencia false) true false = true ∧ apelable (.sobreseimiento false) = false := by decide

/-! ## Art. 659: quién pide la revisión -/

inductive PideRevision where
  | condenada
  | conyugeParientesOHerederos
  | juzgador
  | cualquierPersona
  deriving Repr, DecidableEq

/-- Art. 659: la revisión la puede pedir "la persona condenada, por cualquier persona o por la o el mismo juzgador, si
aparece la persona que se creía muerta".

Art. 659: "En los demás casos, solo podrá interponer el recurso la persona condenada y si ha fallecido, podrán hacerlo su
cónyuge, su pareja en unión de hecho, sus hijos, sus parientes o herederos." -/
def puedePedirRevision (c : CausaRevision) (q : PideRevision) (condenadaFallecida : Bool) : Bool :=
  match c, q with
  | .personaViva, _ => true
  | _, .condenada => true
  | _, .conyugeParientesOHerederos => condenadaFallecida
  | _, _ => false

/-- Art. 659: "Cuando se haya declarado el abandono del recurso, no se podrá admitir uno nuevo por las mismas causas."

Una causa abandonada cuenta como una rechazada (Art. 660, numeral 4). -/
def revisionPuedeInterponerse (condenaEjecutoriada pruebasNuevas : Bool) (c : CausaRevision) (q : PideRevision)
    (condenadaFallecida : Bool) (rechazadasOAbandonadas : List CausaRevision) : Bool :=
  puedePedirRevision c q condenadaFallecida &&
    revisionAdmisible condenaEjecutoriada pruebasNuevas c rechazadasOAbandonadas

/-- Si aparece viva la supuesta víctima, cualquiera puede pedir la revisión; por un testigo falso, los hijos solo si la
persona condenada murió. -/
example : revisionPuedeInterponerse true true .personaViva .cualquierPersona false [] = true ∧
    revisionPuedeInterponerse true true .pruebaFalsa .conyugeParientesOHerederos false [] = false ∧
    revisionPuedeInterponerse true true .pruebaFalsa .conyugeParientesOHerederos true [] = true ∧
    revisionPuedeInterponerse true true .pruebaFalsa .condenada false [.pruebaFalsa] = false := by decide

/-! ## Art. 662: conciliación -/

/-- Art. 662, numeral 1: "Consentimiento libre y voluntario de la víctima, del procesado. Tanto la víctima como el procesado
podrán retirar este consentimiento en cualquier momento de la actuación."

Cada argumento dice si esa persona consiente hoy. -/
def conciliacionPuedeSeguir (consienteLaVictima consienteElProcesado : Bool) : Bool :=
  consienteLaVictima && consienteElProcesado

/-- Art. 662, numeral 3: "La participación del procesado no se podrá utilizar como prueba de admisión de culpabilidad en
procedimientos jurídicos ulteriores."

Art. 662, numeral 4: "El incumplimiento de un acuerdo no podrá ser utilizado como fundamento para una condena o para la
agravación de la pena."

La condena se apoya solo en la prueba de la infracción; ni haber conciliado ni haber incumplido cuentan. -/
def condenaTrasConciliar (_participo _incumplio existenciaProbada responsabilidadProbada : Bool) : Bool :=
  pruebaSuficienteParaCondenar false existenciaProbada responsabilidadProbada

/-- Incumplir el acuerdo no cambia el resultado del juicio. -/
theorem incumplir_no_condena (p i e r : Bool) :
    condenaTrasConciliar p i e r = condenaTrasConciliar false false e r := rfl

end LeyesEcuador.COIP
