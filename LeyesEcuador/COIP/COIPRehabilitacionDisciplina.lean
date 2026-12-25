import LeyesEcuador.COIP.COIPExpeditosRecursos

/-!
# Traslados, trabajo, régimen disciplinario y repatriación (COIP, Arts. 668.2 a 730)

Autor: Daniel Sánchez

La impugnación del traslado (Art. 668.2), el Directorio del Organismo Técnico (Art. 675), el reparto
de la remuneración de la persona privada de libertad (Art. 703), las faltas y sanciones disciplinarias
con su procedimiento (Arts. 725.1 a 725.6) y las condiciones del traslado de personas extranjeras a su
país (Arts. 729 y 730).
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 668.2 y 670: impugnación del traslado e incidentes -/

/-- Art. 668.2: las causas para revisar un traslado. -/
inductive CausaRevisionTraslado where
  /-- Art. 668.2, numeral 1: "Condición de embarazo, puerperio o lactancia de la persona privada de
  libertad, por un tiempo de doce meses contados desde el nacimiento del hijo o hija, cuando el
  centro de privación de libertad no cuente con condiciones adecuadas". `none` durante el embarazo.
  Doce meses son un año de 365 días (Código Civil, Art. 33); los meses de 30 días de I-501 son solo
  para las penas. -/
  | maternidad (diasDesdeElNacimiento : Option Nat) (centroAdecuado : Bool)
  /-- Art. 668.2, numeral 2: "Padecimiento de enfermedad catastrófica, rara o huérfana, que implique
  peligro para su vida o incapacidad permanente". -/
  | enfermedadCatastrofica (peligroOIncapacidad : Bool)
  /-- Art. 668.2, numeral 3: "Necesidad de tratamiento psiquiátrico, previa evaluación de un perito,
  siempre y cuando no se pueda brindar la atención dentro del centro." -/
  | tratamientoPsiquiatrico (evaluadoPorPerito atencionEnElCentro : Bool)
  deriving Repr, DecidableEq

def CausaRevisionTraslado.procede : CausaRevisionTraslado → Bool
  | .maternidad none adecuado => !adecuado
  | .maternidad (some d) adecuado => decide (d ≤ anios 1) && !adecuado
  | .enfermedadCatastrofica grave => grave
  | .tratamientoPsiquiatrico perito atencion => perito && !atencion

/-- Art. 668.2: se puede impugnar el traslado "en el término de diez días contados a partir de la
ejecución del traslado, ante el juez de garantías penitenciarias del lugar al que ha sido trasladado".

Art. 668.2: "Las personas privadas de libertad procesadas no podrán impugnar los traslados por
acercamiento familiar." -/
def impugnacionDelTrasladoProcede (diasHabiles : Nat) (causa : CausaRevisionTraslado)
    (procesada porAcercamientoFamiliar : Bool) : Bool :=
  decide (diasHabiles ≤ 10) && causa.procede && !(procesada && porAcercamientoFamiliar)

example : impugnacionDelTrasladoProcede 10 (.maternidad (some 365) false) false false = true ∧
    impugnacionDelTrasladoProcede 10 (.maternidad (some 366) false) false false = false ∧
    impugnacionDelTrasladoProcede 10 (.maternidad none true) false false = false := by decide

/-- Art. 670: cuando la reparación integral involucra a instituciones públicas "se ordenará su
cumplimiento en un plazo de 30 días y se remitirá el expediente a la Fiscalía para su
investigación." -/
def plazoReparacionInstitucionPublica : Nat := 30

/-! ## Art. 675: Directorio del Organismo Técnico -/

/-- Quienes integran el Directorio con voz y voto. -/
structure Directorio where
  /-- Art. 675, numeral 1: la máxima autoridad del Organismo Técnico, "que lo presidirá y tendrá voto
  dirimente". -/
  presidencia : Nat := 1
  /-- Art. 675, numerales 2 a 7: derechos humanos, salud, trabajo, educación, inclusión y seguridad. -/
  rectorias : Nat := 6
  /-- Art. 675, numeral 8: "Una o un profesional experto en rehabilitación social".

  Los numerales 9 y 10 agregan a quien conoce de adolescentes infractores y de gestión y seguridad
  penitenciaria. -/
  profesionales : Nat := 3
  deriving Repr, DecidableEq

def Directorio.votos (d : Directorio) : Nat := d.presidencia + d.rectorias + d.profesionales

/-- Son diez votos, un número par: por eso puede haber empate y hace falta el voto dirimente. -/
theorem directorio_puede_empatar : ({} : Directorio).votos = 10 ∧ 5 + 5 = ({} : Directorio).votos := by
  decide

/-- Una decisión se adopta con más votos a favor que en contra; en el empate decide la presidencia
(I-534). -/
def decisionDelDirectorio (aFavor enContra : Nat) (presidenciaAFavor : Bool) : Bool :=
  decide (enContra < aFavor) || (decide (aFavor = enContra) && presidenciaAFavor)

example : decisionDelDirectorio 5 5 true = true ∧ decisionDelDirectorio 5 5 false = false ∧
    decisionDelDirectorio 4 6 true = false := by decide

/-- Art. 675: "El Directorio establecerá metas periódicas y se reunirá, al menos, una vez cada
trimestre, sin perjuicio de sesionar de manera extraordinaria cuando la situación lo amerite."
Sesiones de cada uno de los cuatro trimestres del año. -/
def calendarioDelDirectorioCumplido (sesiones : Fin 4 → Nat) : Bool :=
  (List.finRange 4).all (fun t => decide (1 ≤ sesiones t))

/-- Reunirse cuatro veces en un mismo trimestre no cumple la regla. -/
example : calendarioDelDirectorioCumplido (fun t => if t = 0 then 4 else 0) = false := by decide

/-! ## Arts. 679, 703, 707 y 711: ingreso, trabajo y apoyo -/

/-- Art. 679: "En la aprehensión por flagrancia deberán registrarse los hechos y circunstancias que la
motivaron. La privación de libertad, en este caso, no excederá de veinticuatro horas."

Art. 679: "Una persona detenida solo podrá ingresar en un centro de privación de libertad con orden
de autoridad competente." -/
def ingresoValido (ordenDeAutoridad flagrancia : Bool) (horas : Nat) : Bool :=
  ordenDeAutoridad || (flagrancia && detencionValida horas)

/-- Sin orden, el ingreso por flagrancia vale lo mismo que la detención sin fórmula de juicio del
Art. 77, numeral 1, de la Constitución. -/
theorem ingreso_flagrante_como_art77 (h : Nat) :
    ingresoValido false true h = Constitucion.detencionFlagranteValida h := by
  simp [ingresoValido, detencion_como_art77]

/-- Reparto de la remuneración de la persona privada de libertad, en centavos. -/
structure RepartoRemuneracion where
  reparacion : Nat
  familia : Nat
  consumo : Nat
  fondoPropio : Nat
  deriving Repr, DecidableEq

/-- Art. 703: descontados los aportes a la seguridad social, la retribución se distribuye así: "diez
por ciento para indemnizar los daños y perjuicios causados por la infracción conforme disponga la
sentencia; treinta y cinco por ciento para la prestación de alimentos y atender las necesidades de
sus familiares; veinticinco por ciento para adquirir objetos de consumo y uso personal; y, el último
treinta por ciento para formar un fondo propio que se entregará a su salida."

Los centavos que no se dividen quedan en el fondo propio (I-530). -/
def repartoRemuneracion (salario aporteSeguridadSocial : Nat) : RepartoRemuneracion :=
  let neto := salario - aporteSeguridadSocial
  let r := porcentaje 10 neto
  let f := porcentaje 35 neto
  let c := porcentaje 25 neto
  ⟨r, f, c, neto - r - f - c⟩

/-- El reparto entrega todo el salario neto y el fondo propio nunca recibe menos del 30 %. -/
theorem reparto_remuneracion_completo (s a : Nat) :
    let p := repartoRemuneracion s a
    p.reparacion + p.familia + p.consumo + p.fondoPropio = s - a ∧
      30 * (s - a) ≤ 100 * p.fondoPropio := by
  simp only [repartoRemuneracion, porcentaje]; omega

/-- Con US$ 482 de salario y el 9,45 % de aporte personal (US$ 45,54). -/
example : repartoRemuneracion 48200 4554 = ⟨4364, 15276, 10911, 13095⟩ := by decide

/-- Art. 707: "Durante el año siguiente a su libertad, se prestará el apoyo necesario a la persona
liberada para su reincorporación a la sociedad, su reinserción laboral y la prevención de la
reincidencia."

Art. 711: los informes sobre el progreso de la persona privada de libertad "se presentarán cada seis
meses a la autoridad competente del centro." -/
def recibeApoyoPostpenitenciario (diasDesdeLaLibertad : Nat) : Bool :=
  decide (diasDesdeLaLibertad ≤ anios 1)

/-- Cada año completo da dos informes; del resto cuentan los semestres completos. -/
def informesDeProgreso (diasDePena : Nat) : Nat :=
  2 * (diasDePena / anios 1) + diasDePena % anios 1 / meses 6

/-- En una pena de tres años hay seis informes de progreso. -/
example : informesDeProgreso (anios 3) = 6 := by decide
example : informesDeProgreso (anios 40) = 80 := by decide

/-! ## Arts. 725.1 a 725.6: régimen disciplinario -/

inductive FaltaDisciplinaria where
  | leve
  | grave
  | gravisima
  deriving Repr, DecidableEq

inductive SancionDisciplinaria where
  | amonestacionEscrita
  | restriccionComunicaciones
  | restriccionVisitaFamiliar
  | restriccionVisitaIntima
  | trabajoComunitario
  | maximaSeguridad
  deriving Repr, DecidableEq

/-- Art. 725.1, numeral 1: la amonestación: "Esta sanción se aplica a las faltas leves."

Art. 725.1, numeral 2: la restricción de comunicaciones: "Esta sanción corresponde al cometimiento de
faltas leves."

Art. 725.1, numerales 3 y 4: la de visitas: "Esta sanción corresponde al cometimiento de faltas
graves."

Art. 725.1, numeral 5: "La sanción de trabajo comunitario se impondrá como sanción adicional frente al
cometimiento de faltas graves y de faltas gravísimas."

Art. 725.1, numeral 6: la máxima seguridad: "Esta sanción corresponde al cometimiento de las faltas
gravísimas." -/
def sancionesAplicables : FaltaDisciplinaria → List SancionDisciplinaria
  | .leve => [.amonestacionEscrita, .restriccionComunicaciones]
  | .grave => [.restriccionVisitaFamiliar, .restriccionVisitaIntima, .trabajoComunitario]
  | .gravisima => [.maximaSeguridad, .trabajoComunitario]

/-- Una falta leve nunca recibe una sanción de las faltas más serias. -/
theorem sanciones_leves_separadas (s : SancionDisciplinaria)
    (h : s ∈ sancionesAplicables .leve) :
    s ∉ sancionesAplicables .grave ∧ s ∉ sancionesAplicables .gravisima := by
  cases s <;> revert h <;> decide

/-- Art. 725.1: "El cometimiento de una nueva falta leve dentro de los ciento ochenta (180) días
posteriores al cometimiento de la primera falta leve, dará lugar a la sanción de restricción del
número y tiempo de la visita familiar y social, conforme al reglamento."

Art. 725.1: "El cometimiento de una nueva falta grave durante los ciento ochenta (180) días
posteriores al cometimiento de la primera falta grave, dará lugar a la sanción de sometimiento al
régimen de máxima seguridad y o máxima especial".

Falta que decide la sanción principal, según los días desde la primera falta de la misma clase. -/
def faltaParaSancionar (f : FaltaDisciplinaria) (diasDesdeLaPrimera : Option Nat) :
    FaltaDisciplinaria :=
  match f, diasDesdeLaPrimera with
  | .leve, some d => if d ≤ 180 then .grave else .leve
  | .grave, some d => if d ≤ 180 then .gravisima else .grave
  | f, _ => f

example : (sancionesAplicables (faltaParaSancionar .leve (some 180))).head? =
      some .restriccionVisitaFamiliar ∧
    (sancionesAplicables (faltaParaSancionar .grave (some 90))).head? = some .maximaSeguridad ∧
    faltaParaSancionar .leve (some 181) = .leve := by decide

/-- Art. 725.1, numeral 2: la prohibición de comunicaciones rige "por el plazo de treinta (30) días
contados a partir de la fecha de la resolución impuesta." La comunicación con la defensa queda fuera.

Art. 725.1, numeral 4: la visita íntima se restringe "durante el mes subsiguiente al de la resolución
impuesta."

Art. 725.1, numeral 6: la reubicación en máxima seguridad dura "hasta por un año, contados a partir de
la fecha de la resolución impuesta."

Duración máxima en días; `none` para las sanciones sin duración en el artículo. -/
def duracionSancion : SancionDisciplinaria → Option Nat
  | .restriccionComunicaciones => some 30
  | .restriccionVisitaFamiliar => some (meses 1)
  | .restriccionVisitaIntima => some (meses 1)
  | .maximaSeguridad => some (anios 1)
  | .amonestacionEscrita => none
  | .trabajoComunitario => none

/-- Art. 725.1, numeral 2: "Se exceptúa de esta sanción las comunicaciones con los defensores públicos
o privados." -/
def comunicacionPermitida (diasDesdeLaResolucion : Nat) (conLaDefensa : Bool) : Bool :=
  conLaDefensa || decide (30 < diasDesdeLaResolucion)

/-- Art. 725.2: "La potestad sancionadora prescribirá en treinta (30) días, término que correrá desde
la fecha en que la autoridad tuvo conocimiento de la falta disciplinaria." Días hábiles, porque el
artículo dice "término" (I-531). -/
def potestadSancionadoraPrescrita (diasHabiles : Nat) : Bool := decide (30 < diasHabiles)

/-- Art. 725.4, numeral 1: "Una vez conocido el hecho, en el término no mayor a setenta y dos horas, la
máxima autoridad del centro dictará auto inicial".

Art. 725.4, numeral 1: el secretario notifica "dentro de las siguientes veinte y cuatro horas".

Art. 725.5: la sanción se notifica "en el término de 24 horas siguientes de impuesta la sanción. La
falta de notificación acarreará la cesación de funciones de la máxima autoridad."

Art. 725.6: la resolución se impugna ante el juez de garantías penitenciarias "en el término de tres
días contados desde que se emitió la decisión." -/
def horasAutoInicial : Nat := 72

def horasNotificarAutoInicial : Nat := 24

def horasNotificarSancion : Nat := 24

def terminoImpugnarSancion : Nat := 3

/-- La autoridad cesa en funciones si no notifica la sanción en veinticuatro horas. -/
def autoridadCesa (horasHastaNotificar : Option Nat) : Bool :=
  match horasHastaNotificar with
  | some h => decide (horasNotificarSancion < h)
  | none => true

/-- El término para impugnar corre desde la decisión y no desde la notificación: aun notificada en la
última hora permitida, a la persona sancionada le quedan dos días de los tres. -/
theorem dias_utiles_para_impugnar :
    terminoImpugnarSancion * 24 - horasNotificarSancion = 2 * 24 := by decide

/-! ## Arts. 729 y 730: traslado de personas extranjeras a su país -/

/-- Las condiciones del traslado que cita el Art. 729. -/
structure PedidoRepatriacion where
  sentenciaFirme : Bool
  /-- Art. 729, numeral 2: "Ser nacional del Estado en el que cumplirá la pena." -/
  nacionalDelEstadoReceptor : Bool
  penaPendienteDias : Nat
  /-- Art. 729, numeral 4: los actos "deben constituir una infracción penal en ambos Estados." -/
  dobleIncriminacion : Bool
  voluntadDeLaPersona : Bool
  aprobacionDeLosEstados : Bool
  deriving Repr, DecidableEq

/-- Art. 729, numeral 3: "Que la duración de la pena, que el ciudadano condenado debe cumplir, sea de
por lo menos seis meses, al día de la recepción de la petición." -/
def repatriacionProcede (p : PedidoRepatriacion) : Bool :=
  p.sentenciaFirme && p.nacionalDelEstadoReceptor && decide (meses 6 ≤ p.penaPendienteDias) &&
    p.dobleIncriminacion && p.voluntadDeLaPersona && p.aprobacionDeLosEstados

/-- Con ciento setenta y nueve días por cumplir ya no hay traslado, aunque todo lo demás esté. -/
example : repatriacionProcede ⟨true, true, 180, true, true, true⟩ = true ∧
    repatriacionProcede ⟨true, true, 179, true, true, true⟩ = false := by decide

/-- Art. 730: el Organismo Técnico puede pedir la reducción o exoneración de la multa "cuando se haya
demostrado la imposibilidad de pago, o cuando exista grave conmoción interna originada en el ámbito
de seguridad, o cuando sea conveniente continuar con el proceso de repatriación."

Art. 730: sobre el pago de la reparación, "El juez de garantías penales atenderá esta petición en el
plazo máximo de diez (10) dias." -/
def exoneracionDeMultaSolicitable (informeTecnico imposibilidadDePago conmocionInterna
    convenienciaDeRepatriar : Bool) : Bool :=
  informeTecnico && (imposibilidadDePago || conmocionInterna || convenienciaDeRepatriar)

def plazoConsultaReparacion : Nat := 10

end LeyesEcuador.COIP
