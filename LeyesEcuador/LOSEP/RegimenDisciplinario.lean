import LeyesEcuador.Basico

/-!
# Régimen disciplinario, evaluación y plazos para reclamar (LOSEP, Arts. 23, 42, 43, 45 a 49, 77, 78, 80 y 90 a 92)

Autor: Daniel Sánchez

Clases de faltas y sanciones, tope de la multa, destino de las multas,
causales de destitución, efectos de la evaluación del desempeño y plazos de
caducidad y prescripción. Los términos se cuentan en días hábiles y el
modelo los recibe ya contados (I-903).

El Art. 48, literal m, pide dos calificaciones de insuficiente seguidas para
destituir; el Art. 80 destituye con una. El modelo calcula las dos reglas,
prueba que no coinciden y aplica la menos rigurosa (I-910).
-/

namespace LeyesEcuador.LOSEP

/-! ## Arts. 42 y 43: faltas y sanciones -/

/-- Art. 42: "las faltas se clasifican en leves y graves." -/
inductive Falta where
  | leve
  | grave
  deriving Repr, DecidableEq

/-- Art. 43: "Las sanciones disciplinarias por orden de gravedad son las
siguientes", de la amonestación verbal a la destitución. -/
inductive Sancion where
  | amonestacionVerbal
  | amonestacionEscrita
  | pecuniaria
  | suspension
  | destitucion
  deriving Repr, DecidableEq

/-- Lugar de cada sanción en el orden de gravedad del Art. 43. -/
def gravedad : Sancion → Nat
  | .amonestacionVerbal => 0
  | .amonestacionEscrita => 1
  | .pecuniaria => 2
  | .suspension => 3
  | .destitucion => 4

/-- Art. 42: "Las faltas leves darán lugar a la imposición de sanciones de
amonestación verbal, amonestación escrita o sanción pecuniaria
administrativa o multa." Y: "Las faltas graves darán lugar a la imposición de
sanciones de suspensión o destitución, previo el correspondiente sumario
administrativo." Aplica solo el Art. 42; el Art. 43 agrega para la multa la reincidencia
(`correspondeMulta`, I-916). -/
def sancionAdmisible (f : Falta) (s : Sancion) (huboSumario : Bool) : Bool :=
  match f with
  | .leve => decide (gravedad s ≤ 2)
  | .grave => decide (3 ≤ gravedad s) && huboSumario

/-- Toda sanción por falta grave es más severa que cualquiera por falta leve. -/
theorem grave_mas_severa (s t : Sancion) (b c : Bool)
    (hl : sancionAdmisible .leve s b = true) (hg : sancionAdmisible .grave t c = true) :
    gravedad s < gravedad t := by
  simp only [sancionAdmisible, Bool.and_eq_true, decide_eq_true_eq] at hl hg
  omega

/-- Sin sumario no hay suspensión ni destitución. -/
theorem sin_sumario_no_hay_grave (s : Sancion) : sancionAdmisible .grave s false = false := by
  simp [sancionAdmisible]

/-- Art. 42: "La reincidencia del cometimiento de faltas leves se considerará
falta grave." El Art. 85 del Reglamento General precisa que es la reincidencia en faltas
que ya recibieron una multa dentro de un año calendario (I-916). -/
def claseDeLaFalta (esGraveEnSi : Bool) (multasEnElAnio : Nat) : Falta :=
  if esGraveEnSi || 0 < multasEnElAnio then .grave else .leve

/-- Art. 43: "La amonestación escrita se impondrá cuando la servidora o
servidor haya recibido, durante un mismo mes calendario, dos o más
amonestaciones verbales." -/
def correspondeAmonestacionEscrita (verbalesEnElMes : Nat) : Bool :=
  decide (2 ≤ verbalesEnElMes)

/-- Art. 43: "La sanción pecuniaria administrativa o multa no excederá el
monto del diez por ciento de la remuneración, y se impondrá por reincidencia en
faltas leves en el cumplimiento de sus deberes." Tope de la multa. -/
def multaMaxima (remuneracion : Centavos) : Centavos := porcentaje 10 remuneracion

/-- Art. 43: la multa supone al menos una falta leve anterior (I-916). -/
def correspondeMulta (faltasLevesAnteriores : Nat) : Bool := decide (1 ≤ faltasLevesAnteriores)

/-- Quien reincide sin multas en el año puede recibir una; la falta leve siguiente ya es grave. -/
example : correspondeMulta 1 = true ∧ claseDeLaFalta false 0 = .leve ∧
    claseDeLaFalta false 1 = .grave := by decide

def multaValida (multa remuneracion : Centavos) : Bool :=
  decide (multa ≤ multaMaxima remuneracion)

/-- Una multa válida deja al menos el noventa por ciento de la
remuneración. -/
theorem multa_deja_noventa (m r : Centavos) (h : multaValida m r = true) :
    r * 90 / 100 ≤ r - m := by
  have h' : m ≤ r * 10 / 100 := of_decide_eq_true h
  simp only [Centavos] at h' ⊢
  omega

example : multaMaxima (usd 1200) = usd 120 := by decide

/-! ## Artículo innumerado después del Art. 43: destino de las multas -/

/-- `innumerado-tras-43-1` Art. 43, artículo innumerado siguiente: "El cien por ciento de la
sanción pecuniaria administrativa o multa que se imponga a una o un servidor
público de una institución será transferido al correspondiente comité de
servidoras y servidores públicos, monto del cual el cincuenta por ciento será
destinado para fines de capacitación de los mismos. El otro cincuenta por
ciento cubrirá los gastos de la organización." Parte para capacitación y
parte para gastos. Si la multa tiene un centavo impar, va a gastos (I-01). -/
def destinoDeLaMulta (multa : Centavos) : Centavos × Centavos :=
  (porcentaje 50 multa, multa - porcentaje 50 multa)

/-- El comité recibe toda la multa: las dos partes suman lo impuesto. -/
theorem destino_suma_la_multa (m : Centavos) :
    (destinoDeLaMulta m).1 + (destinoDeLaMulta m).2 = m := by
  simp only [destinoDeLaMulta, porcentaje, Centavos]
  omega

/-! ## Arts. 45 y 46: renuncia y acción contencioso administrativa -/

/-- Art. 45: si la servidora renuncia durante el sumario, este "no se
suspenderá y continuará aún en ausencia de la servidora o servidor." -/
def sumarioContinua (_renuncio : Bool) : Bool := true

/-- Art. 46: si la sentencia ordena pagar remuneraciones, se establecerán
"los valores que dejó de recibir con los correspondientes intereses, valores
a los cuales deberá imputarse y descontarse los valores percibidos durante el
tiempo que hubiere prestado servicios en otra institución de la
administración pública durante dicho periodo." -/
def pagoPorRestitucion (dejoDeRecibir intereses percibidoEnOtraInstitucion : Centavos) :
    Centavos :=
  dejoDeRecibir + intereses - percibidoEnOtraInstitucion

/-- Art. 46: "El pago se efectuará dentro de un término no mayor de sesenta
días contado a partir de la fecha en que se ejecutorió el correspondiente
auto de pago." -/
def pagoEnTermino (diasDesdeElAutoDePago : Nat) : Bool := decide (diasDesdeElAutoDePago ≤ 60)

/-- Lo cobrado en otra institución nunca hace que el servidor deba dinero. -/
theorem restitucion_no_negativa (d i p : Centavos) :
    pagoPorRestitucion d i p ≤ d + i := Nat.sub_le _ _

/-- Art. 23, literal h: derecho a ser restituido "dentro del término de cinco
días posteriores a la ejecutoria de la sentencia o resolución". -/
def restitucionEnTermino (diasDesdeLaEjecutoria : Nat) : Bool :=
  decide (diasDesdeLaEjecutoria ≤ 5)

/-- Art. 23, literal d: el derecho a volver tras el servicio cívico militar
"podrá ejercitarse hasta treinta días después de haber sido licenciados de las
Fuerzas Armadas". -/
def restitucionTrasServicioMilitar (diasDesdeElLicenciamiento : Nat) : Bool :=
  decide (diasDesdeElLicenciamiento ≤ 30)

/-- Art. 23, literal p: derecho a "Mantener a sus hijos e hijas, hasta los
cinco (5) años, en un centro de cuidado infantil pagado y elegido por la
entidad pública". Años cumplidos del hijo (I-901). -/
def derechoACuidadoInfantil (edadDelHijo : Nat) : Bool := decide (edadDelHijo ≤ 5)

/-! ## Arts. 47 a 49: cesación y destitución -/

/-- Art. 47: casos de cesación definitiva. -/
inductive CausaDeCesacion where
  | renuncia
  | incapacidadAbsoluta
  | supresion
  | perdidaDeCiudadania
  | remocion
  | destitucion
  | revocatoria
  | ingresoSinConcurso
  | retiroVoluntario
  | jubilacion
  | compraDeRenuncia
  | muerte
  | otra
  deriving Repr, DecidableEq

/-- Art. 47, literal e: "La remoción no constituye sanción". De las causas de
cesación, solo la destitución es una sanción disciplinaria (Art. 43). -/
def esSancion : CausaDeCesacion → Bool
  | .destitucion => true
  | _ => false

theorem remocion_no_es_sancion : esSancion .remocion = false := rfl

/-- Hechos que el Art. 48 cuenta para destituir. -/
structure HechosDeDestitucion where
  /-- Días laborables consecutivos de abandono injustificado. -/
  diasDeAbandono : Nat
  /-- Suspensiones sin goce de remuneración en el último año. -/
  suspensionesEnElAnio : Nat
  /-- Calificaciones de insuficiente seguidas en la evaluación. -/
  insuficientesSeguidos : Nat
  /-- Cualquier otra causal del Art. 48, ya calificada. -/
  otraCausal : Bool
  deriving Repr, DecidableEq

/-- Art. 48, literal b: "Abandono injustificado del trabajo por tres o más
días laborables consecutivos". Literal h: "Incurrir durante el lapso de un
año, en más de dos infracciones que impliquen sanción disciplinaria de
suspensión, sin goce de remuneración". Literal m: "Haber obtenido la
calificación de insuficiente en el proceso de evaluación del desempeño, por
segunda vez consecutiva". -/
def causalDeDestitucion (h : HechosDeDestitucion) : Bool :=
  decide (3 ≤ h.diasDeAbandono) || decide (2 < h.suspensionesEnElAnio) ||
    decide (2 ≤ h.insuficientesSeguidos) || h.otraCausal

/-- Dos días de abandono no bastan; tres sí. -/
example : causalDeDestitucion ⟨2, 0, 0, false⟩ = false := by decide
example : causalDeDestitucion ⟨3, 0, 0, false⟩ = true := by decide
/-- Dos suspensiones en el año no bastan; la tercera sí. -/
example : causalDeDestitucion ⟨0, 2, 0, false⟩ = false := by decide
example : causalDeDestitucion ⟨0, 3, 0, false⟩ = true := by decide

/-- Art. 49: quien fue destituido "por asuntos relacionados con una indebida
administración, manejo, custodia o depósito de recursos públicos, bienes
públicos o por delitos relacionados con estos asuntos, quedará inhabilitado
para el desempeño de un puesto público." -/
def inhabilitadoPorDestitucion (destituidoTrasSumario porRecursosPublicos : Bool) : Bool :=
  destituidoTrasSumario && porRecursosPublicos

/-! ## Arts. 77, 78 y 80: evaluación del desempeño -/

/-- Art. 78: "El resultado de la evaluación del desempeño se sujetará a la
siguiente escala de calificaciones". -/
inductive Calificacion where
  | excelente
  | muyBueno
  | satisfactorio
  | regular
  | insuficiente
  deriving Repr, DecidableEq

/-- Art. 78: "Los resultados de la evaluación serán notificados a la
servidora o servidor evaluado, en un plazo de ocho días". La autoridad
resuelve la reconsideración "en un plazo máximo de ocho días". -/
def notificacionEnPlazo (dias : Nat) : Bool := decide (dias ≤ 8)

/-- Art. 78: la recalificación la hace "un tribunal integrado por tres
servidores incluidos en la escala del nivel jerárquico superior que no hayan
intervenido en la calificación inicial." -/
def tribunalDeRecalificacionValido (miembros : List Bool) : Bool :=
  miembros.length == 3 && miembros.all (· == false)

/-- Qué sigue a una evaluación. -/
inductive EfectoDeLaEvaluacion where
  /-- Se considera para ascensos y estímulos. -/
  | considerarParaAscenso
  /-- Nueva evaluación en tres meses. -/
  | reevaluarEnTresMeses
  /-- Sumario para destituir. -/
  | destituir
  deriving Repr, DecidableEq

/-- Art. 80: "La servidora o servidor que obtuviere la calificación de
insuficiente, será destituido de su puesto, previo el respectivo sumario
administrativo". Quien obtiene regular "será nuevamente evaluado en el plazo
de tres meses y si nuevamente mereciere la calificación de regular, dará
lugar a que sea destituido". Y quien obtiene excelente, muy bueno o
satisfactorio "será considerado para los ascensos, promociones o
reconocimientos". -/
def efectoDeLaEvaluacion (c : Calificacion) (regularAnterior : Bool) : EfectoDeLaEvaluacion :=
  match c with
  | .insuficiente => .destituir
  | .regular => if regularAnterior then .destituir else .reevaluarEnTresMeses
  | _ => .considerarParaAscenso

/-- Art. 77: "Las evaluaciones a las y los servidores públicos se realizarán
una vez al año, a excepción de las y los servidores que hubieren obtenido la
calificación de regular". Meses hasta la siguiente evaluación. -/
def mesesHastaLaSiguienteEvaluacion (c : Calificacion) : Nat :=
  if c == .regular then 3 else 12

/-- Una sola calificación de insuficiente lleva a la destitución según el
Art. 80, pero no es causal del Art. 48, literal m, que pide dos seguidas
(I-910). -/
theorem insuficiente_art80_vs_art48 (b : Bool) :
    efectoDeLaEvaluacion .insuficiente b = .destituir ∧
      causalDeDestitucion ⟨0, 0, 1, false⟩ = false := ⟨rfl, rfl⟩

/-- Con dos calificaciones de insuficiente las dos reglas coinciden. -/
theorem dos_insuficientes_coinciden (b : Bool) :
    efectoDeLaEvaluacion .insuficiente b = .destituir ∧
      causalDeDestitucion ⟨0, 0, 2, false⟩ = true := ⟨rfl, rfl⟩

/-- La regla que se aplica es la menos rigurosa, la del Art. 48, literal m: la
calificación de insuficiente destituye solo por segunda vez consecutiva. Lo manda
el Art. 76, numeral 5, de la Constitución cuando dos normas sancionan distinto un
mismo hecho (I-910). -/
def destitucionPorInsuficiente (insuficientesSeguidos : Nat) : Bool :=
  causalDeDestitucion ⟨0, 0, insuficientesSeguidos, false⟩

/-- Una sola calificación de insuficiente no destituye; dos seguidas sí. -/
theorem insuficiente_una_vez_no_destituye :
    destitucionPorInsuficiente 1 = false ∧ destitucionPorInsuficiente 2 = true :=
  ⟨rfl, rfl⟩

/-- La regla aplicada nunca destituye cuando el Art. 80 no lo haría: con
alguna calificación de insuficiente, el Art. 80 ya destituye. -/
theorem aplicada_no_mas_rigurosa (n : Nat) (h : destitucionPorInsuficiente n = true) :
    1 ≤ n := by
  match n, h with
  | n + 1, _ => omega

/-! ## Arts. 90 a 92: plazos para reclamar y sancionar -/

/-- Art. 90: la servidora o servidor puede demandar "en el término de noventa
días contados desde la notificación del acto administrativo." -/
def demandaEnTermino (diasDesdeLaNotificacion : Nat) : Bool :=
  decide (diasDesdeLaNotificacion ≤ 90)

/-- Art. 91: los derechos a demandar "caducarán en el término de noventa días,
contados desde la fecha en que pudieron hacerse efectivos, salvo que
tuvieren otro término especial para el efecto." -/
def derechoCaducado (diasDesdeQuePudoHacerseEfectivo : Nat) (terminoEspecial : Option Nat) :
    Bool :=
  decide (terminoEspecial.getD 90 < diasDesdeQuePudoHacerseEfectivo)

/-- Art. 92: "Igualmente prescribirán en el término de noventa días las
acciones de la autoridad para imponer las sanciones disciplinarias que
contempla esta Ley y las sanciones impuestas en cada caso, término que
correrá desde la fecha en que la autoridad tuvo conocimiento de la infracción
o desde que se impuso la sanción." -/
def accionDisciplinariaPrescrita (diasDesdeElConocimiento : Nat) : Bool :=
  decide (90 < diasDesdeElConocimiento)

/-- El servidor y la autoridad tienen el mismo término: lo que no ha
caducado para uno no ha prescrito para la otra. -/
theorem mismo_termino_para_ambos (d : Nat) :
    derechoCaducado d none = accionDisciplinariaPrescrita d ∧
      demandaEnTermino d = !accionDisciplinariaPrescrita d := by
  simp only [derechoCaducado, Option.getD_none, accionDisciplinariaPrescrita,
    demandaEnTermino]
  constructor
  · trivial
  · by_cases h : d ≤ 90 <;> simp [h] <;> omega

example : demandaEnTermino 90 = true := by decide
example : demandaEnTermino 91 = false := by decide

end LeyesEcuador.LOSEP
