import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.Constitucion.FuncionEjecutiva
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Excusa, recusación, renuncia del defensor y tercerías (COGEP, Arts. 22 a 25, 27, 28, 44 y 48)

Autor: Daniel Sánchez

El parentesco que obliga a la o el juzgador a excusarse, los términos de la excusa y de la
recusación, el límite de dos recusaciones por causa, la multa por recusar para retardar, el plazo
para reemplazar al defensor que renuncia y los términos para proponer una tercería.
-/

namespace LeyesEcuador.COGEP

/-! ## Arts. 22 a 28: excusa y recusación -/

/-- Art. 22, numeral 3: es causa de excusa o recusación "Ser pariente hasta el cuarto grado de
consanguinidad o segundo de afinidad de alguna de las partes". Los grados son `none` cuando no hay
parentesco. -/
def parienteImpedido (consanguinidad afinidad : Option Nat) : Bool :=
  (match consanguinidad with
    | some g => decide (g ≤ 4)
    | none => false)
    || (match afinidad with
    | some g => decide (g ≤ 2)
    | none => false)

/-- El límite de parentesco del Art. 22 es el mismo que el Art. 152, numeral 1, de la Constitución
fija para las y los ministros. -/
theorem mismo_parentesco_que_art152 (c : Constitucion.CandidatoMinistro) :
    parienteImpedido c.consanguinidad c.afinidad = Constitucion.parienteProhibido c := rfl

example : parienteImpedido (some 4) none = true ∧ parienteImpedido (some 5) (some 3) = false :=
  by decide

/-- Art. 23: "La o el juzgador deberá presentar su excusa en el término de 2 días ante la autoridad
competente, cuando se encuentre incurso en alguna de las causas señaladas en el artículo
anterior." -/
def terminoParaExcusarse : Nat := 2

/-- Art. 24: "No se admitirá demanda de recusación contra la o el juzgador que conoce de esta.
Tampoco se admitirá más de dos recusaciones respecto de una misma causa principal, salvo cuando se
hubiere sustituido previamente al juez y haya lugar a una nueva causal de recusación, que no se
trate de retardo injustificado." -/
def recusacionAdmisible (contraQuienConoceLaRecusacion : Bool) (recusacionesPrevias : Nat)
    (juezSustituidoConNuevaCausal porRetardo : Bool) : Bool :=
  !contraQuienConoceLaRecusacion &&
    (decide (recusacionesPrevias < 2) || (juezSustituidoConNuevaCausal && !porRetardo))

/-- La tercera recusación por retardo no se admite nunca. -/
theorem tercera_por_retardo_inadmisible (c s : Bool) (n : Nat) (h : 2 ≤ n) :
    recusacionAdmisible c n s true = false := by
  cases c <;> cases s <;> simp [recusacionAdmisible] <;> omega

/-- Art. 25: "La recusación no suspenderá el progreso de la causa principal." "Una vez citada la
recusación se suspenderá la competencia del juez", "salvo cuando se fundamente en el retardo
injustificado, en cuyo caso sólo se suspenderá la competencia cuando la recusación haya sido
admitida." -/
def competenciaSuspendida (citada porRetardo admitida : Bool) : Bool :=
  citada && (!porRetardo || admitida)

/-- Art. 25: la autoridad debe nombrar a quien subrogue "en el término de veinticuatro horas". -/
def horasParaNombrarSubrogante : Nat := 24

/-- Art. 27: "Presentada la demanda, dentro del término de tres días, la o el juzgador admitirá a
trámite y dará traslado en el mismo término a la o el juez recusado para que la conteste en
audiencia." -/
def terminoParaAdmitirLaRecusacion : Nat := 3

/-- Art. 28: "La audiencia se realizará en el término de cinco días y conforme las reglas previstas
en este Código." -/
def terminoAudienciaDeRecusacion : Nat := 5

/-- Días hábiles, como máximo, desde la demanda de recusación hasta su audiencia (I-616). -/
def maximoHastaLaAudienciaDeRecusacion : Nat :=
  terminoParaAdmitirLaRecusacion + terminoAudienciaDeRecusacion

theorem recusacion_en_ocho_dias : maximoHastaLaAudienciaDeRecusacion = 8 := rfl

/-- Art. 28: "Si la o el juzgador resuelve que la demanda de recusación tuvo por objeto retardar
indebidamente el progreso de la litis, se impondrá la multa de un salario básico unificado del
trabajador en general, en contra de la o el defensor". Multa según el año, si el salario básico de
ese año está fijado. -/
def multaPorRecusacionDilatoria (anio : Nat) (paraRetardar : Bool) : Option Centavos :=
  if paraRetardar then Acuerdos.salarioBasico anio else some 0

example : multaPorRecusacionDilatoria 2026 true = some (usd 482) := by decide

/-! ## Art. 44: renuncia del defensor -/

/-- Art. 44: el mandante "contará con un plazo de quince días para nombrar nuevo procurador o
procuradora. Este cambio no suspende los términos del proceso." -/
def plazoParaNombrarNuevoProcurador : Nat := 15

/-- El nuevo procurador llega a tiempo: plazo de días corridos (Art. 44). -/
def nuevoProcuradorOportuno (comunicacion nombramiento : Nat) : Bool :=
  enPlazo plazoParaNombrarNuevoProcurador comunicacion nombramiento

/-- La renuncia no mueve los términos: un término que vencía sigue venciendo el mismo día, con o
sin renuncia. -/
def terminoTrasLaRenuncia (vencimiento : Nat) (_huboRenuncia : Bool) : Nat := vencimiento

theorem renuncia_no_suspende (v : Nat) (r : Bool) : terminoTrasLaRenuncia v r = v := rfl

/-! ## Art. 48: tercerías -/

/-- Momento procesal de la tercería. -/
inductive ProcesoDeLaTerceria where
  | ordinario
  | sumario
  | ejecucion
  deriving Repr, DecidableEq

/-- Art. 48: "En el caso de los procesos ordinarios, la tercería se propondrá dentro del término
de diez días después de la notificación de la convocatoria a audiencia de juicio." Art. 48: "En el
caso de los procesos sumarios, la tercería se propondrá dentro del término de cinco días antes de
la fecha de realización de la respectiva audiencia." Art. 48: en la ejecución, "esta se propondrá
desde la convocatoria a audiencia de ejecución hasta su realización." Art. 48: "No serán
admisibles las tercerías cuando exista resolución de adjudicación en firme." `referencia` es la
notificación de la convocatoria (ordinario y ejecución) o el día de la audiencia (sumario);
`audiencia` es el día de la audiencia (I-617). -/
def terceriaOportuna (cal : Calendario) (proceso : ProcesoDeLaTerceria)
    (referencia audiencia presentacion : Nat) (adjudicacionEnFirme : Bool) : Bool :=
  !adjudicacionEnFirme &&
    match proceso with
    | .ordinario => enTermino cal 10 referencia presentacion
    | .sumario =>
        decide (presentacion < audiencia) &&
          decide (5 ≤ habilesTranscurridos cal presentacion (audiencia - presentacion))
    | .ejecucion => decide (referencia ≤ presentacion) && decide (presentacion ≤ audiencia)

/-- Audiencia sumaria un lunes (día 14): la tercería cabe hasta el lunes anterior (día 7), que deja
cinco días hábiles por delante; el martes ya es tarde. -/
example : terceriaOportuna (semanaHabil []) .sumario 0 14 7 false = true ∧
    terceriaOportuna (semanaHabil []) .sumario 0 14 8 false = false := by decide

/-- Con adjudicación en firme no cabe tercería alguna. -/
theorem sin_terceria_tras_adjudicacion (cal : Calendario) (p : ProcesoDeLaTerceria)
    (r a d : Nat) : terceriaOportuna cal p r a d true = false := rfl

end LeyesEcuador.COGEP
