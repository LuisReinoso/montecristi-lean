import LeyesEcuador.LOGJCC.NormasComunes

/-!
# Acción por incumplimiento (LOGJCC, Arts. 52 a 54, 56 y 57)

Autor: Daniel Sánchez

Cuándo procede la acción por incumplimiento, contra quién, cuándo se configura el
incumplimiento tras el reclamo previo, sus causales de inadmisión y los términos del trámite en
la Corte Constitucional. El requisito de la obligación clara, expresa y exigible se prueba igual
al del Art. 93 de la Constitución (`procedeIncumplimiento` en `Garantias.lean`).
-/

namespace LeyesEcuador.LOGJCC

/-! ## Art. 52: objeto -/

/-- Lo que se pide cumplir. La Constitución nombra normas y decisiones de organismos
internacionales; la ley agrega sentencias e informes. -/
inductive FuenteDeLaObligacion where
  | norma
  | sentencia
  | decisionDeOrganismoInternacional
  | informeDeOrganismoInternacional
  deriving Repr, DecidableEq

/-- Art. 52: "Esta acción procederá cuando la norma, sentencia, decisión o informe cuyo
cumplimiento se persigue contengan una obligación de hacer o no hacer, clara, expresa y
exigible." La fuente no cambia el requisito. -/
def obligacionExigiblePorIncumplimiento (_fuente : FuenteDeLaObligacion)
    (clara expresa exigible : Bool) : Bool :=
  clara && expresa && exigible

/-- Es el mismo requisito del Art. 93 de la Constitución. -/
theorem obligacion_como_la_constitucion (f : FuenteDeLaObligacion) (c e x : Bool) :
    obligacionExigiblePorIncumplimiento f c e x = Constitucion.procedeIncumplimiento c e x := rfl

/-! ## Art. 53: legitimación pasiva -/

/-- Contra quién se dirige la acción. -/
inductive ObligadoIncumplimiento where
  | autoridadPublica
  | particular
  deriving Repr, DecidableEq

/-- Art. 53: "La acción por incumplimiento procederá en contra de toda autoridad pública y
contra de personas naturales o jurídicas particulares cuando actúen o deban actuar en ejercicio
de funciones públicas, o presten servicios públicos." Además: "Procederá contra particulares
también en el caso de que las sentencias, decisiones o informes de organismos internacionales
de protección de derechos humanos impongan una obligación a una persona particular determinada
o determinable." -/
def legitimadoPasivoIncumplimiento (o : ObligadoIncumplimiento)
    (funcionesOServiciosPublicos obligadoPorOrganismoInternacional : Bool) : Bool :=
  match o with
  | .autoridadPublica => true
  | .particular => funcionesOServiciosPublicos || obligadoPorOrganismoInternacional

theorem particular_comun_no (o : ObligadoIncumplimiento) (h : o = .particular) :
    legitimadoPasivoIncumplimiento o false false = false := by
  subst h; rfl

/-! ## Art. 54: reclamo previo -/

/-- Art. 54: "Si se mantuviera el incumplimiento o la autoridad pública o persona particular no
contestare el reclamo en el término de cuarenta días, se considerará configurado el
incumplimiento." -/
def diasDelReclamoPrevio : Nat := 40

/-- El incumplimiento queda configurado cuando vence el término sin que se cumpla la obligación;
contestar el reclamo sin cumplir no lo evita (I-1109). -/
def incumplimientoConfigurado (huboReclamo cumplio : Bool) (diasDesdeElReclamo : Nat) : Bool :=
  huboReclamo && !cumplio && !dentroDe diasDelReclamoPrevio diasDesdeElReclamo

/-- Sin reclamo previo nunca hay incumplimiento configurado. -/
theorem sin_reclamo_no_hay_incumplimiento (c : Bool) (d : Nat) :
    incumplimientoConfigurado false c d = false := rfl

/-- Antes de que venza el término, el obligado todavía puede cumplir. -/
theorem antes_del_termino (c : Bool) {d : Nat} (h : d ≤ 40) :
    incumplimientoConfigurado true c d = false := by
  simp [incumplimientoConfigurado, dentroDe, diasDelReclamoPrevio, h]

example : incumplimientoConfigurado true false 41 = true := by decide

/-! ## Art. 56: inadmisión -/

/-- Art. 56: "La acción por incumplimiento no procede en los siguientes casos": numeral 1, "Si
la acción es interpuesta para proteger derechos que puedan ser garantizados mediante otra
garantía jurisdiccional"; numeral 2, "Si se trata de omisiones de mandatos constitucionales";
numeral 3, "Si existe otro mecanismo judicial para lograr el cumplimiento de la norma,
sentencia, decisión o informe, salvo en los casos en los cuales, de no admitirse la acción por
incumplimiento, se provoque un perjuicio grave e inminente para el accionante"; numeral 4, "Si
no se cumplen los requisitos de la demanda." -/
def inadmisibleIncumplimiento (otraGarantia omisionConstitucional otroMecanismo
    perjuicioGraveEInminente demandaIncompleta : Bool) : Bool :=
  otraGarantia || omisionConstitucional || (otroMecanismo && !perjuicioGraveEInminente)
    || demandaIncompleta

/-- La acción procede si hay obligación exigible, legitimado pasivo, incumplimiento
configurado y ninguna causal de inadmisión. -/
def procedeAccionPorIncumplimiento (clara expresa exigible legitimado configurado
    inadmisible : Bool) : Bool :=
  Constitucion.procedeIncumplimiento clara expresa exigible && legitimado && configurado
    && !inadmisible

/-- Otro mecanismo judicial no cierra la acción si sin ella hay un perjuicio grave e inminente. -/
example : inadmisibleIncumplimiento false false true true false = false := rfl

/-! ## Art. 57: trámite en la Corte Constitucional -/

/-- Art. 57: admitida la demanda, "dentro de las veinticuatro horas siguientes, se notificará a
la persona accionada para que cumpla o justifique el incumplimiento en una audiencia que se
realizará en el término de dos días". -/
def diasParaNotificarIncumplimiento : Nat := 1

def diasHastaAudienciaIncumplimiento : Nat := 2

/-- Art. 57: "se podrá abrir el término de prueba por ocho días tras los cuales se dictará
sentencia." Sin hechos que justificar, "el Pleno dictará sentencia en el término de dos días
tras la celebración de la audiencia." -/
def diasParaSentenciaIncumplimiento (hayHechosQueJustificar : Bool) : Nat :=
  if hayHechosQueJustificar then 8 else 2

/-- Días de término, a lo sumo, desde la admisión hasta la sentencia. Las 24 horas cuentan
como un día (I-1101). -/
def diasMaximosIncumplimiento (hayHechosQueJustificar : Bool) : Nat :=
  diasParaNotificarIncumplimiento + diasHastaAudienciaIncumplimiento
    + diasParaSentenciaIncumplimiento hayHechosQueJustificar

/-- Sin prueba, cinco días; con prueba, once. -/
theorem incumplimiento_cinco_u_once :
    diasMaximosIncumplimiento false = 5 ∧ diasMaximosIncumplimiento true = 11 := ⟨rfl, rfl⟩

/-- El trámite completo en la Corte es más corto que el reclamo previo que lo antecede. -/
theorem tramite_mas_corto_que_el_reclamo (h : Bool) :
    diasMaximosIncumplimiento h < diasDelReclamoPrevio := by
  cases h <;> decide

end LeyesEcuador.LOGJCC
