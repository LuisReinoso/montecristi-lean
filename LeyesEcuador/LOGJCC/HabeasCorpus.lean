import LeyesEcuador.LOGJCC.NormasComunes
import LeyesEcuador.Constitucion.FuncionJudicial

/-!
# Hábeas corpus (LOGJCC, Arts. 43 a 46)

Autor: Daniel Sánchez

Los derechos que protege el hábeas corpus que tienen un plazo o una condición que se puede
comprobar, los plazos del trámite y las presunciones de privación arbitraria. Cada regla se
compara con la de la Constitución que desarrolla: Arts. 66, 77 y 89 a 90 (`Garantias.lean` y
`FuncionJudicial.lean`).

El referéndum del 21-IV-2024 cambió en el Art. 44 qué juez conoce la acción y la apelación. Los
numerales 2 y 3, citados aquí, son iguales en el texto anterior y en el reformado.
-/

namespace LeyesEcuador.LOGJCC

/-! ## Art. 43: derechos protegidos -/

/-- Art. 43, numeral 8: el derecho "A la inmediata excarcelación de la persona procesada cuando
haya caducado la prisión preventiva por haber transcurrido seis meses en los delitos
sancionados con prisión y de un año en los delitos sancionados con reclusión". Los meses y el
año se cuentan en días como en la Constitución (I-23). -/
def excarcelacionPorCaducidad (c : Constitucion.ClaseDelito) (diasPreso : Nat) : Bool :=
  decide (Constitucion.limitePrisionPreventiva c < diasPreso)

/-- Sin demoras de la persona procesada, la ley y el Art. 77, numeral 9, de la Constitución
dicen lo mismo. -/
theorem caducidad_igual_a_la_constitucion (c : Constitucion.ClaseDelito) (d : Nat) :
    excarcelacionPorCaducidad c d = Constitucion.prisionCaducada c d 0 false := by
  simp [excarcelacionPorCaducidad, Constitucion.prisionCaducada]

/-- La ley es de 2009 y no recoge la suspensión del plazo que el referéndum de 2011 agregó al
Art. 77.9 de la Constitución: con 200 días de prisión, 30 de ellos por demoras del procesado,
la ley ordenaría excarcelar y la Constitución no (I-1106). -/
example : excarcelacionPorCaducidad .prision 200 = true
    ∧ Constitucion.prisionCaducada .prision 200 30 false = false := ⟨rfl, rfl⟩

/-- Con cualquier demora, la ley nunca excarcela más tarde que la Constitución. -/
theorem ley_no_excarcela_despues (c : Constitucion.ClaseDelito) (d demora : Nat)
    (condena : Bool) (h : Constitucion.prisionCaducada c d demora condena = true) :
    excarcelacionPorCaducidad c d = true := by
  simp only [excarcelacionPorCaducidad, Constitucion.prisionCaducada, Bool.and_eq_true,
    decide_eq_true_eq] at *
  omega

/-- La regla que se aplica es la del Art. 77, numeral 9, de la Constitución reformado en 2011,
que prevalece sobre la ley (Arts. 424 y 425): el plazo se suspende por las demoras del procesado
(I-1106). Solo rige antes de la condena (I-271). -/
def excarcelacionAplicable (c : Constitucion.ClaseDelito) (diasPreso demora : Nat)
    (condenaDictada : Bool) : Bool :=
  Constitucion.prisionCaducada c diasPreso demora condenaDictada

/-- Sin demoras ni condena, la regla aplicable es la del Art. 43, numeral 8. -/
theorem aplicable_sin_demoras (c : Constitucion.ClaseDelito) (d : Nat) :
    excarcelacionAplicable c d 0 false = excarcelacionPorCaducidad c d :=
  (caducidad_igual_a_la_constitucion c d).symm

/-- Art. 43, numeral 10: el derecho "A ser puesta a disposición del juez o tribunal competente
inmediatamente y no más tarde de las veinticuatro horas siguientes a su detención." -/
def puestaADisposicionATiempo (horasDesdeLaDetencion : Nat) : Bool :=
  dentroDe 24 horasDesdeLaDetencion

/-- Es el mismo límite de la detención en flagrancia del Art. 77, numeral 1, de la
Constitución. -/
theorem veinticuatro_horas_como_la_constitucion (h : Nat) :
    puestaADisposicionATiempo h = Constitucion.detencionFlagranteValida h := by
  simp [puestaADisposicionATiempo, dentroDe, Constitucion.detencionFlagranteValida]

/-- Art. 43, numeral 6: el derecho "A no ser detenida por deudas, excepto en el caso de
pensiones alimenticias". -/
def detencionPorObligacionProhibida (o : Constitucion.Obligacion) : Bool :=
  o != .pensionAlimenticia

/-- Es la misma regla del Art. 66, numeral 29, letra c, de la Constitución. -/
theorem deudas_como_la_constitucion (o : Constitucion.Obligacion) :
    detencionPorObligacionProhibida o = !Constitucion.prisionPorIncumplimiento o := by
  cases o <;> rfl

/-! ## Art. 44: trámite -/

/-- Art. 44, numeral 2: "Dentro de las veinticuatro horas siguientes a la presentación de la
acción, la jueza o juez dirigirá y realizará la audiencia". -/
def horasHastaAudienciaHC : Nat := 24

/-- Art. 44, numeral 3: "La jueza o juez dictará sentencia en la audiencia y, dentro de las
veinticuatro horas después de finalizada, notificará la resolución por escrito a las partes." -/
def horasParaNotificarHC : Nat := 24

/-- Un hábeas corpus que cumple el Art. 44. -/
def tramiteHabeasEnPlazo (horasHastaAudiencia : Nat) (sentenciaEnAudiencia : Bool)
    (horasHastaNotificar : Nat) : Bool :=
  dentroDe horasHastaAudienciaHC horasHastaAudiencia && sentenciaEnAudiencia
    && dentroDe horasParaNotificarHC horasHastaNotificar

/-- El plazo de la audiencia es el del Art. 89 de la Constitución. -/
theorem audiencia_como_la_constitucion : horasHastaAudienciaHC = Constitucion.horasParaAudiencia :=
  rfl

/-- La ley es más estricta que la Constitución: la Constitución da 24 horas para resolver tras
la audiencia y la ley exige resolver en la audiencia misma. Un trámite que cumple la ley cumple
el Art. 89. -/
theorem ley_cumple_la_constitucion (a n : Nat) (h : tramiteHabeasEnPlazo a true n = true) :
    Constitucion.habeasEnPlazo a 0 = true := by
  simp only [tramiteHabeasEnPlazo, dentroDe, horasHastaAudienciaHC, horasParaNotificarHC,
    Bool.and_true, Bool.and_eq_true] at h
  have ha : a ≤ 24 := of_decide_eq_true h.1
  simp [Constitucion.habeasEnPlazo, Constitucion.horasParaAudiencia,
    Constitucion.horasParaResolver, ha]

/-- El hábeas corpus es tres veces más rápido que la acción de protección hasta la sentencia
escrita: dos días frente a seis (`horasMaximasPrimeraInstancia`). -/
theorem habeas_mas_rapido :
    (horasHastaAudienciaHC + horasParaNotificarHC) * 3 = horasMaximasPrimeraInstancia := rfl

/-! ## Art. 45: reglas de aplicación -/

/-- Lo que consta en la audiencia de hábeas corpus. -/
structure AudienciaHabeas where
  tortura : Bool
  personaPresentada : Bool
  ordenExhibida : Bool
  ordenCumpleRequisitos : Bool
  viciosDeProcedimiento : Bool
  privacionPorParticulares : Bool
  particularJustificaLaPrivacion : Bool
  /-- El juez ya halló ilegítima o arbitraria la privación por otros motivos. -/
  ilegitimaPorOtrosMotivos : Bool
  /-- Por qué está privada de la libertad, si la privación es legal. -/
  titulo : Constitucion.TituloDePrivacion := .medidaCautelar
  /-- El juez halló que la libertad es la medida adecuada para proteger la integridad. -/
  libertadEsLaMedidaAdecuada : Bool := false
  /-- Caso excepcional de una persona condenada, según la sentencia 365-18-JH/21. -/
  casoExcepcional : Bool := false
  deriving Repr

/-- Art. 45, numeral 2: "La privación arbitraria o ilegítima se presumirá en los siguientes
casos" y los enumera: "Cuando la persona no fuere presentada a la audiencia", "Cuando no se
exhiba la orden de privación de libertad", "Cuando la orden de privación de libertad no cumpla
los requisitos legales o constitucionales", "Cuando se hubiere incurrido en vicios de
procedimiento en la privación de libertad" y, si priva un particular, "cuando no se justifique
la privación de libertad". Cada caso basta por sí solo (I-1107). -/
def privacionArbitraria (a : AudienciaHabeas) : Bool :=
  a.ilegitimaPorOtrosMotivos || !a.personaPresentada || !a.ordenExhibida
    || !a.ordenCumpleRequisitos || a.viciosDeProcedimiento
    || (a.privacionPorParticulares && !a.particularJustificaLaPrivacion)

/-- Art. 45, numeral 1: "En caso de verificarse cualquier forma de tortura se dispondrá la
libertad de la víctima". Numeral 2: en caso de privación ilegítima o arbitraria el juez
"dispondrá la inmediata libertad y la reparación integral." Si la privación es legal, la tortura
lleva a la libertad con los criterios de la sentencia 365-18-JH/21 (I-269). -/
def disponeLibertad (a : AudienciaHabeas) : Bool :=
  privacionArbitraria a ||
    (a.tortura &&
      Constitucion.libertadPorTortura a.titulo a.libertadEsLaMedidaAdecuada a.casoExcepcional)

/-- No presentar a la persona en la audiencia basta para ordenar su libertad. -/
theorem no_presentar_libera (a : AudienciaHabeas) (h : a.personaPresentada = false) :
    disponeLibertad a = true := by
  simp [disponeLibertad, privacionArbitraria, h]

/-- La ley repite las dos causas de libertad del Art. 89 de la Constitución: la privación
ilegítima o arbitraria y la tortura. -/
theorem ley_coincide_con_la_constitucion (a : AudienciaHabeas) :
    disponeLibertad a = Constitucion.ordenaLibertad (privacionArbitraria a) a.tortura a.titulo
      a.libertadEsLaMedidaAdecuada a.casoExcepcional := rfl

/-- Una audiencia sin ningún vicio, en la que se verificó tortura. -/
def torturaConOrdenLegal : AudienciaHabeas where
  tortura := true
  personaPresentada := true
  ordenExhibida := true
  ordenCumpleRequisitos := true
  viciosDeProcedimiento := false
  privacionPorParticulares := false
  particularJustificaLaPrivacion := false
  ilegitimaPorOtrosMotivos := false

/-- Con una orden legal, la libertad depende de que sea la medida adecuada. A una persona condenada
no le basta. -/
example : disponeLibertad torturaConOrdenLegal = false ∧
    disponeLibertad { torturaConOrdenLegal with libertadEsLaMedidaAdecuada := true } = true ∧
    disponeLibertad { torturaConOrdenLegal with
      titulo := .condena, libertadEsLaMedidaAdecuada := true } = false := by decide

/-! ## Art. 46: desaparición forzada -/

/-- Art. 46: "Cuando se desconozca el lugar de la privación de libertad y existan indicios
sobre la intervención de alguna servidora o servidor público, o cualquier otro agente del
Estado, o de personas que actúen con su autorización, apoyo o aquiescencia, la jueza o juez
deberá convocar a audiencia al máximo representante de la Policía Nacional y a la ministra o
ministro competente." -/
def convocaPoliciaYMinistroHC (lugarDesconocido indiciosDeAgenteEstatal
    indiciosDePersonasAutorizadas : Bool) : Bool :=
  lugarDesconocido && (indiciosDeAgenteEstatal || indiciosDePersonasAutorizadas)

/-- Es la misma regla del Art. 90 de la Constitución. -/
theorem desaparicion_como_la_constitucion (l e p : Bool) :
    convocaPoliciaYMinistroHC l e p = Constitucion.convocaAPoliciaYMinistro l e p := rfl

end LeyesEcuador.LOGJCC
