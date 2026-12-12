import LeyesEcuador.LOGJCC.NormasComunes

/-!
# Acción de protección (LOGJCC, Arts. 40 a 42)

Autor: Daniel Sánchez

Requisitos, contra quién procede y causales de improcedencia de la acción de protección. Se
compara la legitimación pasiva del Art. 41 con el Art. 88 de la Constitución
(`procedeAccionDeProteccion` en `Garantias.lean`): la ley cubre todos los casos de la
Constitución y agrega otros.

La Resolución 102 de la Corte Constitucional (R.O.-S. 152, 27-XII-2013) fija en qué momento se
declaran los requisitos y las causales (auto o sentencia). El modelo solo dice si la acción
procede, no en qué momento se decide (I-1105).
-/

namespace LeyesEcuador.LOGJCC

/-! ## Art. 41: contra quién procede -/

/-- De quién viene el acto u omisión, en los términos del Art. 41. -/
inductive Accionado where
  | autoridadPublicaNoJudicial
  | politicaPublica
  | prestadorDeServicioPublico
  | particular
  /-- Providencias judiciales (Art. 42, numeral 6). -/
  | autoridadJudicial
  deriving Repr, DecidableEq

/-- Situación del particular accionado y de la persona afectada. -/
structure CircunstanciaParticular where
  serviciosPublicosImpropios : Bool
  serviciosDeInteresPublico : Bool
  delegacionOConcesion : Bool
  danoGrave : Bool
  subordinacionOIndefension : Bool
  discriminacion : Bool
  deriving Repr

/-- Art. 41, numeral 4: procede contra particulares "cuando ocurra al menos una de las
siguientes circunstancias", que son prestar servicios "públicos impropios o de interés
público", prestarlos "por delegación o concesión", provocar "daño grave", o que la persona
afectada esté "en estado de subordinación o indefensión frente a un poder económico, social,
cultural, religioso o de cualquier otro tipo". -/
def circunstanciaArt41 (c : CircunstanciaParticular) : Bool :=
  c.serviciosPublicosImpropios || c.serviciosDeInteresPublico || c.delegacionOConcesion
    || c.danoGrave || c.subordinacionOIndefension

/-- Art. 41: la acción de protección procede contra "Todo acto u omisión de una autoridad
pública no judicial que viole o haya violado los derechos", "Toda política pública, nacional o
local, que conlleve la privación del goce o ejercicio de los derechos y garantías", "Todo acto u
omisión del prestador de servicio público que viole los derechos y garantías", los particulares
del numeral 4, y "Todo acto discriminatorio cometido por cualquier persona." -/
def procedeContra (a : Accionado) (privaDelGoce : Bool) (c : CircunstanciaParticular) : Bool :=
  match a with
  | .autoridadPublicaNoJudicial => true
  | .politicaPublica => privaDelGoce || c.discriminacion
  | .prestadorDeServicioPublico => true
  | .particular => circunstanciaArt41 c || c.discriminacion
  | .autoridadJudicial => false

/-- El origen de la Constitución que corresponde a cada accionado de la ley. -/
def origenConstitucional : Accionado → Constitucion.OrigenVulneracion
  | .autoridadPublicaNoJudicial => .autoridadPublicaNoJudicial
  | .politicaPublica => .politicaPublica
  | .prestadorDeServicioPublico => .particular
  | .particular => .particular
  | .autoridadJudicial => .autoridadJudicial

/-- Las cuatro situaciones del particular en el Art. 88 de la Constitución: daño grave,
servicios públicos impropios, delegación o concesión, y subordinación, indefensión o
discriminación. -/
def condicionConstitucional (c : CircunstanciaParticular) : Bool :=
  c.danoGrave || c.serviciosPublicosImpropios || c.delegacionOConcesion
    || c.subordinacionOIndefension || c.discriminacion

/-- Todo caso en que la Constitución abre la acción de protección también lo abre la ley: la
LOGJCC no restringe el Art. 88. -/
theorem ley_cubre_la_constitucion (a : Accionado) (p : Bool) (c : CircunstanciaParticular)
    (h : Constitucion.procedeAccionDeProteccion (origenConstitucional a) p
      (condicionConstitucional c) = true) :
    procedeContra a p c = true := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c
  cases a <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> cases c6 <;>
    simp_all [procedeContra, origenConstitucional, condicionConstitucional, circunstanciaArt41,
      Constitucion.procedeAccionDeProteccion]

/-- La ley va más allá: un particular que presta servicios de interés público, sin ninguna de
las condiciones de la Constitución, puede ser accionado. -/
example :
    procedeContra .particular false ⟨false, true, false, false, false, false⟩ = true
      ∧ Constitucion.procedeAccionDeProteccion .particular false
          (condicionConstitucional ⟨false, true, false, false, false, false⟩) = false :=
  ⟨rfl, rfl⟩

/-- Contra las providencias judiciales no procede, ni en la ley ni en la Constitución: la vía
es la acción extraordinaria de protección. -/
theorem nunca_contra_jueces (p : Bool) (c : CircunstanciaParticular) :
    procedeContra .autoridadJudicial p c = false
      ∧ Constitucion.procedeAccionDeProteccion .autoridadJudicial p
          (condicionConstitucional c) = false := ⟨rfl, rfl⟩

/-! ## Arts. 40 y 42: requisitos e improcedencia -/

/-- Lo que el juez sabe de una demanda de acción de protección. -/
structure DemandaProteccion where
  accionado : Accionado
  privaDelGoce : Bool
  circunstancia : CircunstanciaParticular
  violacionDeDerechoConstitucional : Bool
  /-- Hay otro mecanismo de defensa judicial adecuado y eficaz. -/
  otroMecanismoAdecuadoYEficaz : Bool
  actosRevocadosOExtinguidos : Bool
  quedanDanosReparables : Bool
  soloConstitucionalidadOLegalidad : Bool
  actoAdministrativoImpugnableEnViaJudicial : Bool
  pretendeDeclaracionDeUnDerecho : Bool
  actoDelCNEImpugnableAnteElTCE : Bool
  deriving Repr

/-- Art. 40: "La acción de protección se podrá presentar cuando concurran los siguientes
requisitos" (la violación de un derecho constitucional, la acción u omisión del Art. 41, y la
"Inexistencia de otro mecanismo de defensa judicial adecuado y eficaz para proteger el derecho
violado"). -/
def requisitosProteccion (d : DemandaProteccion) : Bool :=
  d.violacionDeDerechoConstitucional && procedeContra d.accionado d.privaDelGoce d.circunstancia
    && !d.otroMecanismoAdecuadoYEficaz

/-- Art. 42: la acción "no procede" en siete casos. Numeral 2: "Cuando los actos hayan sido
revocados o extinguidos, salvo que de tales actos se deriven daños susceptibles de reparación."
Numeral 4: "Cuando el acto administrativo pueda ser impugnado en la vía judicial, salvo que se
demuestre que la vía no fuere adecuada ni eficaz." Numeral 5: "Cuando la pretensión del
accionante sea la declaración de un derecho." Numeral 7: "Cuando el acto u omisión emane del
Consejo Nacional Electoral y pueda ser impugnado ante el Tribunal Contencioso Electoral." -/
def causalImprocedencia (d : DemandaProteccion) : Bool :=
  !d.violacionDeDerechoConstitucional
    || (d.actosRevocadosOExtinguidos && !d.quedanDanosReparables)
    || d.soloConstitucionalidadOLegalidad
    || (d.actoAdministrativoImpugnableEnViaJudicial && d.otroMecanismoAdecuadoYEficaz)
    || d.pretendeDeclaracionDeUnDerecho
    || d.accionado == .autoridadJudicial
    || d.actoDelCNEImpugnableAnteElTCE

def procedeProteccion (d : DemandaProteccion) : Bool :=
  requisitosProteccion d && !causalImprocedencia d

/-- Cada causal del Art. 42 basta para que la acción no proceda. -/
theorem causal_cierra_la_via (d : DemandaProteccion) (h : causalImprocedencia d = true) :
    procedeProteccion d = false := by
  simp [procedeProteccion, h]

/-- Los numerales 1 y 6 del Art. 42 repiten requisitos del Art. 40 y del Art. 41: sin
violación de un derecho, o contra una providencia judicial, no se cumplen los requisitos. -/
theorem art42_repite_art40 (d : DemandaProteccion)
    (h : d.violacionDeDerechoConstitucional = false ∨ d.accionado = .autoridadJudicial) :
    requisitosProteccion d = false := by
  rcases h with h | h <;> simp [requisitosProteccion, procedeContra, h]

/-- La salvedad del numeral 4 coincide con el requisito del Art. 40, numeral 3: si la vía
judicial es adecuada y eficaz la acción no procede, por una u otra norma. -/
theorem via_judicial_eficaz (d : DemandaProteccion) (h : d.otroMecanismoAdecuadoYEficaz = true) :
    procedeProteccion d = false := by
  simp [procedeProteccion, requisitosProteccion, h]

/-- Un acto revocado que dejó daños reparables no cierra la acción. -/
example : procedeProteccion
    { accionado := .autoridadPublicaNoJudicial, privaDelGoce := false,
      circunstancia := ⟨false, false, false, false, false, false⟩,
      violacionDeDerechoConstitucional := true, otroMecanismoAdecuadoYEficaz := false,
      actosRevocadosOExtinguidos := true, quedanDanosReparables := true,
      soloConstitucionalidadOLegalidad := false, actoAdministrativoImpugnableEnViaJudicial := true,
      pretendeDeclaracionDeUnDerecho := false, actoDelCNEImpugnableAnteElTCE := false } = true := by
  decide

end LeyesEcuador.LOGJCC
