import LeyesEcuador.CodigoFuncionJudicial.CofjCorteProvincialYPaz

/-!
# Justicia indígena y justicia ordinaria (Código Orgánico de la Función Judicial, Arts. 253, 343, 344, 345 y 346)

Autor: Daniel Sánchez

Cuándo un juez ordinario tiene que dejar un caso a la autoridad indígena. El Código pide que ella lo
solicite y que en tres días demuestre que lo es; ante la duda, se prefiere su jurisdicción. Los límites
de fondo están en el Art. 171 de la Constitución, ya formalizado en
`LeyesEcuador/Constitucion/FuncionJudicial.lean`.
-/

namespace LeyesEcuador.CodigoFuncionJudicial

/-! ## Art. 343: ámbito y límites -/

/-- Una decisión de una autoridad indígena. -/
structure DecisionIndigena where
  dentroDeSuTerritorio : Bool
  esConflictoInterno : Bool
  participanLasMujeres : Bool
  contrariaALaConstitucionODerechos : Bool
  /-- Usa el derecho propio para dejar sin sanción una violación de derechos de las mujeres. -/
  excusaViolenciaContraMujeres : Bool
  atentaContraLaVida : Bool
  deriving Repr, DecidableEq

/-- Art. 343: se ejerce "dentro de su ámbito territorial, con garantía de participación y decisión de las mujeres", "para la solución de sus
conflictos internos", sin contrariar la Constitución. "No se podrá alegar derecho propio o consuetudinario para justificar o dejar de
sancionar la violación de derechos de las mujeres." Los delitos contra la vida quedan fuera por la regla constitucional (I-270). -/
def decisionReconocida (d : DecisionIndigena) : Bool :=
  Constitucion.decisionIndigenaValida d.dentroDeSuTerritorio d.contrariaALaConstitucionODerechos d.atentaContraLaVida &&
    d.esConflictoInterno && d.participanLasMujeres && !d.excusaViolenciaContraMujeres

/-- Lo que el Código reconoce, la Constitución también: solo agrega condiciones. -/
theorem codigo_dentro_de_la_constitucion (d : DecisionIndigena) (h : decisionReconocida d = true) :
    Constitucion.decisionIndigenaValida d.dentroDeSuTerritorio d.contrariaALaConstitucionODerechos
      d.atentaContraLaVida = true := by
  simp only [decisionReconocida, Bool.and_eq_true] at h
  exact h.1.1.1

/-- La costumbre no excusa la violencia contra las mujeres. -/
theorem costumbre_no_excusa (d : DecisionIndigena) (h : d.excusaViolenciaContraMujeres = true) :
    decisionReconocida d = false := by simp [decisionReconocida, h]

/-! ## Arts. 344 y 345: declinar y no volver a juzgar -/

/-- Art. 344, letra d: "En caso de duda entre la jurisdicción ordinaria y la jurisdicción indígena, se preferirá esta última". -/
inductive Pertenencia where
  | esIndigena
  | hayDuda
  | esOrdinaria
  deriving Repr, DecidableEq

def prefiereJurisdiccionIndigena : Pertenencia → Bool
  | .esOrdinaria => false
  | _ => true

/-- Un pedido de declinación. -/
structure PedidoDeDeclinacion where
  loPideLaAutoridadIndigena : Bool
  juraSerlo : Bool
  /-- Día de apertura del término y día en que se demostró la pertinencia. -/
  apertura : Nat
  prueba : Nat
  pertenencia : Pertenencia
  deriving Repr, DecidableEq

/-- Art. 345: los jueces "declinarán su competencia, siempre que exista petición de la autoridad indígena en tal sentido", con "un término
probatorio de tres días en el que se demostrará sumariamente la pertinencia de tal invocación, bajo juramento de la autoridad indígena
de ser tal." Aceptada, se archiva la causa y se remite el proceso. -/
def declina (cal : COGEP.Calendario) (p : PedidoDeDeclinacion) : Bool :=
  p.loPideLaAutoridadIndigena && p.juraSerlo && COGEP.enTermino cal 3 p.apertura p.prueba &&
    prefiereJurisdiccionIndigena p.pertenencia

/-- Si nadie lo pide, el juez ordinario sigue, aunque sepa que la comunidad ya conoce el caso. -/
theorem sin_peticion_no_declina (cal : COGEP.Calendario) (p : PedidoDeDeclinacion)
    (h : p.loPideLaAutoridadIndigena = false) : declina cal p = false := by simp [declina, h]

/-- Abierto el término un viernes (día 4), se puede probar hasta el miércoles (día 9); y la duda favorece a la comunidad. -/
example : declina (COGEP.semanaHabil []) ⟨true, true, 4, 9, .hayDuda⟩ = true ∧
    declina (COGEP.semanaHabil []) ⟨true, true, 4, 10, .hayDuda⟩ = false ∧
    declina (COGEP.semanaHabil []) ⟨true, true, 4, 9, .esOrdinaria⟩ = false := by decide

/-- Art. 344, letra c: "Lo actuado por las autoridades de la justicia indígena no podrá ser juzgado ni revisado por los jueces y juezas de la
Función Judicial ni por autoridad administrativa alguna, en ningún estado de las causas puestas a su conocimiento, sin perjuicio del
control constitucional". -/
def puedeRevisarLoActuado (esCorteConstitucional : Bool) : Bool := esCorteConstitucional

/-- Es la prohibición de doble juzgamiento del Art. 76 de la Constitución. -/
theorem no_se_juzga_dos_veces :
    puedeRevisarLoActuado false = Constitucion.puedeJuzgarseDeNuevo true := rfl

/-- Art. 253, numeral 4: "La justicia de paz no prevalecerá sobre la justicia indígena." Aceptada la
declinación del Art. 345, el juez de paz deja el caso, cualquiera que sea el asunto. -/
theorem paz_cede_ante_la_indigena (sbu : Nat) (a : AsuntoDePaz) : competeAlJuezDePaz sbu true a = false := by
  cases a <;> rfl

/-- Art. 346: el Consejo de la Judicatura coordina y capacita, pero "no ejercerá ningún tipo de atribución, gobierno o administración respecto de
la jurisdicción indígena." -/
def consejoGobierna (esJurisdiccionIndigena : Bool) : Bool := !esJurisdiccionIndigena

end LeyesEcuador.CodigoFuncionJudicial
