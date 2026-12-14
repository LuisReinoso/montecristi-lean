import LeyesEcuador.COIP.Prescripcion
import LeyesEcuador.Constitucion.FuncionJudicial
import LeyesEcuador.Constitucion.AdultosMayores

/-!
# Flagrancia, detención y prisión preventiva (COIP, Arts. 6, 527, 529, 532, 534, 535, 537, 539 y 541)

Autor: Daniel Sánchez

Los plazos de la aprehensión en flagrancia y de la detención, cuándo procede la prisión preventiva,
cuándo puede sustituirse por arresto domiciliario y cuándo caduca.

El Art. 77 de la Constitución fija las mismas reglas en sus numerales 1 (veinticuatro horas) y 9
(seis meses y un año). `FuncionJudicial.lean` ya las formaliza con la clase de delito del Art. 541,
numeral 4; aquí se prueba que la caducidad del COIP coincide con la constitucional y que el COIP
solo añade tiempo que no se cuenta. El Art. 537, numeral 2, se compara con el Art. 38, numeral 7,
de la Constitución (adultos mayores).

Los plazos se cuentan en horas o en días; seis meses de prisión preventiva son 180 días y un año
365 (I-23).

El Art. 536 (sustitución) no se formaliza: la Corte Constitucional declaró inconstitucional una
frase que la copia vigente marca en negrita, y el texto extraído no permite saber cuál es.
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 6, 527, 529 y 532: flagrancia y detención -/

/-- Art. 6, numeral 1: "En delitos flagrantes, la persona será conducida de inmediato ante la o el
juzgador para la correspondiente audiencia que se realizará dentro de las veinticuatro horas
siguientes a la aprehensión."

Art. 529: "En los casos de infracción flagrante, dentro de las veinticuatro horas desde que tuvo
lugar la aprehensión, se realizará la correspondiente audiencia oral ante la o el juzgador". -/
def audienciaDeFlagranciaATiempo (horasDesdeLaAprehension : Nat) : Bool :=
  decide (horasDesdeLaAprehension ≤ 24)

/-- Es el mismo plazo del Art. 77, numeral 1, de la Constitución. -/
theorem flagrancia_como_art77 (h : Nat) :
    audienciaDeFlagranciaATiempo h = Constitucion.detencionFlagranteValida h := rfl

/-- Art. 6, numeral 2: "En el caso de contravenciones flagrantes, la audiencia se efectuará
inmediatamente después de la aprehensión." El plazo es cero horas. -/
def plazoAudienciaFlagrancia : Infraccion → Nat
  | .delito => 24
  | .contravencion => 0

/-- Art. 527: "No se podrá alegar persecución ininterrumpida si han transcurrido más de cuarenta y
ocho horas entre la comisión de la infracción y la aprehensión." -/
def persecucionIninterrumpidaAlegable (horasEntreInfraccionYAprehension : Nat) : Bool :=
  decide (horasEntreInfraccionYAprehension ≤ 48)

/-- Art. 532: "En ningún caso la detención podrá durar más de veinticuatro horas." -/
def detencionValida (horas : Nat) : Bool := decide (horas ≤ 24)

/-- Art. 532: en delitos y contravenciones de tránsito se retienen los vehículos "hasta por setenta
y dos horas, con el fin de practicar la inspección técnico-mecánica". -/
def retencionDeVehiculoValida (horas : Nat) : Bool := decide (horas ≤ 72)

/-- La detención con fines investigativos tiene el mismo tope que la detención en flagrancia de la
Constitución. -/
theorem detencion_como_art77 (h : Nat) :
    detencionValida h = Constitucion.detencionFlagranteValida h := rfl

/-! ## Arts. 534 y 539: procedencia de la prisión preventiva -/

/-- Lo que el juez examina ante un pedido de prisión preventiva. -/
structure PedidoPrisionPreventiva where
  infraccion : Infraccion
  accion : Accion
  penaMaximaDias : Nat
  elementosSobreElDelito : Bool
  elementosSobreLaAutoria : Bool
  otrasMedidasInsuficientes : Bool
  deriving Repr, DecidableEq

/-- Art. 534, numeral 1: "Elementos de convicción suficientes sobre la existencia de un delito de
ejercicio público de la acción."

Art. 534, numeral 4: "Que se trate de una infracción sancionada con pena privativa de libertad
superior a un año."

Los numerales 2 y 3 (autoría e insuficiencia de las otras medidas) se reciben como datos. -/
def procedePrisionPreventiva (p : PedidoPrisionPreventiva) : Bool :=
  p.infraccion == .delito && p.accion == .publica && p.elementosSobreElDelito &&
    p.elementosSobreLaAutoria && p.otrasMedidasInsuficientes && decide (anios 1 < p.penaMaximaDias)

/-- Art. 539: "No se podrá ordenar la prisión preventiva, cuando: 1. Se trate de delitos de
ejercicio privado de la acción. 2. Se trate de contravenciones. 3. Se trate de delitos sancionados
con penas privativas de libertad que no excedan de un año." -/
def prisionPreventivaImprocedente (p : PedidoPrisionPreventiva) : Bool :=
  p.accion == .privada || p.infraccion == .contravencion || decide (p.penaMaximaDias ≤ anios 1)

/-- Los Arts. 534 y 539 no se contradicen: lo que procede nunca es improcedente. -/
theorem procedencia_coherente (p : PedidoPrisionPreventiva)
    (h : procedePrisionPreventiva p = true) : prisionPreventivaImprocedente p = false := by
  obtain ⟨i, a, d, e1, e2, e3⟩ := p
  cases i <;> cases a <;>
    simp_all [procedePrisionPreventiva, prisionPreventivaImprocedente] <;> omega

/-- Un delito de uno a tres años de acción pública admite prisión preventiva; uno de seis meses a
un año, no. -/
example : procedePrisionPreventiva ⟨.delito, .publica, anios 3, true, true, true⟩ = true := by
  decide
example : prisionPreventivaImprocedente ⟨.delito, .publica, anios 1, true, true, true⟩ = true := by
  decide

/-! ## Art. 537: arresto domiciliario en casos especiales -/

/-- Art. 537, numeral 1: "Cuando la procesada es una mujer embarazada y se encuentre hasta en los
noventa días posteriores al parto. En los casos de que la hija o hijo nazca con enfermedades que
requieren cuidados especiales de la madre, podrá extenderse hasta un máximo de noventa días más."

`diasDesdeElParto` es `none` durante el embarazo. -/
def casoEspecialPorMaternidad (diasDesdeElParto : Option Nat) (hijoRequiereCuidados : Bool) :
    Bool :=
  match diasDesdeElParto with
  | none => true
  | some d => decide (d ≤ 90) || (hijoRequiereCuidados && decide (d ≤ 180))

/-- Art. 537, numeral 2: "Cuando la persona procesada es mayor de sesenta y cinco años de edad."
Se lee como sesenta y cinco años cumplidos (I-513). -/
def casoEspecialPorEdad (edad : Nat) : Bool := decide (65 ≤ edad)

/-- El numeral 2 cubre exactamente a las personas adultas mayores del Art. 36 de la Constitución. -/
theorem edad_como_adulto_mayor (edad : Nat) :
    casoEspecialPorEdad edad = Constitucion.esAdultoMayor edad := rfl

/-- Cuando el Art. 38, numeral 7, de la Constitución manda arresto domiciliario, el COIP lo
permite. El COIP dice "podrá"; la Constitución, "se someterán" (I-513). -/
theorem arresto_constitucional_permitido (edad : Nat) (otras : Bool)
    (h : Constitucion.lugarDeCumplimiento edad otras .prisionPreventiva =
      .arrestoDomiciliario) : casoEspecialPorEdad edad = true := by
  simp only [Constitucion.lugarDeCumplimiento] at h
  rw [edad_como_adulto_mayor]
  cases hm : Constitucion.esAdultoMayor edad <;> simp_all

example : casoEspecialPorMaternidad (some 120) true = true := by decide
example : casoEspecialPorMaternidad (some 120) false = false := by decide

/-! ## Arts. 535 y 541: caducidad de la prisión preventiva -/

/-- Art. 541, numeral 4: "Para efectos de este Código, de conformidad con la Constitución, se
entenderán como delitos de reclusión todos aquellos sancionados con pena privativa de libertad por
más de cinco años y como delitos de prisión, los restantes." -/
def claseDelito (penaMaximaDias : Nat) : Constitucion.ClaseDelito :=
  if anios 5 < penaMaximaDias then .reclusion else .prision

/-- La regla del COIP es la que `FuncionJudicial.lean` usa para el Art. 77.9 (I-24), con la pena
medida en meses o en años. -/
theorem clase_como_constitucion_meses (m : Nat) :
    claseDelito (meses m) = Constitucion.claseSegunPena m := by
  have h : anios 5 < meses m ↔ 60 < m := by simp only [anios, meses]; omega
  simp only [claseDelito, Constitucion.claseSegunPena, h]

theorem clase_como_constitucion_anios (a : Nat) :
    claseDelito (anios a) = Constitucion.claseSegunPena (12 * a) := by
  have h : anios 5 < anios a ↔ 60 < 12 * a := by simp only [anios]; omega
  simp only [claseDelito, Constitucion.claseSegunPena, h]

/-- Art. 541, numeral 1: "No podrá exceder de seis meses, en los delitos sancionados con una pena
privativa de libertad de hasta cinco años."

Art. 541, numeral 2: "No podrá exceder de un año, en los delitos sancionados con una pena privativa
de libertad mayor a cinco años." En días (I-23). -/
def plazoCaducidad (penaMaximaDias : Nat) : Nat :=
  if penaMaximaDias ≤ anios 5 then 180 else 365

/-- Es el límite del Art. 77, numeral 9, de la Constitución. -/
theorem caducidad_como_art77 (d : Nat) :
    plazoCaducidad d = Constitucion.limitePrisionPreventiva (claseDelito d) := by
  unfold plazoCaducidad claseDelito
  by_cases h : d ≤ anios 5
  · have h' : ¬anios 5 < d := by omega
    simp [h, h', Constitucion.limitePrisionPreventiva]
  · have h' : anios 5 < d := by omega
    simp [h, h', Constitucion.limitePrisionPreventiva]

/-- Días que no se cuentan para la caducidad. -/
structure TiempoExcluido where
  /-- Art. 541, numeral 6: si la persona procesada "evade, retarda, evita o impide su
  juzgamiento", se suspende "de pleno derecho el decurso del plazo de la prisión preventiva". -/
  demoraDelProcesado : Nat
  /-- Art. 541, numeral 8: no se computa "el tiempo que transcurra entre la fecha de interposición
  de las recusaciones y la fecha de expedición de las sentencias sobre las recusaciones
  demandadas, exclusivamente cuando estas sean negadas." -/
  recusacionesNegadas : Nat
  /-- Art. 541, numeral 11: "El tiempo que una persona procesada permanezca detenida en un país
  extranjero como consecuencia de un proceso de extradición no se computará dentro de los plazos
  de caducidad de la prisión preventiva." -/
  detencionEnElExtranjero : Nat
  deriving Repr, DecidableEq

/-- Art. 541, numeral 3: "El plazo para que opere la caducidad se contará a partir de la fecha en
que se hizo efectiva la orden de prisión preventiva. Dictada la sentencia, se interrumpirán estos
plazos."

Art. 541, numeral 5: "La orden de prisión preventiva caducará y quedará sin efecto si se exceden
los plazos señalados". -/
def prisionCaducada (penaMaximaDias diasPreso : Nat) (t : TiempoExcluido)
    (sentenciaDictada : Bool) : Bool :=
  !sentenciaDictada && decide (plazoCaducidad penaMaximaDias <
    diasPreso - t.demoraDelProcesado - t.recusacionesNegadas - t.detencionEnElExtranjero)

/-- Sin recusaciones negadas ni extradición, la caducidad del COIP es la del Art. 77.9 de la
Constitución. -/
theorem caducada_como_art77 (d dias demora : Nat) :
    prisionCaducada d dias ⟨demora, 0, 0⟩ false =
      Constitucion.prisionCaducada (claseDelito d) dias demora := by
  simp [prisionCaducada, Constitucion.prisionCaducada, caducidad_como_art77]

/-- El COIP nunca hace caducar la orden antes que la Constitución: solo excluye más días. -/
theorem coip_no_acorta_el_plazo (d dias : Nat) (t : TiempoExcluido) (s : Bool)
    (h : prisionCaducada d dias t s = true) :
    Constitucion.prisionCaducada (claseDelito d) dias t.demoraDelProcesado = true := by
  rw [← caducada_como_art77]
  simp only [prisionCaducada, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    Bool.not_false, Bool.true_and] at h ⊢
  omega

/-- Un delito de tres a cinco años: la orden caduca al día 181. Uno de cinco a siete años, al día
366. -/
example : prisionCaducada (anios 5) 181 ⟨0, 0, 0⟩ false = true := by decide
example : prisionCaducada (anios 7) 181 ⟨0, 0, 0⟩ false = false := by decide
example : prisionCaducada (anios 7) 366 ⟨0, 0, 0⟩ false = true := by decide

/-- Art. 535, numeral 3: la prisión preventiva se revoca "Cuando se produce la caducidad. En este
caso no se podrá ordenar nuevamente la prisión preventiva." -/
def puedeOrdenarseNuevamente (revocadaPorCaducidad : Bool) : Bool := !revocadaPorCaducidad

theorem caducada_no_se_repite : puedeOrdenarseNuevamente true = false := rfl

end LeyesEcuador.COIP
