import LeyesEcuador.Constitucion.FinanzasPublicas
import LeyesEcuador.Coplafip.CoplafipRecursos

/-!
# Modificación, evaluación y cierre del presupuesto (COPLAFIP, Arts. 118, 119, 121 y 122)

Autor: Daniel Sánchez

Hasta dónde puede el ente rector cambiar el presupuesto que aprobó la Asamblea,
cuándo tiene que volver a ella, los plazos de los informes y qué pasa con los
compromisos el 31 de diciembre.
-/

namespace LeyesEcuador.Coplafip

open Constitucion

/-! ## Art. 118: modificaciones del ente rector -/

/-- Partidas que el Art. 118 trata aparte al rebajar. -/
inductive Partida where
  | ingresosDeLaSeguridadSocial
  | enfermedadesRarasYCatastroficas
  | educacionSuperior
  | otra
  deriving Repr, DecidableEq

/-- Art. 118: el ente rector puede "rebajar el Presupuesto General del Estado, con excepción de los
ingresos de la Seguridad Social, las asignaciones para el tratamiento de las Enfermedades Raras,
Huérfanas y Catastróficas y los presupuestos de Educación Superior". -/
def puedeRebajarse : Partida → Bool
  | .otra => true
  | _ => false

/-- Aumentos hechos durante el año, según su causa. -/
structure Aumentos where
  /-- Aumentos que cuentan para el límite. -/
  ordinarios : Nat
  /-- Por operaciones de manejo de pasivos. -/
  manejoDePasivos : Nat
  /-- Por estado de excepción decretado. -/
  estadoDeExcepcion : Nat
  deriving Repr, DecidableEq

def Aumentos.total (a : Aumentos) : Nat := a.ordinarios + a.manejoDePasivos + a.estadoDeExcepcion

/-- Art. 118: puede aumentar "hasta por un total del 5% respecto de las cifras aprobadas por la
Asamblea Nacional, no computarán a este límite los incrementos presupuestarios realizados para
la aplicación de operaciones de manejo de pasivos y declaración de estado de excepción
decretados por el Presidente de la República." La suma es la del año (I-1706). -/
def dentroDelCincoPorCiento (aprobado : Nat) (a : Aumentos) : Bool :=
  decide (a.ordinarios * 100 ≤ aprobado * 5)

/-- El límite es el mismo del Art. 74, numeral 10. -/
theorem limite_conforme_art74 (aprobado : Nat) (a : Aumentos) :
    dentroDelCincoPorCiento aprobado a = true ↔
      viaDeModificacion aprobado a.ordinarios = .enteRector := by
  simp only [dentroDelCincoPorCiento, viaDeModificacion, decide_eq_true_eq]
  split <;> simp_all

/-- Un estado de excepción puede llevar el aumento total sobre el 5 % sin pasar por la
Asamblea. -/
example : dentroDelCincoPorCiento 36000 ⟨1800, 0, 900⟩ = true ∧
    (⟨1800, 0, 900⟩ : Aumentos).total * 100 > 36000 * 5 := by decide

/-- Dos aumentos del 3 % no caben, aunque cada uno por separado sí. -/
example : dentroDelCincoPorCiento 1000 ⟨30, 0, 0⟩ = true ∧
    dentroDelCincoPorCiento 1000 ⟨30 + 30, 0, 0⟩ = false := by decide

/-- Un cambio que el ente rector quiere hacer por sí solo. -/
structure CambioPropuesto where
  aumentos : Aumentos
  /-- Financiamiento conseguido para los aumentos. -/
  financiamientoNuevo : Nat
  /-- Límite de endeudamiento antes y después del cambio. -/
  limiteDeudaAntes : Nat
  limiteDeudaDespues : Nat
  /-- Los aumentos ordinarios, los que computan en el 5 %, respetan las reglas fiscales. -/
  cumpleReglasFiscales : Bool
  deriving Repr, DecidableEq

/-- Art. 118: "Los incrementos de gasto que computen dentro del cinco por ciento (5%) no podrán
superar los límites establecidos por las reglas fiscales. En todos los casos y sin excepción
alguna, todo incremento de los presupuestos aprobados deberá contar con el respectivo
financiamiento. Estos aumentos y rebajas de ingresos y gastos no podrán modificar el límite de
endeudamiento aprobado por la Asamblea Nacional." -/
def enteRectorPuedeAumentar (aprobado : Nat) (c : CambioPropuesto) : Bool :=
  dentroDelCincoPorCiento aprobado c.aumentos &&
    (c.aumentos.ordinarios == 0 || c.cumpleReglasFiscales) &&
    decide (c.aumentos.total ≤ c.financiamientoNuevo) &&
    decide (c.limiteDeudaDespues = c.limiteDeudaAntes)

/-- "Sin excepción alguna": ni el gasto del estado de excepción se aumenta sin financiamiento. -/
theorem sin_financiamiento_no_hay_aumento (ap : Nat) (c : CambioPropuesto)
    (h : c.financiamientoNuevo < c.aumentos.total) : enteRectorPuedeAumentar ap c = false := by
  have : decide (c.aumentos.total ≤ c.financiamientoNuevo) = false := by
    simp only [decide_eq_false_iff_not]; omega
  simp [enteRectorPuedeAumentar, this]

/-- El límite de deuda que aprobó la Asamblea no lo cambia el ministerio. -/
example : enteRectorPuedeAumentar 1000 ⟨⟨10, 0, 0⟩, 10, 400, 410, true⟩ = false := by decide

/-- El gasto de un estado de excepción no computa en el 5 %, así que ese tope no lo alcanza. -/
example : enteRectorPuedeAumentar 36000 ⟨⟨0, 0, 900⟩, 900, 400, 400, false⟩ = true := by decide

/-- Art. 118: en los GAD, "el aumento o disminución sólo se podrá realizar en caso de aumento o
disminución de los ingresos permanentes o no permanentes que les corresponde por Ley y hasta ese
límite." Montos con signo: negativos son disminuciones. En los GAD el tope del 5 % de lo aprobado
alcanza también a las rebajas, como lo lee la sentencia 3-21-IN/26 (I-1722). `aprobado` es la
asignación aprobada del GAD. -/
def ajusteAGadValido (aprobado : Nat) (ajuste variacionDeIngresos : Int) : Bool :=
  decide ((0 ≤ ajuste ∧ ajuste ≤ variacionDeIngresos) ∨ (variacionDeIngresos ≤ ajuste ∧ ajuste ≤ 0))
    && decide (ajuste.natAbs * 100 ≤ 5 * aprobado)

/-- Si sus ingresos por ley no bajaron, no se puede rebajar la asignación de un GAD. -/
theorem sin_caida_no_hay_rebaja (ap : Nat) (a v : Int) (hv : 0 ≤ v) (ha : a < 0) :
    ajusteAGadValido ap a v = false := by
  simp only [ajusteAGadValido, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Por mucho que caigan los ingresos, la rebaja a un GAD no pasa del 5 %. -/
theorem rebaja_a_gad_hasta_el_cinco (ap : Nat) (a v : Int) (h : ajusteAGadValido ap a v = true) :
    a.natAbs * 100 ≤ 5 * ap := by
  simp only [ajusteAGadValido, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Con 1.000 aprobados y una caída de 80, se pueden rebajar 50 y no 51. Con una caída de 40, no se
pueden rebajar 50. -/
example : ajusteAGadValido 1000 (-50) (-80) = true ∧ ajusteAGadValido 1000 (-51) (-80) = false ∧
    ajusteAGadValido 1000 (-50) (-40) = false := by decide

/-- Art. 118: las modificaciones "serán puestas en conocimiento de la Asamblea Nacional en el plazo
de 60 días de terminado cada semestre." -/
def avisoALaAsambleaEnPlazo (diasDesdeElSemestre : Nat) : Bool :=
  decide (diasDesdeElSemestre ≤ 60)

/-- Art. 118: la liquidación a los GAD "se hará cuatrimestralmente para los ajustes respectivos."
Son tres al año. -/
def liquidacionesAGadPorAnio : Nat := 12 / 4

example : liquidacionesAGadPorAnio = 3 := by decide

/-- Art. 118: "Únicamente en caso de modificaciones en el Presupuesto General del Estado que
impliquen incrementos de los presupuestos de inversión totales de una entidad ejecutora o la
inclusión de nuevos programas y/o proyectos de inversión, se requerirá dictamen favorable del
Ente rector de la planificación nacional." -/
def requiereDictamenDePlanificacion (inversionAntes inversionDespues : Nat)
    (incluyeProyectoNuevo : Bool) : Bool :=
  decide (inversionAntes < inversionDespues) || incluyeProyectoNuevo

/-- Mover recursos entre proyectos que ya existen, sin subir el total, lo hace la entidad sola. -/
theorem reasignar_no_requiere_dictamen (i : Nat) :
    requiereDictamenDePlanificacion i i false = false := by
  simp [requiereDictamenDePlanificacion]

/-! ## Modificaciones por la Asamblea y contingencias (innumerados tras el Art. 118) -/

/-- `innumerado-tras-118-1`: el Presidente puede pedir a la Asamblea el incremento de ingresos,
gastos y financiamiento "que superen el límite establecido en el artículo anterior." -/
def debePedirALaAsamblea (aprobado : Nat) (a : Aumentos) : Bool :=
  !dentroDelCincoPorCiento aprobado a

/-- `innumerado-tras-118-1`: "su trámite será el previsto en el artículo 295 de la Constitución de
la República del Ecuador." Rige lo que resulte de ese trámite. -/
def prevalecenObservacionesALaModificacion (t : TramiteProforma) : Bool :=
  prevalecenObservaciones t

/-- Si la Asamblea calla treinta días, la modificación entra en vigencia como se envió. -/
theorem silencio_aprueba_la_modificacion (t : TramiteProforma)
    (h : t.asambleaSePronuncia = false) : prevalecenObservacionesALaModificacion t = false := by
  simp [prevalecenObservacionesALaModificacion, prevalecenObservaciones, h]

/-- `innumerado-tras-118-1`: "En todos los casos y sin excepción alguna, todo incremento de los
presupuestos aprobados deberá contar con el respectivo financiamiento. Estos aumentos de
ingresos y gastos se sujetarán a los límites determinados por las reglas fiscales". La Asamblea
puede levantar el tope del 5 %, pero no estas dos condiciones. -/
def modificacionPorLaAsambleaValida (aumento financiamiento : Nat) (cumpleReglas : Bool) : Bool :=
  decide (aumento ≤ financiamiento) && cumpleReglas

example : modificacionPorLaAsambleaValida 3000 2999 true = false := by decide

/-- `innumerado-tras-118-2`: la asignación para contingencias se usa "para atender únicamente el
incremento de gastos por la materialización de los riesgos fiscales." -/
def usoDeContingenciasValido (monto asignacion : Nat) (riesgoMaterializado : Bool) : Bool :=
  riesgoMaterializado && decide (monto ≤ asignacion)

example : usoDeContingenciasValido 10 100 false = false := by decide

/-! ## Art. 119: informes de ejecución -/

/-- Art. 119: el ministro pone la evaluación trimestral en conocimiento de la Presidencia y de la
Asamblea "en el plazo de 45 días de terminado cada trimestre." -/
def evaluacionTrimestralEnPlazo (dias : Nat) : Bool := decide (dias ≤ 45)

/-- Art. 119: cada ejecutivo de los GAD "presentará semestralmente un informe sobre la ejecución
presupuestaria a sus respectivos órganos legislativos en el plazo de 90 días de terminado cada
semestre." -/
def informeSemestralDeGadEnPlazo (dias : Nat) : Bool := decide (dias ≤ 90)

/-- La evaluación trimestral da a la Asamblea más informes que los dos al año que exige el
Art. 296 de la Constitución. -/
theorem trimestral_cumple_296 : informesSemestralesAlAnio < 12 / 3 ∧ informeAlDia 3 = true := by
  decide

/-! ## Arts. 121 y 122: clausura y liquidación -/

structure Compromiso where
  comprometido : Nat
  /-- Parte que se transformó en obligación. -/
  devengado : Nat
  /-- Compromiso plurianual de ejercicios no clausurados. -/
  plurianual : Bool
  deriving Repr, DecidableEq

/-- Art. 121: "Los compromisos del presupuesto anual que al último día de diciembre de cada año no
se hayan transformado total o parcialmente en obligaciones, se tendrán por anulados en los
valores no devengados. Los compromisos plurianuales de ejercicios fiscales no clausurados no se
anulan". -/
def anuladoAlCierre (c : Compromiso) : Nat :=
  if c.plurianual then 0 else c.comprometido - c.devengado

/-- Lo devengado y lo anulado cubren el compromiso anual. -/
theorem cierre_cuadra (c : Compromiso) (hp : c.plurianual = false) (h : c.devengado ≤ c.comprometido) :
    c.devengado + anuladoAlCierre c = c.comprometido := by
  simp only [anuladoAlCierre, hp]
  simp
  omega

example : anuladoAlCierre ⟨1000, 400, false⟩ = 600 := by decide
example : anuladoAlCierre ⟨1000, 400, true⟩ = 0 := by decide

/-- Art. 121: "Después de esa fecha no se podrán contraer compromisos ni obligaciones, ni realizar
acciones u operaciones de ninguna naturaleza, que afecten al presupuesto clausurado." -/
def puedeAfectarElPresupuesto (anioDeLaOperacion anioDelPresupuesto : Nat) : Bool :=
  decide (anioDeLaOperacion ≤ anioDelPresupuesto)

/-- Art. 122: la liquidación se expide "hasta el 1 de marzo del año siguiente" y "El mismo plazo
aplicará para el resto del Sector Público." -/
def liquidacionEnPlazo (mes dia : Nat) : Bool := noDespuesDe mes dia 3 1

example : liquidacionEnPlazo 3 1 = true := by decide
example : liquidacionEnPlazo 3 2 = false := by decide

end LeyesEcuador.Coplafip
