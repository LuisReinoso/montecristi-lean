import LeyesEcuador.Constitucion.FinanzasPublicas

/-!
# Reglas de gasto, resultado primario y fondo de estabilización (COPLAFIP, innumerados 7 a 15 tras el Art. 177)

Autor: Daniel Sánchez

Cuánto puede crecer el gasto primario de un año a otro, qué espacio adicional
da una desaceleración, cómo se descuenta el crecimiento de educación y salud y
qué ingresos petroleros van al fondo de estabilización.

Las tasas de crecimiento se dan en centésimas de punto porcentual: 350 es 3,5 %.
El gasto se modela en `Nat` y las tasas en `Int`, porque la economía puede
contraerse.
-/

namespace LeyesEcuador.Coplafip

open Constitucion

/-! ## Metas de resultado primario -/

inductive ResultadoFiscal where
  | primarioTotal
  | primarioNoPetrolero
  deriving Repr, DecidableEq

/-- `innumerado-tras-177-7`: el ente rector calcula "una meta indicativa de resultado primario total para el
año en curso y metas, igualmente indicativas, para los tres siguientes ejercicios fiscales, así como
una meta obligatoria del resultado primario no petrolero para el año en curso y metas indicativas del
resultado primario no petrolero, para el escenario cuatrianual." `aniosAdelante` es 0 en el año en
curso. -/
def caracterDeLaMeta (r : ResultadoFiscal) (aniosAdelante : Nat) : Option Observancia :=
  if 3 < aniosAdelante then none
  else match r, aniosAdelante with
    | .primarioNoPetrolero, 0 => some .obligatoria
    | _, _ => some .indicativa

/-- La única meta obligatoria es la del resultado no petrolero del año en curso. -/
theorem unica_meta_obligatoria (r : ResultadoFiscal) (n : Nat)
    (h : caracterDeLaMeta r n = some .obligatoria) : r = .primarioNoPetrolero ∧ n = 0 := by
  unfold caracterDeLaMeta at h
  split at h
  · simp at h
  · split at h
    · exact ⟨rfl, rfl⟩
    · simp at h

/-- `innumerado-tras-177-7`: las metas de resultado primario no petrolero "serán vinculantes para el Gobierno
Central y otras Funciones del Estado y un marco referencial para el resto de entidades del Sector
Público no Financiero y Seguridad Social." -/
def aQuienVinculaLaMeta (gobiernoCentralUOtraFuncion : Bool) : Observancia :=
  if gobiernoCentralUOtraFuncion then .obligatoria else .indicativa

/-! ## Gasto primario computable -/

inductive NivelDeLaRegla where
  | gobiernoCentral
  | gobiernoAutonomo
  deriving Repr, DecidableEq

/-- `innumerado-tras-177-8`: "Se entenderá por gasto computable, el gasto primario, excluidos las pre
asignaciones establecidas en el artículo 298 de la Constitución." -/
def gastoComputableCentral (gastoPrimario preasignaciones : Nat) : Nat :=
  gastoPrimario - preasignaciones

/-- `innumerado-tras-177-9`: en los GAD, "Se entenderá por gasto computable el gasto primario." No se
descuentan preasignaciones. -/
def gastoComputableDeGad (gastoPrimario : Nat) : Nat := gastoPrimario

/-- `innumerado-tras-177-8`: "El límite se expresará en términos nominales y se calculará mediante la
multiplicación del gasto computable del ejercicio anterior con el crecimiento de la economía de largo
plazo, fijado para cada periodo del Plan Nacional de Desarrollo, expresado en valores nominales." El
producto es el aumento permitido, no el nivel de gasto (I-1716). Tasa en centésimas de punto; se
redondea hacia abajo (I-01). -/
def limiteDeModificacion (gastoAnterior tasaDeLargoPlazo : Nat) : Nat :=
  gastoAnterior * tasaDeLargoPlazo / 10000

/-- `innumerado-tras-177-8`: el nivel "podrá modificarse en los años en que se produzcan aumentos o
reducciones de ingresos originados por cambios normativos, y en cuantía equivalente a estos." -/
def gastoMaximo (gastoAnterior tasaDeLargoPlazo aumentoNormativo reduccionNormativa : Nat) : Nat :=
  gastoAnterior + limiteDeModificacion gastoAnterior tasaDeLargoPlazo + aumentoNormativo -
    reduccionNormativa

/-- Con 20.000 millones de gasto y 3,5 % de crecimiento, el gasto puede subir 700 millones. -/
example : limiteDeModificacion 20000 350 = 700 := by decide
example : gastoMaximo 20000 350 0 0 = 20700 := by decide

/-- Una reforma tributaria que recauda 300 más abre 300 de gasto; una rebaja los cierra. -/
example : gastoMaximo 20000 350 300 0 = 21000 ∧ gastoMaximo 20000 350 0 300 = 20400 := by decide

/-- `innumerado-tras-177-8`: "El incremento nominal anual del gasto primario computable para cada ejercicio
fiscal no podrá superar el límite consolidado para la agrupación de entidades del Gobierno". -/
def cumpleReglaDeGasto (gastoAnterior gasto tasa aumentoNormativo reduccionNormativa : Nat) : Bool :=
  decide (gasto ≤ gastoMaximo gastoAnterior tasa aumentoNormativo reduccionNormativa)

/-- Mantener el gasto igual cumple siempre que no haya reducción normativa. -/
theorem gasto_congelado_cumple (g t a : Nat) : cumpleReglaDeGasto g g t a 0 = true := by
  exact decide_eq_true (by unfold gastoMaximo; omega)

/-- Una tasa de largo plazo mayor nunca reduce el límite. -/
theorem limite_monotono (g t₁ t₂ : Nat) (h : t₁ ≤ t₂) :
    limiteDeModificacion g t₁ ≤ limiteDeModificacion g t₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul_left g h)

/-- `innumerado-tras-177-9`: el límite de los GAD "se expresará en términos nominales y se calculará de la
misma manera que el límite de gasto computable del Gobierno Central." Lo fija el órgano de cada nivel
de gobierno. -/
def limiteDeGastoDeGad (gastoAnterior tasaDeLargoPlazo : Nat) : Nat :=
  limiteDeModificacion gastoAnterior tasaDeLargoPlazo

theorem misma_formula_para_gad (g t : Nat) :
    limiteDeGastoDeGad (gastoComputableDeGad g) t =
      limiteDeModificacion (gastoComputableCentral g 0) t := rfl

/-! ## Política contracíclica -/

/-- `innumerado-tras-177-10`: el espacio adicional procede cuando "la proyección anual de crecimiento
económico sea menor de 2 puntos porcentuales al crecimiento de la economía de largo plazo y se
pronostique una brecha negativa del producto". La proyección tiene que estar dos puntos o más por
debajo del largo plazo (I-1717). -/
def procedeEspacioAdicional (proyeccion largoPlazo : Int) (brechaNegativa : Bool) : Bool :=
  decide (proyeccion + 200 ≤ largoPlazo) && brechaNegativa

example : procedeEspacioAdicional 100 300 true = true := by decide
example : procedeEspacioAdicional 101 300 true = false := by decide

/-- Una recesión también cuenta: la proyección puede ser negativa. -/
example : procedeEspacioAdicional (-150) 50 true = true := by decide

/-- Uso del espacio en dos años y compensación en los dos siguientes. -/
structure EspacioContraciclico where
  usoPrimerAnio : Nat
  usoSegundoAnio : Nat
  compensacionPrimera : Nat
  compensacionSegunda : Nat
  deriving Repr, DecidableEq

/-- `innumerado-tras-177-10`: el espacio es "de hasta el 1% del PIB por año", "por un plazo máximo de dos años
consecutivos acumulables, debidamente justificada siempre que se compense completamente en los dos
años siguientes a la aplicación realizada". -/
def EspacioContraciclico.valido (e : EspacioContraciclico) (pib₁ pib₂ : Nat) : Bool :=
  decide (e.usoPrimerAnio * 100 ≤ pib₁) && decide (e.usoSegundoAnio * 100 ≤ pib₂) &&
    decide (e.compensacionPrimera + e.compensacionSegunda = e.usoPrimerAnio + e.usoSegundoAnio)

/-- En los cuatro años el espacio suma cero: es un adelanto de gasto, no un aumento. -/
theorem espacio_neutro (e : EspacioContraciclico) (p₁ p₂ : Nat) (h : e.valido p₁ p₂ = true) :
    (e.usoPrimerAnio + e.usoSegundoAnio : Int) - (e.compensacionPrimera + e.compensacionSegunda) =
      0 := by
  simp only [EspacioContraciclico.valido, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

example : (⟨1200, 1200, 1000, 1400⟩ : EspacioContraciclico).valido 120000 121000 = true := by decide
example : (⟨1200, 1200, 1000, 1000⟩ : EspacioContraciclico).valido 120000 121000 = false := by decide

/-! ## Exención por educación y salud -/

/-- `innumerado-tras-177-11`: si el exceso viene "del crecimiento del gasto en el Presupuesto General del Estado
en la educación inicial básica y el bachillerato" o "en el financiamiento del Sistema Nacional de
Salud", "se descontará el efecto del crecimiento de esos gastos a efectos de verificación del
cumplimiento de la regla." -/
def cumpleConExencion (maximo gasto crecimientoEducacion crecimientoSalud : Nat) : Bool :=
  decide (gasto - (crecimientoEducacion + crecimientoSalud) ≤ maximo)

/-- El aumento constitucional de educación y salud nunca causa por sí solo un incumplimiento. -/
theorem educacion_y_salud_no_incumplen (maximo resto ed sa : Nat) (h : resto ≤ maximo) :
    cumpleConExencion maximo (resto + (ed + sa)) ed sa = true := by
  simp only [cumpleConExencion, decide_eq_true_eq]
  omega

/-- El exceso de otros gastos sí se nota. -/
example : cumpleConExencion 20700 21500 400 200 = false := by decide

/-! ## Crecimiento de largo plazo y gasto permanente -/

/-- `innumerado-tras-177-12`: la metodología y la tasa de largo plazo "podrán ser actualizados cada dos años,
cuando las condiciones de la economía muestren cambios estructurales, o en casos excepcionales
debidamente justificados." -/
def puedeActualizarLaTasa (aniosDesdeLaUltima : Nat) (cambioEstructural
    excepcionJustificada : Bool) : Bool :=
  (decide (2 ≤ aniosDesdeLaUltima) && cambioEstructural) || excepcionJustificada

example : puedeActualizarLaTasa 1 true false = false := by decide

/-- `innumerado-tras-177-13`: "El crecimiento nominal del gasto permanente del Gobierno Central y otras
funciones del Estado, estará sujeto a los límites de crecimiento del gasto primario". Se aplica la
misma tasa a la base del gasto permanente. -/
def crecimientoPermanenteValido (permanenteAnterior permanente tasa : Nat) : Bool :=
  decide (permanente ≤ permanenteAnterior + limiteDeModificacion permanenteAnterior tasa)

example : crecimientoPermanenteValido 15000 15525 350 = true := by decide
example : crecimientoPermanenteValido 15000 15526 350 = false := by decide

/-! ## Seguridad social y fondo de estabilización -/

/-- `innumerado-tras-177-14`: la normativa de los consejos directivos con impacto fiscal directo debe "tener
previamente el dictamen favorable emitido por el ente rector de las finanzas públicas", y para crear
o ampliar beneficios "se deberá disponer de una fuente de financiamiento específica y diferente a los
recursos del Presupuesto General del Estado." -/
def normaDeSeguridadSocialValida (impactoFiscalDirecto dictamenFavorable creaBeneficio
    fuentePropia : Bool) : Bool :=
  (!impactoFiscalDirecto || dictamenFavorable) && (!creaBeneficio || fuentePropia)

/-- El dictamen no suple la fuente propia de un beneficio nuevo. -/
theorem beneficio_exige_fuente_propia (i d : Bool) :
    normaDeSeguridadSocialValida i d true false = false := by simp [normaDeSeguridadSocialValida]

/-- `innumerado-tras-177-15`: los ingresos de recursos naturales no renovables "que superen lo contemplado en el
Presupuesto General del Estado, aprobado por la Asamblea Nacional, luego de descontar las
preasignaciones dispuestas por Ley, se destinarán a la generación de un fondo de estabilización
fiscal". -/
def aporteAlFondo (recaudado presupuestado preasignaciones : Nat) : Nat :=
  recaudado - presupuestado - preasignaciones

/-- Si el petróleo rinde lo presupuestado o menos, el fondo no recibe nada. -/
theorem sin_excedente_no_hay_aporte (r p q : Nat) (h : r ≤ p) : aporteAlFondo r p q = 0 := by
  unfold aporteAlFondo; omega

example : aporteAlFondo 3500 3000 120 = 380 := by decide

/-- Disposición Transitoria Vigésima Séptima (en el consolidado, después del Art. 180): "El fondo de
estabilización iniciará su proceso de acumulación a partir de que se haya alcanzado el cumplimiento
de la regla de deuda y otras obligaciones." -/
def aporteExigible (cumpleLaReglaDeDeuda : Bool) (recaudado presupuestado preasignaciones : Nat) :
    Nat :=
  if cumpleLaReglaDeDeuda then aporteAlFondo recaudado presupuestado preasignaciones else 0

/-- `innumerado-tras-177-15`: "El fondo será único y sus reservas no podrán preasignarse o destinarse para
financiar ningún gasto adicional al presupuesto inicial." Sí sirve para sostener el gasto inicial. -/
def usoDelFondoValido (gastoConElFondo presupuestoInicial : Nat) : Bool :=
  decide (gastoConElFondo ≤ presupuestoInicial)

example : usoDelFondoValido 36001 36000 = false := by decide

end LeyesEcuador.Coplafip
