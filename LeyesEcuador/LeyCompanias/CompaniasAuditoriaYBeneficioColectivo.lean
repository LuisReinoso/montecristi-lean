import LeyesEcuador.LeyCompanias.CompaniasDeberesDelAdministrador
import LeyesEcuador.LeyCompanias.CompaniasDisolucionYLiquidacion

/-!
# Auditores externos y sociedades de beneficio e interés colectivo (Ley de Compañías, Arts. 325, 326 y 328 e innumerados tras el Art. 329)

Autor: Daniel Sánchez

Quién no puede auditar a una compañía y por cuánto tiempo, la sanción por no contratar auditor, y las
mayorías, plazos e incentivos de la categoría de beneficio e interés colectivo (B.I.C.).
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Auditoría externa (Arts. 325, 326 y 328) -/

/-- Lo que sigue a no contratar auditoría externa. -/
inductive SancionPorFaltaDeAuditor where
  | ninguna
  | multa
  | intervencion
  deriving Repr, DecidableEq

/-- Art. 325: quien no contrata "sin causa justificada" recibe la multa del Art. 457. "En caso de persistir el incumplimiento, la
Superintendencia ordenará la intervención de la compañía." -/
def sancionPorFaltaDeAuditor (causaJustificada persiste : Bool) : SancionPorFaltaDeAuditor :=
  if causaJustificada then .ninguna else if persiste then .intervencion else .multa

/-- Art. 326: no audita quien "hubiese prestado servicios diferentes a los de auditoría externa a la compañía auditada, en el año
inmediatamente anterior", y nadie puede auditar "por más de cinco años consecutivos respecto del mismo sujeto de auditoría."
`aniosDesdeOtroServicio` son años completos; `none`: nunca prestó otro servicio. `aniosSeguidos` son los ya auditados. -/
def puedeContratarseComoAuditor (aniosDesdeOtroServicio : Option Nat) (aniosSeguidos : Nat) : Bool :=
  (match aniosDesdeOtroServicio with
    | none => true
    | some a => decide (1 ≤ a)) && decide (aniosSeguidos < 5)

example : puedeContratarseComoAuditor none 4 = true ∧ puedeContratarseComoAuditor none 5 = false := by decide
example : puedeContratarseComoAuditor (some 0) 0 = false := by decide

/-- Art. 326: "el auditor externo no podrá, dentro del año siguiente a la terminación de su contrato, prestar ningún otro servicio
a la compañía auditada." -/
def exauditorPuedePrestarOtroServicio (aniosDesdeElFinDelContrato : Nat) : Bool :=
  decide (1 ≤ aniosDesdeElFinDelContrato)

/-- Relación del auditor con la compañía o con la Superintendencia. -/
structure RelacionDelAuditor where
  /-- Empleado, contador, comisario, asesor, perito o consultor de la compañía. -/
  trabajaParaLaCompania : Bool
  administradorOSocio : Bool
  parentescoConAdministradorOSocio : Parentesco
  /-- Porcentaje de la firma que tienen los administradores, socios y sus parientes, juntos. -/
  porcentajeDelGrupoEnLaFirma : Nat
  elGrupoAdministraLaFirma : Bool
  domicilioOSucursalEnElEcuador : Bool
  /-- Años desde que él dejó la Superintendencia: `none` si nunca trabajó allí; `some none` si sigue. -/
  superintendencia : Option (Option Nat)
  parentescoConExfuncionarioReciente : Parentesco

/-- Art. 328: no pueden auditar los empleados y asesores de la compañía, sus administradores y socios, "El cónyuge, conviviente
legalmente reconocido o cualquier pariente dentro del cuarto grado de consanguinidad o segundo de afinidad" de estos, la firma
en la que ellos sean dueños "del cincuenta y uno por ciento o más" o la administren, quien no tenga domicilio o sucursal en el país,
ni los funcionarios de la Superintendencia "durante los siguientes cinco años de su desvinculación", con sus parientes. -/
def puedeSerAuditorExterno (r : RelacionDelAuditor) : Bool :=
  !r.trabajaParaLaCompania && !r.administradorOSocio &&
    !parienteCercano r.parentescoConAdministradorOSocio &&
    decide (r.porcentajeDelGrupoEnLaFirma < 51) && !r.elGrupoAdministraLaFirma &&
    r.domicilioOSucursalEnElEcuador &&
    (match r.superintendencia with
      | none => true
      | some none => false
      | some (some a) => decide (5 ≤ a)) &&
    !parienteCercano r.parentescoConExfuncionarioReciente

example : puedeSerAuditorExterno ⟨false, false, .ninguno, 0, false, true, some (some 4), .ninguno⟩ = false := by decide
example : puedeSerAuditorExterno ⟨false, false, .ninguno, 0, false, true, some (some 5), .ninguno⟩ = true := by decide
example : puedeSerAuditorExterno ⟨false, false, .afinidad 2, 0, false, true, none, .ninguno⟩ = false := by decide

/-! ## Beneficio e interés colectivo: entrada y salida -/

/-- `innumerado-tras-329-3`: para adoptar la categoría "será necesaria una aprobación que represente las dos terceras partes del capital
social." -/
def adoptaCategoriaBIC (aFavor capitalSocial : Nat) : Bool := alMenos 2 3 aFavor capitalSocial

/-- `innumerado-tras-329-22`: para dejarla bastan "las dos terceras partes del capital social que hubiere concurrido a la reunión." -/
def dejaCategoriaBIC (aFavor capitalConcurrente : Nat) : Bool := alMenos 2 3 aFavor capitalConcurrente

/-- Entrar es más difícil que salir: con 50 de 100 a favor en una junta de 60 se sale, pero no se habría entrado. -/
example : dejaCategoriaBIC 50 60 = true ∧ adoptaCategoriaBIC 50 100 = false := by decide

/-- Quien reúne los votos para entrar los tiene también para salir. -/
theorem entrar_implica_poder_salir (f p c : Nat) (hp : p ≤ c) (h : adoptaCategoriaBIC f c = true) :
    dejaCategoriaBIC f p = true := by
  simp only [adoptaCategoriaBIC, dejaCategoriaBIC, alMenos, decide_eq_true_eq] at *
  omega

/-- `innumerado-tras-329-23`: si la Superintendencia le quita la categoría, la compañía modifica sus estatutos "dentro del lapso de seis
meses. En caso de incumplimiento de este plazo, podrá ser declarada disuelta". Meses completos. -/
def puedeDisolversePorNoReformar (reformo : Bool) (meses : Nat) : Bool := !reformo && decide (6 ≤ meses)

example : puedeDisolversePorNoReformar false 5 = false ∧ puedeDisolversePorNoReformar false 6 = true := by decide

/-! ## Incentivos e informe -/

/-- `innumerado-tras-329-5`: los beneficios piden acreditar "por cinco ejercicios económicos consecutivos, la generación de un impacto
positivo". Cada ejercicio, del más reciente al más antiguo, va con `true` si está acreditado. -/
def tieneIncentivosBIC (ejerciciosAcreditados : List Bool) : Bool :=
  decide (5 ≤ (ejerciciosAcreditados.takeWhile id).length)

example : tieneIncentivosBIC [true, true, true, true, true] = true := by decide
example : tieneIncentivosBIC [true, true, false, true, true, true] = false := by decide

/-- `innumerado-tras-329-5`: "una reducción del 50% en el pago de contribuciones societarias a la Superintendencia de Compañías, Valores y
Seguros." -/
def contribucionBIC (contribucion : Nat) (ejerciciosAcreditados : List Bool) : Nat :=
  if tieneIncentivosBIC ejerciciosAcreditados then contribucion - porcentaje 50 contribucion else contribucion

example : contribucionBIC (usd 1000) [true, true, true, true, true] = usd 500 := by decide
example : contribucionBIC (usd 1000) [true, true, true, true] = usd 1000 := by decide

/-- `innumerado-tras-329-5`: "tendrán prioridad en procesos de contratación pública cuando exista una paridad de precios con la oferta de
otros participantes." Solo desempata; no vence a una oferta más barata. -/
def ganaLaContratacion (precioBIC precioRival : Nat) (tieneIncentivo : Bool) : Bool :=
  decide (precioBIC < precioRival) || (tieneIncentivo && precioBIC == precioRival)

example : ganaLaContratacion 100 100 true = true ∧ ganaLaContratacion 101 100 true = false := by decide

/-- `innumerado-tras-329-18`: el informe de impacto está a disposición de los socios "por lo menos ocho días antes por la Junta General, que lo
conocerá y aprobará." -/
def informeDeImpactoATiempo (diasAntesDeLaJunta : Nat) : Bool := decide (8 ≤ diasAntesDeLaJunta)

/-- `innumerado-tras-329-19`: el informe se publica "en el transcurso de 15 días contado a partir de su conocimiento y aprobación por la junta
general". -/
def informeDeImpactoPublicadoATiempo (diasDesdeLaAprobacion : Nat) : Bool := decide (diasDesdeLaAprobacion ≤ 15)

example : informeDeImpactoATiempo 7 = false ∧ informeDeImpactoPublicadoATiempo 15 = true := by decide

end LeyesEcuador.LeyCompanias
