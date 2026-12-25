import LeyesEcuador.FuncionLegislativa.LoflMayorias
import LeyesEcuador.Constitucion.FinanzasPublicas
import LeyesEcuador.Constitucion.Jerarquia

/-!
# Presupuesto General del Estado y tratados (Ley Orgánica de la Función Legislativa, Arts. 102 a 109)

Autor: Daniel Sánchez

Cuándo llega la proforma, con qué votos la observa la Asamblea, quién gana si no
hay acuerdo y qué tratados necesitan aprobación. La Constitución (Arts. 294, 295,
419 y 420) fija casi todas las reglas; esta ley agrega la mayoría para aprobar u
observar la proforma, la mayoría para los tratados y los plazos de las comisiones.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Arts. 102 y 103: proforma -/

/-- Art. 102: la proforma se presenta "durante los primeros noventa días de su gestión y, en los
años siguientes, sesenta días antes del inicio del año fiscal respectivo". En el primer año `dias`
cuenta desde la posesión; en los demás, lo que falta para el año fiscal. -/
def proformaATiempo (primerAnio : Bool) (dias : Nat) : Bool :=
  if primerAnio then decide (dias ≤ 90) else decide (60 ≤ dias)

/-- Son los plazos del Art. 294 de la Constitución, en su borde. -/
theorem proforma_como_art294 :
    proformaATiempo true diasParaPresentarPrimerAnio = true ∧
      proformaATiempo true (diasParaPresentarPrimerAnio + 1) = false ∧
      proformaATiempo false diasAntesDelAnioFiscal = true ∧
      proformaATiempo false (diasAntesDelAnioFiscal - 1) = false := by decide

/-- Art. 103: la comisión informa "en el plazo de diez días" y el Pleno decide "en el plazo de
treinta días desde su recepción". Al Pleno le quedan veinte días si la comisión usa los suyos y la
proforma pasa el mismo día por el Consejo. -/
def diasDelPlenoTrasElInforme : Nat := 30 - 10

example : diasDelPlenoTrasElInforme = 20 := by decide

/-- El recorrido de la proforma. -/
structure ProformaLofl where
  /-- Día en que el Pleno votó, contado desde la recepción. -/
  dia : Nat
  votosParaObservar : Nat
  miembros : Nat
  ejecutivoAcepta : Bool
  /-- Día de la ratificación, contado desde la respuesta del Ejecutivo. -/
  diaDeRatificacion : Nat
  votosParaRatificar : Nat
  deriving Repr

/-- Art. 103: el Pleno, "en un solo debate y con la mayoría absoluta de sus miembros deberá
aprobarla u observarla, en el plazo de treinta días desde su recepción". -/
def observaProforma (p : ProformaLofl) : Bool :=
  decide (p.dia ≤ 30) && absolutaLofl p.votosParaObservar p.miembros

/-- Art. 103: con la observación, el Ejecutivo "en el plazo de diez días, podrá aceptar dicha
observación y enviar una nueva propuesta a la Asamblea Nacional, o ratificarse en su propuesta
original". La Asamblea "en los diez días siguientes, podrá ratificar sus observaciones, en un solo
debate, voto favorable de la mayoría calificada de sus integrantes. De lo contrario, entrarán en
vigencia la programación o proforma enviadas en segunda instancia por la Función Ejecutiva." -/
def rigenLasObservaciones (p : ProformaLofl) : Bool :=
  observaProforma p && (p.ejecutivoAcepta
    || (decide (p.diaDeRatificacion ≤ 10) && calificada p.votosParaRatificar p.miembros))

/-- El recorrido, en los términos del modelo del Art. 295 de la Constitución. -/
def aTramiteConstitucional (p : ProformaLofl) : TramiteProforma :=
  { asambleaSePronuncia := decide (p.dia ≤ 30)
    observa := absolutaLofl p.votosParaObservar p.miembros
    ejecutivoAcepta := p.ejecutivoAcepta
    votosRatificar := p.votosParaRatificar
    integrantes := p.miembros }

/-- Si la ratificación llega a tiempo, la ley y la Constitución dan el mismo presupuesto. -/
theorem presupuesto_como_art295 (p : ProformaLofl) (h : p.diaDeRatificacion ≤ 10) :
    rigenLasObservaciones p = prevalecenObservaciones (aTramiteConstitucional p) := by
  simp [rigenLasObservaciones, observaProforma, prevalecenObservaciones, aTramiteConstitucional,
    calificada, h]

/-- Observar pide 77 votos de 151 y sostener lo observado, 101. Con 100 rige la propuesta del
Ejecutivo. -/
example : rigenLasObservaciones ⟨30, 77, 151, false, 10, 101⟩ = true ∧
    rigenLasObservaciones ⟨30, 77, 151, false, 10, 100⟩ = false ∧
    rigenLasObservaciones ⟨30, 77, 151, true, 0, 0⟩ = true ∧
    rigenLasObservaciones ⟨30, 76, 151, true, 0, 0⟩ = false := by decide

/-- Si nadie reúne la mayoría absoluta para aprobar ni para observar, rige la proforma del
Ejecutivo: no hubo pronunciamiento de la Asamblea. -/
theorem sin_mayoria_rige_la_proforma (p : ProformaLofl)
    (h : absolutaLofl p.votosParaObservar p.miembros = false) : rigenLasObservaciones p = false := by
  simp [rigenLasObservaciones, observaProforma, h]

/-- Los plazos de la ley suman los cincuenta días del Art. 295 de la Constitución. -/
theorem tramite_en_cincuenta_dias : 30 + 10 + 10 = diasMaximosTramite := rfl

/-- Art. 103: las observaciones "serán sólo por sectores de ingresos y gastos, sin alterar el monto
global de la proforma". Es `observacionValida`, del Art. 295 de la Constitución: mover 50 millones
entre sectores vale; recortarlos, no. -/
example : observacionValida [usd 300000000, usd 200000000] [usd 250000000, usd 250000000] = true ∧
    observacionValida [usd 300000000, usd 200000000] [usd 250000000, usd 200000000] = false := by decide

/-! ## Arts. 104, 105 y 107: ejecución y presupuesto anterior -/

/-- Art. 104: "aumento del gasto durante la ejecución presupuestaria, requiere la aprobación de la
Asamblea Nacional, dentro del límite establecido por la ley". `limite` es el aumento que la ley
permite; `none` si no fija ninguno. -/
def aumentoDeGastoValido (aumento : Centavos) (limite : Option Centavos) (apruebaLaAsamblea : Bool) : Bool :=
  decide (aumento = 0) || (apruebaLaAsamblea &&
    match limite with
    | none => true
    | some l => decide (aumento ≤ l))

/-- La aprobación de la Asamblea no levanta el límite de la ley. -/
example : aumentoDeGastoValido (usd 200) (some (usd 100)) true = false ∧
    aumentoDeGastoValido (usd 100) (some (usd 100)) true = true ∧
    aumentoDeGastoValido (usd 1) none false = false := by decide

/-- Art. 105: la comisión informa sobre la ejecución semestral "en el plazo de treinta días", y la
falta del informe semestral "facultará a cualquiera de las y los miembros de la Asamblea Nacional a
solicitar la inmediata comparecencia de la ministra o ministro del ramo". -/
def puedePedirComparecenciaPorInforme (presentoInformeSemestral : Bool) : Bool := !presentoInformeSemestral

/-- Qué presupuesto rige. -/
inductive PresupuestoVigente where
  | delAnioAnterior
  | aprobado
  deriving Repr, DecidableEq

/-- Art. 107: "Hasta que se apruebe el presupuesto del año en que se posesiona la Presidenta o
Presidente de la República, regirá el presupuesto del año inmediato anterior." -/
def presupuestoEnAnioDePosesion (yaAprobado : Bool) : PresupuestoVigente :=
  if yaAprobado then .aprobado else .delAnioAnterior

/-- El presupuesto anterior puede regir hasta el 11 de octubre: noventa días para presentar la
proforma desde el 24 de mayo y cincuenta de trámite llevan al día 284 del año. -/
theorem presupuesto_anterior_hasta_octubre :
    diaPosesion + diasParaPresentarPrimerAnio + diasMaximosTramite = 284 := by decide

/-! ## Arts. 108 y 109: tratados -/

/-- Art. 108: los ocho casos son los del Art. 419 de la Constitución (`requiereAprobacionAsamblea`),
y la aprobación "requerirá el voto favorable de la mayoría absoluta de las y los miembros de la
Asamblea Nacional". Antes hace falta "el dictamen previo y vinculante de constitucionalidad expedido
por la Corte Constitucional". -/
def ratificacionAutorizada (c : CasosTratado) (dictamenFavorable : Bool) (votos miembros : Nat) : Bool :=
  !requiereAprobacionAsamblea c || (dictamenFavorable && absolutaLofl votos miembros)

/-- La ley fija la mayoría que el Art. 419 de la Constitución no dice: un tratado de comercio pide
77 votos de 151. -/
example : ratificacionAutorizada ⟨false, false, false, false, false, true, false, false⟩ true 77 151 = true ∧
    ratificacionAutorizada ⟨false, false, false, false, false, true, false, false⟩ true 76 151 = false := by
  decide

/-- Aprobar un tratado que compromete a expedir una ley cuesta lo mismo que aprobar esa ley. El
tratado no abarata la ley. -/
theorem tratado_cuesta_como_ley (v n : Nat)
    (h : ratificacionAutorizada ⟨false, false, true, false, false, false, false, false⟩ true v n = true) :
    absolutaLofl v n = true := by
  simpa [ratificacionAutorizada, requiereAprobacionAsamblea] using h

/-- Art. 108: la Presidencia de la República remite el tratado "en un plazo máximo de diez días
después de que se emita el dictamen previo", y la comisión informa "en el plazo máximo de veinte
días". El artículo no fija plazo para que decida el Pleno. -/
def diasDelTratadoHastaElInforme : Nat := 10 + 20

example : diasDelTratadoHastaElInforme = 30 := by decide

/-- Art. 109: los demás tratados se ratifican sin aprobación, pero "Un tratado sólo podrá ser
ratificado, para su posterior canje o depósito, diez días después de que la Asamblea haya sido
notificada sobre el mismo." -/
def ratificableTrasNotificar (diasDesdeLaNotificacion : Nat) : Bool := decide (10 ≤ diasDesdeLaNotificacion)

/-- Es la espera del Art. 418 de la Constitución. -/
theorem espera_como_la_constitucion (d : Nat) :
    ratificableTrasNotificar d = puedeRatificarTratado d := rfl

end LeyesEcuador.FuncionLegislativa
