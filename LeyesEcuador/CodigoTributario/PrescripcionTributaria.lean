import LeyesEcuador.CodigoTributario.PlazosTributarios
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Prescripción (Código Tributario, Arts. 55, 56, el innumerado tras el 56, 305, 340 y 341)

Autor: Daniel Sánchez

La acción de cobro prescribe en cinco años (Art. 55); la acción de pago
indebido, en tres años desde el pago (Art. 305); la acción por contravenciones
y faltas reglamentarias, en tres años desde que se cometieron (Art. 340); y las
penas pecuniarias, en cinco años desde que se ejecutorió la resolución (Art.
341). Los plazos de años se cuentan con el Art. 12 (`Plazos.lean`): vencen el
día equivalente, con prórroga al siguiente día hábil.

El Código dice qué interrumpe la prescripción, no qué pasa después. El modelo
hace correr un plazo nuevo y completo desde el acto que la interrumpe (I-405).
La prescripción está cumplida desde el día siguiente al último día del plazo.

El Art. 56 exceptúa "lo preceptuado en el artículo 247", que el COGEP derogó en
2015 junto con los Arts. 229 a 278; la excepción ya no tiene contenido y el
modelo no la considera.
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Art. 55: desde cuándo corre -/

/-- De dónde viene la obligación cuyo cobro prescribe (Art. 55). -/
inductive OrigenDelCobro where
  /-- Obligación declarada a tiempo y completa: corre desde que fue exigible. -/
  | exigible (desde : Fecha)
  /-- Declaración incompleta o no presentada: corre desde el día en que debió
  presentarse. -/
  | sinDeclaracionCompleta (debioPresentarse : Fecha)
  /-- Cuota de una facilidad de pago: corre desde su vencimiento. -/
  | cuota (vencimiento : Fecha)
  /-- Obligación determinada por la administración: corre desde que el acto
  quedó firme o se ejecutorió la resolución o sentencia. -/
  | determinada (firmeOEjecutoriada : Fecha)
  deriving Repr, DecidableEq

/-- Art. 55: "prescribirá en el plazo de cinco años, contados desde la fecha en
que fueron exigibles; o desde aquella en que debió presentarse la
correspondiente declaración, si ésta resultare incompleta o si no se la hubiere
presentado."

Art. 55: "Cuando se conceda facilidades para el pago, la prescripción operará
respecto de cada cuota o dividendo, desde su respectivo vencimiento."

Art. 55: "contados a partir de la fecha en que el acto de determinación se
convierta en firme, o desde la fecha en que cause ejecutoria la resolución
administrativa o la sentencia judicial". -/
def inicioDePrescripcion : OrigenDelCobro → Fecha
  | .exigible f | .sinDeclaracionCompleta f | .cuota f | .determinada f => f

/-- Años de prescripción de la acción de cobro (Art. 55). -/
def aniosPrescripcionCobro : Nat := 5

/-! ## Art. 56: interrupción -/

/-- Art. 56: "No se tomará en cuenta la interrupción por la citación del auto
de pago cuando la ejecución hubiere dejado de continuarse por más de dos años"
salvo "por afianzamiento de las obligaciones tributarias discutidas."

`ultimaActuacion` es la última actuación de la ejecución. -/
def citacionInterrumpe (ultimaActuacion hoy : Fecha) (afianzada : Bool) : Bool :=
  afianzada || hoy.noDespues (sumarAnios ultimaActuacion 2)

/-- Art. 56: "La prescripción se interrumpe por el reconocimiento expreso o
tácito de la obligación por parte del deudor o con la citación legal del auto
de pago."

Fecha desde la que corre el plazo: el inicio, o el último acto que la
interrumpió y cuenta (I-405). `interrupciones` va en orden de fecha. Un acto
posterior al vencimiento no interrumpe un plazo que ya terminó. Si el deudor
reconoce la deuda después, renuncia a la prescripción, y eso queda fuera de esta
función. -/
def inicioEfectivo (feriados : List Fecha) (inicio : Fecha) (interrupciones : List Fecha) :
    Fecha :=
  interrupciones.foldl
    (fun desde i =>
      if desde.noDespues i
          && i.noDespues (vencimientoEnAnios feriados desde aniosPrescripcionCobro) then i
      else desde)
    inicio

/-- Último día del plazo de prescripción de la acción de cobro. -/
def finPrescripcionCobro (feriados : List Fecha) (origen : OrigenDelCobro)
    (interrupciones : List Fecha) : Fecha :=
  vencimientoEnAnios feriados (inicioEfectivo feriados (inicioDePrescripcion origen) interrupciones)
    aniosPrescripcionCobro

/-- La acción de cobro ya prescribió el día `hoy`. -/
def cobroPrescrito (feriados : List Fecha) (origen : OrigenDelCobro)
    (interrupciones : List Fecha) (hoy : Fecha) : Bool :=
  !(hoy.noDespues (finPrescripcionCobro feriados origen interrupciones))

/-- Art. 55: "La prescripción debe ser alegada expresamente por quien pretende
beneficiarse de ella, el juez o autoridad administrativa no podrá declararla de
oficio." -/
def declararPrescripcion (feriados : List Fecha) (origen : OrigenDelCobro)
    (interrupciones : List Fecha) (hoy : Fecha) (alegada : Bool) : Bool :=
  alegada && cobroPrescrito feriados origen interrupciones hoy

/-- Sin alegación no hay declaración de prescripción, aunque el plazo haya
pasado. -/
theorem sin_alegacion_no_se_declara (fer : List Fecha) (o : OrigenDelCobro)
    (i : List Fecha) (h : Fecha) : declararPrescripcion fer o i h false = false := rfl

/-- Una interrupción nunca hace correr el plazo desde antes del inicio. -/
theorem interrupcion_no_retrocede (fer : List Fecha) (inicio : Fecha) (is : List Fecha) :
    inicio.clave ≤ (inicioEfectivo fer inicio is).clave := by
  induction is generalizing inicio with
  | nil => exact Nat.le_refl _
  | cons i r ih =>
    simp only [inicioEfectivo, List.foldl] at *
    split
    · rename_i h
      simp only [Bool.and_eq_true, Fecha.noDespues, decide_eq_true_eq] at h
      exact Nat.le_trans h.1 (ih i)
    · exact ih inicio

/-- Una obligación exigible desde el 3 de marzo de 2021 prescribe al terminar
el martes 3 de marzo de 2026: el 4 ya está prescrita, el 3 todavía no. -/
example : cobroPrescrito [] (.exigible ⟨2021, 3, 3⟩) [] ⟨2026, 3, 4⟩ = true := by decide

example : cobroPrescrito [] (.exigible ⟨2021, 3, 3⟩) [] ⟨2026, 3, 3⟩ = false := by decide

/-- Si el último día cae en domingo (1 de marzo de 2026), se prorroga al lunes:
el 2 de marzo todavía no ha prescrito. -/
example : cobroPrescrito [] (.exigible ⟨2021, 3, 1⟩) [] ⟨2026, 3, 2⟩ = false := by decide

/-- La citación del auto de pago el 10 de enero de 2024 hace correr el plazo de
nuevo: en 2026 la acción no ha prescrito. -/
example : cobroPrescrito [] (.exigible ⟨2021, 3, 3⟩) [⟨2024, 1, 10⟩] ⟨2026, 3, 4⟩ = false := by
  decide

/-- Una obligación de 2015 prescribió en 2020: citar el auto de pago en 2023 no la
revive. -/
example : cobroPrescrito [] (.exigible ⟨2015, 3, 3⟩) [⟨2023, 1, 10⟩] ⟨2026, 3, 4⟩ = true := by
  decide

/-- Una ejecución parada desde el 1 de junio de 2023 ya no cuenta como
interrupción el 2 de junio de 2025, salvo que la obligación esté afianzada. -/
example : citacionInterrumpe ⟨2023, 6, 1⟩ ⟨2025, 6, 2⟩ false = false := by decide

example : citacionInterrumpe ⟨2023, 6, 1⟩ ⟨2025, 6, 2⟩ true = true := by decide

/-! ## Innumerado tras el Art. 56: deudas de recuperación onerosa -/

/-- Innumerado tras el Art. 56 (`innumerado-tras-56-1`): "Se podrá declarar
masivamente la extinción de las obligaciones que sean de hasta un (1) salario
básico unificado (SBU), siempre y cuando a la fecha de la emisión de la
respectiva resolución de extinción, se hayan cumplido los plazos de
prescripción de la acción de cobro". -/
def extinguibleMasivamente (monto sbu : Centavos) (prescripcionCumplida : Bool) : Bool :=
  decide (monto ≤ sbu) && prescripcionCumplida

/-- Innumerado tras el Art. 56 (`innumerado-tras-56-1`): "El monto definido
para cada deuda no podrá ser superior en ningún caso a un (1) salario básico
unificado (SBU)." Monto que fija la administración, acotado al salario. -/
def montoDeRecuperacionOnerosa (fijado sbu : Centavos) : Centavos := min fijado sbu

theorem recuperacion_onerosa_hasta_un_sbu (f s : Centavos) :
    montoDeRecuperacionOnerosa f s ≤ s := Nat.min_le_right _ _

/-- En 2026 (salario de US$ 482), una deuda prescrita de US$ 480 puede
extinguirse de forma masiva; una de US$ 500, no. -/
example : (Acuerdos.salarioBasico 2026).map (extinguibleMasivamente (usd 480) · true) = some true := by
  decide

example : (Acuerdos.salarioBasico 2026).map (extinguibleMasivamente (usd 500) · true) = some false := by
  decide

/-! ## Art. 305: pago indebido o en exceso -/

/-- Art. 305: "La acción de pago indebido o del pago en exceso prescribirá en
el plazo de tres años, contados desde la fecha del pago. La prescripción se
interrumpirá con la presentación del reclamo o de la demanda, en su caso."

Si se presentó el reclamo o la demanda (`reclamo`) dentro del plazo, la acción
no prescribe mientras se tramita (`enTramite`); terminado el trámite, valen los
tres años nuevos desde el reclamo (I-426). -/
def pagoIndebidoPrescrito (feriados : List Fecha) (pago : Fecha) (reclamo : Option Fecha)
    (enTramite : Bool) (hoy : Fecha) : Bool :=
  let fin := vencimientoEnAnios feriados pago 3
  match reclamo with
  | some r =>
    !(r.noDespues fin && (enTramite || hoy.noDespues (vencimientoEnAnios feriados r 3)))
  | none => !(hoy.noDespues fin)

/-- El reclamo presentado a tiempo impide la prescripción mientras está en trámite. -/
theorem reclamo_a_tiempo (fer : List Fecha) (p r h : Fecha)
    (hr : r.noDespues (vencimientoEnAnios fer p 3) = true) :
    pagoIndebidoPrescrito fer p (some r) true h = false := by
  simp [pagoIndebidoPrescrito, hr]

/-- Un pago del 15 de julio de 2023 se puede reclamar hasta el 15 de julio de
2026 (miércoles). -/
example : pagoIndebidoPrescrito [] ⟨2023, 7, 15⟩ none false ⟨2026, 7, 15⟩ = false := by decide

example : pagoIndebidoPrescrito [] ⟨2023, 7, 15⟩ none false ⟨2026, 7, 16⟩ = true := by decide

/-- Un reclamo de 2010 que ya terminó no mantiene viva la acción en 2026. -/
example : pagoIndebidoPrescrito [] ⟨2010, 5, 17⟩ (some ⟨2010, 6, 1⟩) false ⟨2026, 5, 17⟩ = true := by
  decide

/-! ## Arts. 340 y 341: infracciones y penas -/

/-- Art. 340: "Las acciones por las contravenciones y faltas reglamentarias
prescribirán en tres años contados, desde que fueron cometidas." -/
def accionPorInfraccionPrescrita (feriados : List Fecha) (cometida hoy : Fecha) : Bool :=
  !(hoy.noDespues (vencimientoEnAnios feriados cometida 3))

/-- Art. 341: "Las penas pecuniarias, prescribirán en cinco años contados desde
la fecha en la que se ejecutoríe la resolución o sentencia que la imponga y se
interrumpirá por la citación del auto de pago, en la misma forma que las
obligaciones tributarias." -/
def penaPecuniariaPrescrita (feriados : List Fecha) (ejecutoria : Fecha)
    (citaciones : List Fecha) (hoy : Fecha) : Bool :=
  !(hoy.noDespues (vencimientoEnAnios feriados (inicioEfectivo feriados ejecutoria citaciones) 5))

/-- La pena pecuniaria tarda en prescribir lo mismo que la acción de cobro de
una obligación ejecutoriada ese día. -/
theorem pena_como_cobro (fer : List Fecha) (e : Fecha) (c : List Fecha) (h : Fecha) :
    penaPecuniariaPrescrita fer e c h = cobroPrescrito fer (.determinada e) c h := rfl

/-- Una contravención del 3 de febrero de 2023 ya no se puede sancionar el 4 de
febrero de 2026. -/
example : accionPorInfraccionPrescrita [] ⟨2023, 2, 3⟩ ⟨2026, 2, 4⟩ = true := by decide

end LeyesEcuador.CodigoTributario
