import LeyesEcuador.COGEP.TiposDeProceso

/-!
# Procedimiento de las acciones tributarias (COGEP, Arts. 320, 321 y 322)

Autor: Daniel Sánchez

En qué procedimiento se tramita cada acción contencioso tributaria. La Ley Orgánica Reformatoria al
Código Tributario (R.O.-9S. 392, 19-X-2026) eliminó el numeral 8 del Art. 320 y la salvedad del
numeral 1 del Art. 322: la décima excepción a la coactiva del Art. 316 (nulidad del auto de pago o
del procedimiento por falsificación del título) pasó de las impugnaciones, en procedimiento
ordinario, a las acciones especiales, en procedimiento sumario. El Art. 321 llama ahora "otras
acciones" a las antes directas.

El texto nuevo se cita de `data/reformas/cogep.txt` (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COGEP

/-- Grupos de acciones contencioso tributarias (Arts. 320 a 322). -/
inductive AccionTributaria where
  /-- Art. 320: impugnación. -/
  | impugnacion
  /-- Art. 321: pago indebido, en exceso o de lo debidamente pagado. -/
  | pagoIndebido
  /-- Art. 322: acciones especiales. -/
  | especial
  deriving Repr, DecidableEq

/-- Art. 320: "Estas acciones se ejercerán en procedimiento ordinario." Art. 321: "Estas acciones
se tramitarán en procedimiento ordinario." Art. 322: "Estas acciones se tramitarán en
procedimiento sumario." -/
def AccionTributaria.procedimiento : AccionTributaria → Procedimiento
  | .impugnacion | .pagoIndebido => .ordinario
  | .especial => .sumario

/-- Art. 322, numeral 1: son acciones especiales "Las excepciones a la coactiva."

Grupo al que pertenece la excepción `numero` del Art. 316. Antes de la reforma la décima era una
impugnación. -/
def accionDeLaExcepcion (conReforma : Bool) (numero : Nat) : AccionTributaria :=
  if !conReforma && decide (numero = 10) then .impugnacion else .especial

/-- La reforma cambió de procedimiento a la décima excepción y a ninguna otra. -/
theorem solo_cambia_la_decima (n : Nat) :
    (accionDeLaExcepcion true n).procedimiento ≠ (accionDeLaExcepcion false n).procedimiento ↔
      n = 10 := by
  by_cases h : n = 10 <;> simp [accionDeLaExcepcion, AccionTributaria.procedimiento, h]

/-- Desde la reforma todas las excepciones a la coactiva van por la vía sumaria. -/
theorem excepciones_en_sumario (n : Nat) :
    (accionDeLaExcepcion true n).procedimiento = .sumario := by
  simp [accionDeLaExcepcion, AccionTributaria.procedimiento]

/-- El cambio de vía no le quita tiempo a la administración: el sector público contesta en treinta
días en los dos procedimientos (Arts. 291 y 333). -/
theorem la_administracion_contesta_igual (n : Nat) :
    terminoParaContestar (accionDeLaExcepcion true n).procedimiento .sectorPublico =
      terminoParaContestar (accionDeLaExcepcion false n).procedimiento .sectorPublico := by
  by_cases h : n = 10 <;>
    simp [accionDeLaExcepcion, AccionTributaria.procedimiento, terminoParaContestar,
      terminoContestacionSumario, h]

end LeyesEcuador.COGEP
