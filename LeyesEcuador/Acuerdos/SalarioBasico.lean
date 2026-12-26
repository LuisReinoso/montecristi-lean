import LeyesEcuador.Constitucion.Jerarquia

/-!
# Salario básico unificado

Autor: Daniel Sánchez

El Art. 328 de la Constitución manda que "El Estado fijará y revisará
anualmente el salario básico establecido en la ley". Lo fija cada año un
acuerdo del Ministerio del Trabajo, que en el Art. 425 tiene rango de
`acuerdo`. Es un dato, no una regla: aquí se registra con su fuente.
-/

namespace LeyesEcuador.Acuerdos

open Constitucion

/-- Salario básico unificado del trabajador en general, por año, en centavos.

* 2024: US$ 460. Acuerdo Ministerial MDT-2023-175, R.O.-S. 466, 28-XII-2023.
* 2025: US$ 470. Acuerdo Ministerial MDT-2024-300, 17-XII-2024.
* 2026: US$ 482. Acuerdo Ministerial MDT-2025-195, R.O.-S. 187, 18-XII-2025.
* 2027: sin acuerdo publicado hasta el 24-XII-2026. El Decreto Ejecutivo 538 (R.O.-3S. 419, 30-XI-2026)
  dispone que sea de US$ 500 (ver `CodigoTrabajo/PoliticaSalarial.lean`). -/
def salarioBasico : Nat → Option Centavos
  | 2024 => some (usd 460)
  | 2025 => some (usd 470)
  | 2026 => some (usd 482)
  | _ => none

/-- El acuerdo que fija el salario básico de 2026. -/
def acuerdoMDT2025195 : Norma :=
  { nombre := "Acuerdo Ministerial MDT-2025-195", rango := .acuerdo }

end LeyesEcuador.Acuerdos
