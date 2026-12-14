import LeyesEcuador.Constitucion.Jerarquia
import LeyesEcuador.Constitucion.Trabajo
import LeyesEcuador.CodigoTrabajo.Principios

/-!
# Ámbito y principios (Ley Orgánica de Defensa del Consumidor, Art. 1)

Autor: Daniel Sánchez

El Art. 1 dice dos cosas que se pueden comprobar: la ley, por ser orgánica,
prevalece sobre las leyes ordinarias, y en caso de duda se aplica en el sentido
más favorable al consumidor. La primera se prueba con la jerarquía del
Art. 425 de la Constitución (`Jerarquia.lean`). La segunda es la misma regla
que el Art. 326.3 de la Constitución da a los trabajadores, aplicada al
consumidor (I-1302).

Fuente: Ley Orgánica de Defensa del Consumidor, Ley 21, R.O.-S. 116,
10-VII-2000, texto consolidado de Lexis con última reforma del 11-II-2022 (ver
`docs/fuentes.md`).
-/

namespace LeyesEcuador.DefensaConsumidor

open Constitucion

/-- La Ley Orgánica de Defensa del Consumidor, con rango de ley orgánica. -/
def lodc : Norma :=
  { nombre := "Ley Orgánica de Defensa del Consumidor (Ley 21, 2000)"
    rango := .leyOrganica }

/-- Art. 1: "sus normas por tratarse de una Ley de carácter orgánico,
prevalecerán sobre las disposiciones contenidas en leyes ordinarias."

Lo mismo resulta del Art. 425 de la Constitución: frente a cualquier ley
ordinaria que no sea un tratado de derechos humanos, prevalece esta ley. -/
theorem lodc_prevalece_sobre_ley_ordinaria (n : Norma) (hr : n.rango = .leyOrdinaria)
    (hd : n.ddhhMasFavorable = false) : prevaleciente lodc n = some lodc := by
  obtain ⟨nombre, rango, ddhh⟩ := n
  simp only at hr hd
  subst hr hd
  simp [prevaleciente, lodc, Rango.superior, Rango.lugar]

/-- El Código del Trabajo es ley ordinaria (I-07): en un conflicto entre los
dos, se aplica esta ley. -/
theorem lodc_prevalece_sobre_codigo_trabajo :
    prevaleciente lodc CodigoTrabajo.codigoTrabajo = some lodc :=
  lodc_prevalece_sobre_ley_ordinaria _ rfl rfl

/-- Y la Constitución prevalece sobre esta ley. -/
theorem constitucion_prevalece_lodc :
    prevaleciente constitucion lodc = some constitucion :=
  constitucion_prevalece lodc (by decide) rfl

/-- Art. 1: "En caso de duda en la interpretación de esta Ley, se la aplicará
en el sentido más favorable al consumidor." Cada lectura posible se mide por
lo que recibe el consumidor, en centavos, y se aplica la que más le da
(I-1302). Es la misma función que el Art. 326.3 de la Constitución usa para
los trabajadores. -/
abbrev aplicacionProConsumidor : List Centavos → Centavos := masFavorable

/-- La lectura aplicada da al consumidor al menos lo que da cualquier otra. -/
theorem pro_consumidor_le {x : Centavos} {lecturas : List Centavos} (h : x ∈ lecturas) :
    x ≤ aplicacionProConsumidor lecturas :=
  le_masFavorable h

/-- El principio elige entre las lecturas posibles; no inventa otra. -/
theorem pro_consumidor_mem {lecturas : List Centavos} (h : lecturas ≠ []) :
    aplicacionProConsumidor lecturas ∈ lecturas :=
  masFavorable_mem h

/-- Dos lecturas de una devolución: US$ 80 o US$ 100. Se aplica la segunda. -/
example : aplicacionProConsumidor [usd 80, usd 100] = usd 100 := by decide

end LeyesEcuador.DefensaConsumidor
