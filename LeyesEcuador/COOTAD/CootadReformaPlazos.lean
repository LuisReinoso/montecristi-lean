import LeyesEcuador.CodigoCivil.Plazos

/-!
# Plazos para aplicar la reforma de 2026 (Ley Orgánica Reformatoria del COOTAD)

Autor: Daniel Sánchez

La ley se publicó y entró en vigor el 9 de diciembre de 2026 (R.O.-3S. 425). Su disposición general
cuarta y sus transitorias primera y tercera a novena dan plazos a los gobiernos autónomos
descentralizados (GAD) y al SERCOP. Este módulo los convierte en fechas.

Los plazos en días corren en días de calendario, con feriados (I-740). Las disposiciones no son
artículos del Código: se describen sin comillas y su texto está en las páginas 49 a 53 del
suplemento (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COOTAD

open LeyesEcuador.CodigoCivil (Fecha diasEntre finPlazoMeses)

/-- Publicación y vigencia de la reforma. -/
def publicacionDeLaReforma : Fecha := ⟨2026, 12, 9⟩

/-- Tareas con plazo que deja la reforma. -/
inductive TareaDeLaReforma where
  /-- General cuarta: catastro digital de obras sujetas a contribución de mejoras. -/
  | catastroDeObras
  /-- Transitoria tercera: plan institucional de servicios electrónicos. -/
  | planDeServiciosElectronicos
  /-- Transitoria séptima: el SERCOP actualiza los pliegos con la preferencia local. -/
  | pliegosDelSercop
  /-- Transitoria sexta: el SERCOP habilita el registro de obras paralizadas. -/
  | registroDeObrasParalizadas
  /-- Transitoria primera: adecuar ordenanzas y reglamentos. -/
  | adecuarOrdenanzas
  /-- Transitoria cuarta: ordenanza de infraestructura de telecomunicaciones. -/
  | ordenanzaDeTelecomunicaciones
  /-- Transitoria quinta: ordenanza de venta directa a arrendatarios y posesionarios. -/
  | ordenanzaDeVentaDirecta
  /-- Transitoria novena: planes de seguridad y convivencia ciudadana. -/
  | planesDeSeguridad
  /-- Transitoria octava: transmitir y publicar las sesiones. -/
  | transmisionDeSesiones
  /-- Transitoria tercera: servicios electrónicos en funcionamiento. -/
  | serviciosElectronicos
  deriving DecidableEq, Repr

/-- Un plazo en días o en meses. -/
inductive PlazoDeLaReforma where
  | dias (n : Nat)
  | meses (n : Nat)
  deriving DecidableEq, Repr

/-- Plazo de cada tarea, contado desde la publicación. -/
def TareaDeLaReforma.plazo : TareaDeLaReforma → PlazoDeLaReforma
  | .catastroDeObras | .planDeServiciosElectronicos | .pliegosDelSercop => .dias 90
  | .registroDeObrasParalizadas => .dias 120
  | .adecuarOrdenanzas | .ordenanzaDeTelecomunicaciones | .ordenanzaDeVentaDirecta => .dias 180
  | .planesDeSeguridad => .dias 270
  | .transmisionDeSesiones => .meses 12
  | .serviciosElectronicos => .meses 18

/-- Último día para cumplir cada tarea. -/
def TareaDeLaReforma.ultimoDia : TareaDeLaReforma → Fecha
  | .catastroDeObras | .planDeServiciosElectronicos | .pliegosDelSercop => ⟨2027, 3, 9⟩
  | .registroDeObrasParalizadas => ⟨2027, 4, 8⟩
  | .adecuarOrdenanzas | .ordenanzaDeTelecomunicaciones | .ordenanzaDeVentaDirecta => ⟨2027, 6, 7⟩
  | .planesDeSeguridad => ⟨2027, 9, 5⟩
  | .transmisionDeSesiones => ⟨2027, 12, 9⟩
  | .serviciosElectronicos => ⟨2028, 6, 9⟩

/-- `f` es el último día de un plazo que empezó el día de la publicación. -/
def venceEl (f : Fecha) : PlazoDeLaReforma → Bool
  | .dias n => f.valida && decide (diasEntre publicacionDeLaReforma f = n)
  | .meses n => decide (finPlazoMeses publicacionDeLaReforma n = f)

/-- Cada fecha de la tabla sale del plazo que fija la ley. -/
theorem fechas_correctas (t : TareaDeLaReforma) : venceEl t.ultimoDia t.plazo = true := by
  cases t <;> decide

/-- Los servicios electrónicos son lo último en vencer: ninguna otra tarea tiene más tiempo. -/
theorem servicios_electronicos_al_final (t : TareaDeLaReforma) :
    t.ultimoDia.ordinal ≤ TareaDeLaReforma.serviciosElectronicos.ultimoDia.ordinal := by
  cases t <;> decide

end LeyesEcuador.COOTAD
