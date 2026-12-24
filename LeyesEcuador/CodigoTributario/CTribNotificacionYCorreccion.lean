import LeyesEcuador.CodigoTributario.CTribRevisionYMultas
import LeyesEcuador.CodigoTributario.PrescripcionTributaria

/-!
# Medio de notificación, corrección de errores y revisiones pendientes (Código Tributario, Art. 107 y segundo innumerado tras el Art. 86)

Autor: Daniel Sánchez

Tres reglas de la Ley Orgánica Reformatoria al Código Tributario (R.O.-9S. 392, 19-X-2026):

- Art. 107: si el contribuyente señaló un medio para recibir notificaciones, la administración
  debe usarlo; otro medio solo vale por imposibilidad técnica justificada.
- Innumerado tras el Art. 86: los errores de escritura, de nombres y de cálculo se corrigen
  mientras corre la prescripción.
- Disposición transitoria única: los recursos de revisión que estaban pendientes el 19 de octubre
  de 2026 se resuelven en ciento ochenta días; si no, se entienden negados.

El texto se cita de `data/reformas/codigo-tributario.txt` (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Art. 107: medio de notificación -/

/-- Medios de notificación del Art. 107, agrupados. -/
inductive MedioDeNotificacion where
  | enPersona
  | boleta
  | correoPostal
  | prensa
  | casillero
  | correoElectronico
  deriving DecidableEq, Repr

/-- Art. 107: si el contribuyente señaló un medio en el expediente, "la Administración Tributaria
estará obligada a utilizar prioritariamente dicho medio para todas las actuaciones del
procedimiento correspondiente. La utilización de otros mecanismos será válida únicamente en caso
de imposibilidad técnica justificada". -/
def medioAdmisible (senalado : Option MedioDeNotificacion) (usado : MedioDeNotificacion)
    (imposibilidadTecnicaJustificada : Bool) : Bool :=
  match senalado with
  | none => true
  | some m => decide (usado = m) || imposibilidadTecnicaJustificada

/-- Notificar por un medio distinto del señalado solo vale con una imposibilidad técnica
justificada. -/
theorem otro_medio_exige_imposibilidad {m u : MedioDeNotificacion} {i : Bool}
    (h : medioAdmisible (some m) u i = true) (distinto : u ≠ m) : i = true := by
  simpa [medioAdmisible, distinto] using h

/-- Si el contribuyente señaló su correo electrónico, una boleta no reemplaza esa notificación. -/
example : medioAdmisible (some .correoElectronico) .boleta false = false ∧
    medioAdmisible (some .correoElectronico) .correoElectronico false = true ∧
    medioAdmisible none .boleta false = true := by decide

/-! ## Segundo innumerado tras el Art. 86: rectificación de errores -/

/-- Errores de un acto tributario. -/
inductive ErrorDelActo where
  | escritura
  | calculo
  | numerico
  /-- Error sobre los hechos o sobre el derecho aplicable. -/
  | deFondo
  deriving DecidableEq, Repr

/-- Art. innumerado-tras-86-2: "podrá corregir los errores de escritura, como de nombres, de cálculo
o puramente numéricos que contengan sus actos." -/
def ErrorDelActo.rectificable : ErrorDelActo → Bool
  | .deFondo => false
  | _ => true

/-- Art. innumerado-tras-86-2: "en cualquier tiempo dentro de los plazos de prescripción, de oficio
o a instancia de los interesados". El plazo es el de la acción de cobro del Art. 55 (I-425). -/
def rectificacionProcede (feriados : List Fecha) (origen : OrigenDelCobro)
    (interrupcion : Option Fecha) (error : ErrorDelActo) (correccion : Fecha) : Bool :=
  error.rectificable && !cobroPrescrito feriados origen interrupcion correccion

/-- Un error de fondo nunca se arregla por esta vía. -/
theorem fondo_no_se_rectifica (fs : List Fecha) (o : OrigenDelCobro) (i : Option Fecha)
    (c : Fecha) : rectificacionProcede fs o i .deFondo c = false := rfl

/-- Prescrita la acción de cobro, ningún error se rectifica. -/
theorem prescrito_no_se_rectifica (fs : List Fecha) (o : OrigenDelCobro) (i : Option Fecha)
    (e : ErrorDelActo) (c : Fecha) (h : cobroPrescrito fs o i c = true) :
    rectificacionProcede fs o i e c = false := by
  simp [rectificacionProcede, h]

/-- Acto firme el 10 de noviembre de 2026 con una suma mal hecha. Dos años después el recurso de
revisión por error evidente ya no procede (Art. 145), pero la suma todavía se corrige. -/
theorem corregir_dura_mas_que_revisar :
    revisionATiempo [] ⟨2026, 11, 10⟩ ⟨2028, 11, 10⟩ .errorODocumentos = false ∧
      rectificacionProcede [] (.determinada ⟨2026, 11, 10⟩) none .calculo ⟨2028, 11, 10⟩ = true := by
  decide

/-! ## Disposición transitoria única: revisiones pendientes -/

/-- Último día para resolver las revisiones que estaban pendientes cuando se publicó la reforma:
ciento ochenta días de término desde el día siguiente al 19 de octubre de 2026. Pasado ese día sin
resolución, el recurso se entiende negado. -/
def limiteDeRevisionesPendientes (feriados : List Fecha) : Fecha :=
  vencimientoEnDias feriados ⟨2026, 10, 19⟩ diasParaResolverRevision

set_option maxRecDepth 20000 in
/-- Sin contar feriados, el término vence el lunes 28 de junio de 2027. Cada feriado entre semana
lo corre un día hábil. -/
theorem revisiones_pendientes_hasta_junio :
    limiteDeRevisionesPendientes [] = ⟨2027, 6, 28⟩ := by decide

end LeyesEcuador.CodigoTributario
