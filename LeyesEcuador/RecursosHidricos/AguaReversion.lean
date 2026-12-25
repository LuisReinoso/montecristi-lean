import LeyesEcuador.RecursosHidricos.AguaPrelacion

/-!
# Suspensión, reversión y reasignación (Ley Orgánica de Recursos Hídricos, Arts. 128 a 130)

Autor: Daniel Sánchez

Qué pasa con una autorización cuando el titular incumple, deja de usar el agua o la acapara, y la
regla especial del riego comunitario.

Fuente: Ley Orgánica de Recursos Hídricos, Usos y Aprovechamiento del Agua, R.O.-2S. 305,
6-VIII-2014, copia de Ediciones Legales (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.RecursosHidricos

open Constitucion (UsoDelAgua prevaleceSobre)

/-! ## Arts. 128 y 129: causales -/

/-- Hechos que permiten a la Autoridad tocar de oficio una autorización. -/
inductive Causal where
  /-- No empezó a tiempo el uso ni la construcción de la infraestructura. -/
  | noInicioATiempo
  | licenciaAmbientalSuspendida
  | incumplioCondiciones
  /-- No usa todo el caudal o una parte. -/
  | faltaDeUtilizacion
  | licenciaAmbientalRevocada
  | disminucionPermanenteDelCaudal
  | acaparamiento
  deriving DecidableEq, Repr

/-- Lo que resuelve la Autoridad. -/
inductive Medida where
  | suspension
  | reversion
  | modificacion
  | cancelacion
  deriving DecidableEq, Repr

/-- Art. 128: suspende el "Incumplimiento del plazo previsto en la Ley o en el estudio técnico y
proyecto aprobado, para el inicio del uso o aprovechamiento" y la "suspensión de la licencia
ambiental"; revierte el "incumplimiento de las condiciones establecidas en la autorización", la
"falta de utilización, total o parcial de los caudales otorgados" y la revocatoria de la licencia; y
modifica cuando "sea manifiesta y permanente la disminución comprobada de caudales". Art. 129: "En
caso de acaparamiento de agua para uso y aprovechamiento", la Autoridad "resolverá la cancelación de
las autorizaciones". -/
def medidaGeneral : Causal → Medida
  | .noInicioATiempo => .suspension
  | .licenciaAmbientalSuspendida => .suspension
  | .incumplioCondiciones => .reversion
  | .faltaDeUtilizacion => .reversion
  | .licenciaAmbientalRevocada => .reversion
  | .disminucionPermanenteDelCaudal => .modificacion
  | .acaparamiento => .cancelacion

/-- Art. 130: las autorizaciones de riego "que garanticen la soberanía alimentaria, otorgadas a
sistemas comunitarios, titulares de derechos colectivos, sólo podrán suspenderse temporalmente, hasta
que se subsane la causa que originó la suspensión". La protección alcanza a la reversión y a la
cancelación por acaparamiento, no al ajuste por disminución del caudal (I-2911). -/
def medida (riegoComunitario : Bool) (c : Causal) : Medida :=
  match riegoComunitario, medidaGeneral c with
  | true, .reversion => .suspension
  | true, .cancelacion => .suspension
  | _, m => m

/-- Un sistema comunitario de riego no pierde el agua por ninguna causal: ni reversión ni
cancelación. -/
theorem riego_comunitario_no_se_revierte (c : Causal) :
    medida true c ≠ .reversion ∧ medida true c ≠ .cancelacion := by cases c <;> decide

/-- Para los demás titulares, dejar de usar una parte del caudal basta para la reversión: el Art. 128
no fija un tiempo mínimo sin uso. -/
example : medida false .faltaDeUtilizacion = .reversion ∧
    medida true .faltaDeUtilizacion = .suspension := by decide

/-! ## Art. 129: acaparamiento -/

/-- Art. 129: es la disposición o retención de caudales "en cantidades mayores a las necesarias, que
perjudique a terceros". `necesario` es lo que determina el estudio técnico, que la Autoridad necesita
para resolver. -/
def hayAcaparamiento (hayEstudioTecnico perjudicaATerceros : Bool) (retenido necesario : Nat) :
    Bool :=
  hayEstudioTecnico && perjudicaATerceros && decide (necesario < retenido)

/-- Tener agua de sobra no es acaparar si nadie resulta perjudicado. -/
theorem sin_perjuicio_no_hay_acaparamiento (e : Bool) (r n : Nat) :
    hayAcaparamiento e false r n = false := by simp [hayAcaparamiento]

/-! ## Art. 130: reasignación -/

/-- Quien pide el agua que quedó libre. -/
structure Aspirante where
  uso : UsoDelAgua
  titularDeDerechosColectivos : Bool
  deriving DecidableEq, Repr

/-- Art. 130: la reasignación se hace "partiendo del orden de prelación y de acciones afirmativas de
derechos colectivos a favor de sus titulares". Primero decide la prelación y, entre destinos iguales,
la titularidad de derechos colectivos (I-2912). -/
def prefiereEnLaReasignacion (a b : Aspirante) : Bool :=
  prevaleceSobre a.uso b.uso ||
    (a.uso == b.uso && a.titularDeDerechosColectivos && !b.titularDeDerechosColectivos)

/-- La acción afirmativa no altera la prelación de la Constitución. -/
theorem la_accion_afirmativa_respeta_la_prelacion (a b : Aspirante)
    (h : prevaleceSobre b.uso a.uso = true) : prefiereEnLaReasignacion a b = false := by
  obtain ⟨ua, ca⟩ := a
  obtain ⟨ub, cb⟩ := b
  cases ua <;> cases ub <;>
    simp_all [prefiereEnLaReasignacion, prevaleceSobre, Constitucion.prelacion]

end LeyesEcuador.RecursosHidricos
