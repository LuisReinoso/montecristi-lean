import LeyesEcuador.CodigoTributario.PlazosTributarios

/-!
# Reclamos, consultas y recursos administrativos (Código Tributario, Arts. 104, 115 a 117, 120, 126, 129, 130, 137, 141 y 144)

Autor: Daniel Sánchez

Plazos del procedimiento administrativo: veinte días para reclamar (Art. 115),
legitimar la personería (Art. 116), aclarar el reclamo (Art. 120), enviar
informes (Art. 126), probar (Art. 129), convocar la audiencia (Art. 130),
absolver consultas (Art. 137), tramitar la queja (Art. 141) y el sumario del
recurso de revisión (Art. 144). Si la administración no resuelve a tiempo, el
reclamo se entiende aceptado (Art. 104).

Todos los plazos de días son de días hábiles (Art. 12) y se cuentan con
`vencimientoEnDias` de `Plazos.lean`.

La reforma del R.O.-9S. 392 (19-X-2026) cambió en el Art. 115 los actos que
se pueden reclamar ("acto administrativo" en vez de la lista de actos
determinativos), pero no el plazo de veinte días que se formaliza aquí. También
sustituyó el Art. 132, que fija el plazo para resolver; por eso el Art. 104 se
modela con ese plazo como dato.
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Art. 115: plazo para reclamar -/

/-- Art. 115: "podrán presentar su reclamo ante la autoridad de la que emane
el acto, dentro del plazo de veinte días, contados desde el día hábil
siguiente al de la notificación respectiva." -/
def diasParaReclamar : Nat := 20

/-- El reclamo presentado el día `presentacion` es oportuno. -/
def reclamoOportuno (feriados : List Fecha) (notificacion presentacion : Fecha) : Bool :=
  presentacion.noDespues (vencimientoEnDias feriados notificacion diasParaReclamar)

/-- Art. 115: "El empleado receptor pondrá la fe de presentación en el escrito
de reclamo y en cuarenta y ocho horas lo remitirá al Servicio de Rentas
Internas" -/
def horasParaRemitir : Nat := 48

set_option maxRecDepth 4000

/-- Un acto notificado el martes 1 de diciembre de 2026 se puede reclamar hasta
el martes 29. -/
example : reclamoOportuno [] ⟨2026, 12, 1⟩ ⟨2026, 12, 29⟩ = true := by decide

example : reclamoOportuno [] ⟨2026, 12, 1⟩ ⟨2026, 12, 30⟩ = false := by decide

/-- Con el feriado de Navidad, el plazo se corre un día: hasta el miércoles
30. -/
example : reclamoOportuno [⟨2026, 12, 25⟩] ⟨2026, 12, 1⟩ ⟨2026, 12, 30⟩ = true := by decide

/-! ## Arts. 116 y 117: comparecencia -/

/-- Art. 116: "en cuyo caso se le concederá por un tiempo no inferior a ocho
días si el representado estuviere en el Ecuador, ni menor de treinta días si se
hallare en el exterior." Mínimo de días para legitimar la personería. -/
def diasMinimosParaLegitimar (representadoEnElExterior : Bool) : Nat :=
  if representadoEnElExterior then 30 else 8

/-- La administración concede un término válido. -/
def terminoDeLegitimacionValido (representadoEnElExterior : Bool) (concedido : Nat) : Bool :=
  decide (diasMinimosParaLegitimar representadoEnElExterior ≤ concedido)

example : terminoDeLegitimacionValido false 8 = true := by decide

example : terminoDeLegitimacionValido true 15 = false := by decide

/-- Art. 117: "De ser tres o más los reclamantes, estarán obligados a nombrar
procurador común, con quien se contará en el trámite del reclamo, y si no lo
hicieren lo designará la autoridad que conoce de él." -/
def procuradorComunObligatorio (reclamantes : Nat) : Bool := decide (3 ≤ reclamantes)

example : procuradorComunObligatorio 2 = false := by decide

example : procuradorComunObligatorio 3 = true := by decide

/-! ## Arts. 120, 126, 129 y 130: sustanciación -/

/-- Art. 120: "la autoridad administrativa receptora dispondrá que se la aclare
o complete en el plazo de diez días; y, de no hacerlo se tendrá por no
presentado el reclamo." -/
def diasParaCompletar : Nat := 10

/-- El reclamo sigue en trámite si se completó el día `completado` (o `none`,
si no se completó). -/
def reclamoSubsiste (feriados : List Fecha) (orden : Fecha) (completado : Option Fecha) : Bool :=
  match completado with
  | some c => c.noDespues (vencimientoEnDias feriados orden diasParaCompletar)
  | none => false

/-- Si no se completa, el reclamo se tiene por no presentado. -/
theorem sin_completar_no_hay_reclamo (fer : List Fecha) (o : Fecha) :
    reclamoSubsiste fer o none = false := rfl

/-- Art. 126: "Los datos e informes serán enviados en el plazo de cinco días,
salvo que se solicite por el informante un término mayor por razones
fundadas." -/
def diasParaInformar (ampliacion : Option Nat) : Nat :=
  match ampliacion with
  | some n => max 5 n
  | none => 5

/-- Art. 129: "Será fijado de acuerdo a la importancia o complejidad de esos
hechos, pero en ningún caso excederá de treinta días." -/
def plazoProbatorio (fijado : Nat) : Nat := min fijado 30

theorem prueba_hasta_treinta (f : Nat) : plazoProbatorio f ≤ 30 := Nat.min_le_right _ _

/-- Art. 130: "La autoridad administrativa que conozca de un reclamo, hasta
veinte días antes de vencerse el plazo que tiene para resolverlo, podrá, si a
su juicio fuere necesario, señalar día y hora para la realización de una
audiencia".

Con `diasParaResolver` días hábiles de plazo, la audiencia puede señalarse
hasta el día hábil número `diasParaResolver - 20` contado desde la
presentación. -/
def ultimoDiaParaSenalarAudiencia (diasParaResolver : Nat) : Nat := diasParaResolver - 20

/-- Con un plazo de 120 días para resolver, la audiencia se señala a más
tardar el día 100. -/
example : ultimoDiaParaSenalarAudiencia 120 = 100 := by decide

/-! ## Art. 104: aceptación tácita -/

/-- Art. 104: "La falta de resolución por la autoridad tributaria, en el plazo
fijado en el artículo 132, se considerará como aceptación tácita de la
reclamación respectiva, y facultará al interesado para el ejercicio de la
acción que corresponda."

`diasParaResolver` es el plazo del Art. 132; `resolucion` es la fecha en que se
notificó la resolución, si la hubo. -/
def aceptacionTacita (feriados : List Fecha) (presentacion : Fecha) (diasParaResolver : Nat)
    (resolucion : Option Fecha) (hoy : Fecha) : Bool :=
  let fin := vencimientoEnDias feriados presentacion diasParaResolver
  match resolucion with
  | some r => !(r.noDespues fin)
  | none => !(hoy.noDespues fin)

/-- Una resolución dentro del plazo excluye la aceptación tácita. -/
theorem resolucion_a_tiempo (fer : List Fecha) (p : Fecha) (d : Nat) (r h : Fecha)
    (hr : r.noDespues (vencimientoEnDias fer p d) = true) :
    aceptacionTacita fer p d (some r) h = false := by
  simp [aceptacionTacita, hr]

/-! ## Art. 137: consultas -/

/-- Art. 137: "se absolverán en la forma establecida en el artículo 81 y dentro
del plazo de treinta días de formuladas." -/
def diasParaAbsolverConsulta : Nat := 30

/-! ## Art. 141: queja -/

/-- Art. 141: "la que correrá traslado de ella al funcionario contra el que se
la formula por el plazo de tres días, y con la contestación o en rebeldía,
dictará resolución en los cinco días subsiguientes." Día hábil límite para
resolver la queja, contado desde el traslado. -/
def limiteParaResolverQueja (feriados : List Fecha) (traslado : Fecha) : Fecha :=
  vencimientoEnDias feriados (vencimientoEnDias feriados traslado 3) 5

/-- La queja se resuelve, a más tardar, ocho días hábiles después del
traslado. -/
theorem queja_en_ocho_dias (fer : List Fecha) (t : Fecha) :
    limiteParaResolverQueja fer t = vencimientoEnDias fer t 8 :=
  plazos_seguidos fer t 3 5

/-! ## Art. 144: sumario del recurso de revisión -/

/-- Art. 144: "El sumario concluirá dentro del término fijado por la
administración tributaria el cual no será menor a cinco días ni mayor a veinte
días". -/
def terminoDeSumarioValido (dias : Nat) : Bool := decide (5 ≤ dias) && decide (dias ≤ 20)

example : terminoDeSumarioValido 4 = false := by decide

example : terminoDeSumarioValido 20 = true := by decide

end LeyesEcuador.CodigoTributario
