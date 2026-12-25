import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.Trabajo

/-!
# Organización, diálogo social y huelga de los servidores públicos (LOSEP, artículos innumerados después del Art. 49)

Autor: Daniel Sánchez

El título sobre el derecho de organización y la huelga, agregado en 2017, no
numera sus artículos. Cada uno se cita por su identificador del ledger
(`innumerado-tras-49-n`). Los plazos en horas y en días se reciben ya
contados (I-903).

La mayoría absoluta del comité reutiliza `mayoriaAbsoluta` de
`Asamblea.lean`. La lista de servicios que no pueden paralizarse contiene la
del Art. 326.15 de la Constitución, y dos causales de huelga son las
prohibiciones del Art. 327.
-/

namespace LeyesEcuador.LOSEP

open Constitucion

/-! ## Derecho de organización y comité -/

/-- Cómo ocupa su puesto la servidora o servidor, para el derecho de
organización. -/
inductive Condicion where
  | carrera
  | fuerzasArmadasOPolicia
  | eleccionPopular
  | autoridadNominadora
  | periodoFijo
  | libreNombramiento
  | nombramientoProvisional
  | cuerpoColegiado
  | contratoOcasional
  deriving Repr, DecidableEq

/-- `innumerado-tras-49-1` "Se excluye de este derecho a los miembros en servicio activo de las
Fuerzas Armadas y de la Policía Nacional; así como a las autoridades de
elección popular, autoridades nominadoras de las instituciones del Estado,
servidoras y servidores públicos que ejerzan funciones con nombramiento a
período fijo por mandato legal, servidoras y servidores públicos de libre
nombramiento y remoción, miembros de cuerpos colegiados y servidoras y
servidores bajo contrato de servicios ocasionales." El nombramiento provisional no está
en la lista. -/
def puedeOrganizarse : Condicion → Bool
  | .carrera | .nombramientoProvisional => true
  | _ => false

/-- `innumerado-tras-49-5` Los servidores estarán representados "por un comité cuyas afiliadas y
afiliados representen al menos la mitad más uno de todas las y los servidores
de la misma institución." La mitad más uno se lee como más de la mitad
(I-911). -/
def comiteRepresentativo (afiliados servidores : Nat) : Bool :=
  mayoriaAbsoluta afiliados servidores

/-- Más de la mitad es lo mismo que la mitad (redondeada hacia abajo) más
uno. -/
theorem mitad_mas_uno (a n : Nat) :
    comiteRepresentativo a n = decide (n / 2 + 1 ≤ a) := by
  simp only [comiteRepresentativo, mayoriaAbsoluta]
  by_cases h : n < a * 2
  · simp [h]; omega
  · simp [h]; omega

/-- En una institución de 100 servidores hacen falta 51 afiliados; en una de
101, también 51. -/
example : comiteRepresentativo 51 100 = true := by decide
example : comiteRepresentativo 50 100 = false := by decide
example : comiteRepresentativo 51 101 = true := by decide

/-- `innumerado-tras-49-6` "La directiva deberá estar integrada únicamente por servidoras y
servidores públicos de carrera de una misma institución, y que se encuentren
afiliados al comité." -/
def puedeIntegrarLaDirectiva (c : Condicion) (mismaInstitucion afiliado : Bool) : Bool :=
  c == .carrera && mismaInstitucion && afiliado

/-- Quien integra la directiva tiene derecho de organización. -/
theorem directiva_puede_organizarse (c : Condicion) (m a : Bool)
    (h : puedeIntegrarLaDirectiva c m a = true) : puedeOrganizarse c = true := by
  cases c <;> simp_all [puedeIntegrarLaDirectiva, puedeOrganizarse]

/-- `innumerado-tras-49-11` "Los mecanismos de aportación para el financiamiento del comité de las y
los servidores públicos podrán ser de hasta el uno por ciento (1%) de la
correspondiente remuneración mensual unificada de las y los servidores
públicos, afiliados al comité y que hayan autorizado expresamente ese
descuento". -/
def aporteValido (aporte remuneracion : Centavos) (autorizoElDescuento : Bool) : Bool :=
  autorizoElDescuento && decide (aporte ≤ porcentaje 1 remuneracion)

example : aporteValido (usd 12) (usd 1200) true = true := by decide
example : aporteValido (usd 12) (usd 1200) false = false := by decide

/-! ## Diálogo social -/

/-- `innumerado-tras-49-14` "La máxima autoridad de la institución pública convocará al comité de
las y los servidores públicos en el término de cuarenta y ocho (48) horas de
recibida la comunicación". -/
def convocatoriaEnTermino (horas : Nat) : Bool := decide (horas ≤ 48)

/-- `innumerado-tras-49-14` "El diálogo social se llevará a cabo dentro de un tiempo no mayor a
treinta (30) días". Y: "por acuerdo entre las partes, se podrá ampliar dicho
plazo por quince (15) días más." -/
def plazoDelDialogo (ampliadoPorAcuerdo : Bool) : Nat :=
  30 + (if ampliadoPorAcuerdo then 15 else 0)

/-- `innumerado-tras-49-14` El informe "deberá comunicarse al Ministerio de Trabajo en el término
de cinco (5) días contados a partir de su suscripción." Días que puede tomar
todo el proceso, de la comunicación al informe. -/
def duracionMaximaDelDialogo (ampliadoPorAcuerdo : Bool) : Nat :=
  2 + plazoDelDialogo ampliadoPorAcuerdo + 5

/-- Con la ampliación, el diálogo y su informe caben en 52 días. -/
example : duracionMaximaDelDialogo true = 52 := by decide

/-! ## Huelga -/

/-- Servicios que pueden estar en huelga. -/
inductive Servicio where
  | salud
  | saneamientoAmbiental
  | educacion
  | justicia
  | bomberos
  | seguridadSocial
  | energiaElectrica
  | aguaPotableYAlcantarillado
  | produccionHidrocarburifera
  | combustibles
  | transportacionPublica
  | correosYTelecomunicaciones
  /-- Servicios administrativos de esos servicios. -/
  | administrativo
  | otro
  deriving Repr, DecidableEq

/-- Servicios cuya paralización prohíbe el numeral 15 del artículo 326 de la
Constitución: la misma lista de la LOSEP, sin los servicios administrativos. -/
def paralizacionProhibidaPorLaConstitucion : Servicio → Bool
  | .administrativo => false
  | .otro => false
  | _ => true

/-- `innumerado-tras-49-18` La LOSEP repite la lista de la Constitución y
añade: "Esta prohibición de paralización incluye los servicios
administrativos." -/
def paralizacionProhibida : Servicio → Bool
  | .otro => false
  | _ => true

/-- Todo lo que la Constitución prohíbe paralizar, la LOSEP también. -/
theorem prohibicion_cubre_la_constitucion (s : Servicio)
    (h : paralizacionProhibidaPorLaConstitucion s = true) : paralizacionProhibida s = true := by
  cases s <;> simp_all [paralizacionProhibidaPorLaConstitucion, paralizacionProhibida]

/-- La LOSEP agrega los servicios administrativos. -/
example : paralizacionProhibida .administrativo = true ∧
    paralizacionProhibidaPorLaConstitucion .administrativo = false := ⟨rfl, rfl⟩

/-- `innumerado-tras-49-19` Está legitimado para declarar la huelga "el comité de las y los
servidores públicos, por decisión de la mayoría absoluta de sus miembros." -/
def decisionDeHuelgaValida (votos miembrosDelComite : Nat) : Bool :=
  mayoriaAbsoluta votos miembrosDelComite

/-- Causales de huelga. -/
inductive CausalDeHuelga where
  | intermediacionOTercerizacion
  | contratacionPorHoras
  | privatizacion
  | desacatoEnCesacionIneficaz
  | conflictoSinSolucionEnMediacion
  /-- Falta de pago, con los meses consecutivos sin remuneración. -/
  | faltaDePago (mesesConsecutivos : Nat)
  deriving Repr, DecidableEq

/-- `innumerado-tras-49-20` "La huelga se podrá declarar únicamente en los siguientes casos", entre
ellos: "Por falta de pago de la remuneración mensual unificada por más de
tres meses consecutivos." -/
def causalValida : CausalDeHuelga → Bool
  | .faltaDePago m => decide (3 < m)
  | _ => true

/-- Tres meses sin pago no bastan; cuatro sí. -/
example : causalValida (.faltaDePago 3) = false := by decide
example : causalValida (.faltaDePago 4) = true := by decide

/-- Dos causales son las formas de contratación que prohíbe el Art. 327 de la
Constitución. -/
theorem causales_del_art327 :
    contratacionPermitida .porHoras = false ∧ causalValida .contratacionPorHoras = true ∧
      contratacionPermitida .intermediacionLaboral = false ∧
      causalValida .intermediacionOTercerizacion = true := ⟨rfl, rfl, rfl, rfl⟩

/-- `innumerado-tras-49-21` La huelga se declara tras la mediación obligatoria fallida, y
"procederá la suspensión de labores únicamente después de veinte (20) días de
declarada la huelga." -/
def suspensionDeLaboresPermitida (mediacionFallida : Bool) (diasDesdeLaDeclaratoria : Nat) :
    Bool :=
  mediacionFallida && decide (20 < diasDesdeLaDeclaratoria)

/-- `innumerado-tras-49-22` "Dentro de las cuarenta y ocho (48) horas de recibida por la institución
del Estado la notificación con la declaratoria de la huelga, las partes
deberán convenir la modalidad de la prestación de los servicios mínimos".
"A falta de acuerdo, la modalidad de la prestación de los servicios mínimos
será establecida por el Ministerio del Trabajo". `true` si la fija el
Ministerio. -/
def serviciosMinimosLosFijaElMinisterio (horasDesdeLaNotificacion : Nat) (hayAcuerdo : Bool) :
    Bool :=
  !hayAcuerdo && decide (48 < horasDesdeLaNotificacion)

/-- Hechos que hacen ilegal una huelga. -/
structure HechosDeLaHuelga where
  causal : Option CausalDeHuelga
  servicio : Servicio
  /-- Se paralizó el servicio público. -/
  paralizoElServicio : Bool
  /-- No se prestaron los servicios mínimos. -/
  sinServiciosMinimos : Bool
  /-- Hubo lesiones o daños a personas, instalaciones o bienes. -/
  danos : Bool
  deriving Repr, DecidableEq

/-- `innumerado-tras-49-23` "Se considerarán huelgas ilegales a todas aquellas suspensiones
colectivas de trabajo distintas a las establecidas en este Capítulo. También
será ilegal la huelga cuando, en cualquier etapa de la misma, se paralice el
servicio público". "Es ilegal la huelga en la que no se presten los servicios
mínimos" o en que se causen lesiones o daños.
`innumerado-tras-49-17` El derecho de huelga es de los servidores de las instituciones "en las que
no se encuentre prohibida la paralización de los servicios públicos". -/
def huelgaIlegal (h : HechosDeLaHuelga) : Bool :=
  !(h.causal.map causalValida).getD false || h.paralizoElServicio ||
    h.sinServiciosMinimos || h.danos || paralizacionProhibida h.servicio

/-- `innumerado-tras-49-23` En los casos de huelga ilegal "las y los servidores públicos
huelguistas no percibirán sus remuneraciones por los días no laborados".
Remuneración que se paga por los días de huelga. -/
def pagoPorDiasDeHuelga (h : HechosDeLaHuelga) (remuneracionDeEsosDias : Centavos) : Centavos :=
  if huelgaIlegal h then 0 else remuneracionDeEsosDias

/-- Paralizar un servicio de salud hace ilegal la huelga, aunque tenga causal
válida. -/
example : huelgaIlegal ⟨some (.faltaDePago 4), .salud, true, false, false⟩ = true := by decide

/-- En salud no hay huelga legal, aunque el servicio no se paralice. -/
example : huelgaIlegal ⟨some (.faltaDePago 4), .salud, false, false, false⟩ = true ∧
    huelgaIlegal ⟨some (.faltaDePago 4), .otro, false, false, false⟩ = false := by decide

/-- Sin causal, toda suspensión colectiva es ilegal. -/
theorem sin_causal_ilegal (s : Servicio) (p m d : Bool) :
    huelgaIlegal ⟨none, s, p, m, d⟩ = true := by
  simp [huelgaIlegal]

/-! ## Mediación obligatoria -/

/-- `innumerado-tras-49-28` La controversia se somete a mediación "para que dentro del término de
veinte (20) días contados desde la notificación del conflicto, se busque una
solución al mismo." El mediador se designa "en el término de veinticuatro
(24) horas", y convoca a audiencia "hasta con cuarenta y ocho (48) horas de
anticipación". -/
structure PlazosDeMediacion where
  horasParaDesignar : Nat
  horasDeAnticipacionDeLaAudiencia : Nat
  diasDeMediacion : Nat
  deriving Repr, DecidableEq

def mediacionEnPlazo (p : PlazosDeMediacion) : Bool :=
  decide (p.horasParaDesignar ≤ 24) && decide (p.horasDeAnticipacionDeLaAudiencia ≤ 48) &&
    decide (p.diasDeMediacion ≤ 20)

example : mediacionEnPlazo ⟨24, 48, 20⟩ = true := by decide
example : mediacionEnPlazo ⟨25, 48, 20⟩ = false := by decide

end LeyesEcuador.LOSEP
