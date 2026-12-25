import LeyesEcuador.CodigoCivil.CivilFianza

/-!
# Responsabilidades: quién responde y por qué (Ley Orgánica de la Contraloría General del Estado, Arts. 38, 39, 41, 42, 43, 44, 45, 50, 52 y 75)

Autor: Daniel Sánchez

La gestión pública se presume legítima hasta que la Contraloría declare lo
contrario. Este módulo da las condiciones para determinar una responsabilidad,
quién responde cuando hubo una orden superior o un pago indebido, y las causales
de la responsabilidad administrativa culposa.

El texto vigente del Art. 39 es el anterior al 26-VI-2025: la Ley Orgánica de
Integridad Pública lo había sustituido y la sentencia 52-25-IN/25 la anuló.

El Art. 45 tiene dos numerales con el número 14, el que agregó la Ley de
Transparencia en 2023 y el residual. Lean cuenta quince causales con catorce
números.
-/

namespace LeyesEcuador.Contraloria

/-! ## Arts. 38 y 39: presunción de legitimidad y determinación -/

/-- Art. 38: las operaciones "son legítimas, a menos que la Contraloría General del
Estado, como consecuencia de la auditoría gubernamental, declare en contrario". -/
def sePresumeLegitima (huboAuditoria laContraloriaDeclaroLoContrario : Bool) : Bool :=
  !(huboAuditoria && laContraloriaDeclaroLoContrario)

/-- Sin auditoría no hay declaración que valga contra la presunción. -/
theorem sin_auditoria_sigue_la_presuncion (d : Bool) : sePresumeLegitima false d = true := rfl

/-- Requisitos para determinar una responsabilidad. -/
structure Determinacion where
  laHaceLaContraloria : Bool
  seBasaEnActasOInformesDeAuditoria : Bool
  motivada : Bool
  evidenciaSuficienteCompetenteYPertinente : Bool
  evidenciaConRequisitosFormales : Bool
  deriving Repr, DecidableEq

/-- Art. 39: "A base de los resultados de la auditoría gubernamental, contenidos en
actas o informes", la Contraloría "tendrá potestad exclusiva para determinar
responsabilidades administrativas y civiles culposas e indicios de responsabilidad
penal". La hace "con la debida motivación", y la evidencia, "a más de suficiente,
competente y pertinente, reunirá los requisitos formales para fundamentar la defensa en
juicio". -/
def determinacionValida (d : Determinacion) : Bool :=
  d.laHaceLaContraloria && d.seBasaEnActasOInformesDeAuditoria && d.motivada &&
    d.evidenciaSuficienteCompetenteYPertinente && d.evidenciaConRequisitosFormales

/-- Ninguna otra entidad puede determinar estas responsabilidades. -/
theorem potestad_exclusiva (d : Determinacion) (h : d.laHaceLaContraloria = false) :
    determinacionValida d = false := by
  simp [determinacionValida, h]

/-! ## Art. 41: órdenes superiores -/

/-- Sobre quién recae la responsabilidad. -/
inductive Responsable where
  | elServidor
  | elSuperior
  deriving Repr, DecidableEq

/-- Art. 41: nadie "podrá ser relevado de su responsabilidad legal alegando el
cumplimiento de órdenes superiores". Pero los servidores "podrán objetar por escrito,
las órdenes de sus superiores, expresando las razones para tal objeción", y "Si el
superior insistiere por escrito, las cumplirán, pero la responsabilidad recaerá en el
superior". -/
def responsablePorLaOrden (objetoPorEscritoConRazones insistioPorEscrito : Bool) :
    Responsable :=
  if objetoPorEscritoConRazones && insistioPorEscrito then .elSuperior else .elServidor

/-- Solo la objeción escrita y la insistencia escrita, juntas, trasladan la
responsabilidad. Una insistencia verbal deja respondiendo a quien obedeció. -/
theorem solo_por_escrito_se_traslada (o i : Bool) :
    responsablePorLaOrden o i = .elSuperior ↔ o = true ∧ i = true := by
  cases o <;> cases i <;> simp [responsablePorLaOrden]

/-! ## Art. 42: grado de culpa -/

/-- Grados de culpa, de la más a la menos grave. -/
inductive GradoDeCulpa where
  | grave
  | leve
  | levisima
  deriving Repr, DecidableEq

/-- Art. 42: los encargados de la gestión "serán responsables, hasta por culpa leve". La
culpa levísima queda fuera. -/
def respondePor : GradoDeCulpa → Bool
  | .grave => true
  | .leve => true
  | .levisima => false

/-! ## Arts. 43 y 44: pago indebido y solidaridad -/

/-- Art. 43: en el pago indebido, la responsabilidad principal "recaerá sobre la persona
natural o jurídica de derecho público o privado, beneficiaria de tal pago". La
subsidiaria, "sobre los servidores, cuya acción culposa u omisión hubiere posibilitado
el pago indebido"; el servidor "gozará de los beneficios de orden y excusión". Lo que se
le puede cobrar es lo que no se recuperó del beneficiario. -/
def aCargoDelServidor (hubieraCulpaSuya : Bool) (pagoIndebido recuperadoDelBeneficiario : Nat) :
    Nat :=
  if hubieraCulpaSuya then
    CodigoCivil.Fianza.trasLaExcusion pagoIndebido recuperadoDelBeneficiario
  else 0

/-- El servidor nunca responde por más que el pago, y no responde por nada si el
beneficiario devolvió todo. -/
theorem servidor_responde_por_el_saldo (c : Bool) (p r : Nat) :
    aCargoDelServidor c p r ≤ p ∧ (p ≤ r → aCargoDelServidor c p r = 0) := by
  cases c <;> simp [aCargoDelServidor, CodigoCivil.Fianza.trasLaExcusion] <;> omega

example : aCargoDelServidor true 10000 7000 = 3000 ∧ aCargoDelServidor false 10000 7000 = 0 := by
  decide

/-- Art. 44: hay responsabilidad solidaria "cuando dos o más personas aparecieren como
coautoras de la acción, inacción u omisión administrativa que la origine". -/
def haySolidaridad (coautores : Nat) : Bool := decide (2 ≤ coautores)

example : haySolidaridad 1 = false ∧ haySolidaridad 2 = true := by decide

/-! ## Art. 45: causales de responsabilidad administrativa -/

/-- Las causales del Art. 45. -/
inductive CausalAdministrativa where
  | sinIndicadoresDeGestion
  | abusoEnElEjercicioDelCargo
  | permitirViolacionDeLaLey
  | exigirORecibirDinero
  | sinSubsistemasFinancieros
  | sinSubsistemasDeControl
  | sinSistemasDePlanificacionYAdministracion
  | compromisosContraNormaOInsistencia
  | noCorregirTrasElInforme
  | noProporcionarInformacion
  | ilegalDeterminacionORecaudacion
  | noIngresarRecursosOportunamente
  | cambiarPlanesSinAtribucion
  | incumplirTransparencia
  | otrasNormasVigentes
  deriving Repr, DecidableEq

/-- Todas las causales, en el orden de la ley. -/
def causales : List CausalAdministrativa :=
  [.sinIndicadoresDeGestion, .abusoEnElEjercicioDelCargo, .permitirViolacionDeLaLey,
    .exigirORecibirDinero, .sinSubsistemasFinancieros, .sinSubsistemasDeControl,
    .sinSistemasDePlanificacionYAdministracion, .compromisosContraNormaOInsistencia,
    .noCorregirTrasElInforme, .noProporcionarInformacion, .ilegalDeterminacionORecaudacion,
    .noIngresarRecursosOportunamente, .cambiarPlanesSinAtribucion, .incumplirTransparencia,
    .otrasNormasVigentes]

/-- Número que lleva cada causal en el Art. 45. Dos llevan el 14: "No cumplir con las
disposiciones de transparencia establecidas en la Ley Orgánica de Transparencia y Acceso
a la Información Pública" y "Las demás previstas en otras normas y disposiciones legales
vigentes". -/
def numeralDelArt45 : CausalAdministrativa → Nat
  | .sinIndicadoresDeGestion => 1
  | .abusoEnElEjercicioDelCargo => 2
  | .permitirViolacionDeLaLey => 3
  | .exigirORecibirDinero => 4
  | .sinSubsistemasFinancieros => 5
  | .sinSubsistemasDeControl => 6
  | .sinSistemasDePlanificacionYAdministracion => 7
  | .compromisosContraNormaOInsistencia => 8
  | .noCorregirTrasElInforme => 9
  | .noProporcionarInformacion => 10
  | .ilegalDeterminacionORecaudacion => 11
  | .noIngresarRecursosOportunamente => 12
  | .cambiarPlanesSinAtribucion => 13
  | .incumplirTransparencia => 14
  | .otrasNormasVigentes => 14

/-- Quince causales, catorce números: citar "el numeral 14" no dice de cuál se
trata. -/
theorem dos_numerales_catorce :
    causales.length = 15 ∧ (causales.map numeralDelArt45).eraseDups.length = 14 ∧
      numeralDelArt45 .incumplirTransparencia = numeralDelArt45 .otrasNormasVigentes := by
  decide

/-- La lista de causales está completa. -/
theorem causales_completas (c : CausalAdministrativa) : c ∈ causales := by
  cases c <;> decide

/-- Art. 45: responde quien "por acción u omisión" esté comprendido "en una o más de las
causales siguientes". -/
def hayResponsabilidadAdministrativa (probadas : List CausalAdministrativa) : Bool :=
  !probadas.isEmpty

example : hayResponsabilidadAdministrativa [.noProporcionarInformacion] = true ∧
    hayResponsabilidadAdministrativa [] = false := by decide

/-! ## Art. 52: responsabilidad civil culposa -/

/-- Formas de culpa que nombra el Art. 52. -/
inductive FormaDeCulpa where
  | impericia
  | imprudencia
  | imprevision
  | improvisacion
  | impreparacion
  | negligencia
  deriving Repr, DecidableEq

/-- Art. 52: la responsabilidad civil culposa viene de un acto "cometido sin intención de
dañar" y genera la obligación de indemnizar el "perjuicio económico ocasionado a las
instituciones del Estado". La culpa "debe probarse por quien afirma la culpa", con
"acciones que denoten impericia, imprudencia, imprevisión, improvisación, impreparación o
negligencia". Si hubo intención, el caso no es de esta sección. -/
def civilCulposa (culpaProbada : List FormaDeCulpa) (huboIntencion : Bool) (perjuicio : Nat) :
    Bool :=
  !culpaProbada.isEmpty && !huboIntencion && decide (0 < perjuicio)

/-- Ni la culpa sin perjuicio ni el perjuicio sin culpa probada bastan. -/
theorem culpa_y_perjuicio (f : List FormaDeCulpa) (i : Bool) (p : Nat) :
    civilCulposa [] i p = false ∧ civilCulposa f i 0 = false := by
  simp [civilCulposa]

/-- La misma falta puede costar una multa y no una glosa: la responsabilidad administrativa
no pide perjuicio económico. -/
theorem multa_sin_perjuicio (c : CausalAdministrativa) (f : List FormaDeCulpa) :
    hayResponsabilidadAdministrativa [c] = true ∧ civilCulposa f false 0 = false := by
  simp [hayResponsabilidadAdministrativa, civilCulposa]

/-! ## Arts. 50 y 75: responsabilidades que no se excluyen -/

/-- Art. 50: la multa y la destitución "no enervan la acción penal correspondiente". ¿Sigue
abierta la acción penal después de sancionar? -/
def accionPenalSigueAbierta (hayIndiciosPenales _multado _destituido : Bool) : Bool :=
  hayIndiciosPenales

theorem sancionar_no_cierra_lo_penal (i : Bool) :
    accionPenalSigueAbierta i true true = accionPenalSigueAbierta i false false := rfl

/-- Lo que puede pasar con un trámite que no se resolvió. -/
inductive TramiteVencido where
  | caducidad
  | prescripcion
  | silencioAdministrativo
  deriving Repr, DecidableEq

/-- Art. 75: los servidores "por cuya acción u omisión se produjeren la caducidad, la
prescripción o el silencio administrativo, incurrirán en responsabilidad administrativa
culposa". Vale para los tres casos. -/
def respondeElServidorDeLaContraloria (_t : TramiteVencido) (porSuAccionUOmision : Bool) : Bool :=
  porSuAccionUOmision

end LeyesEcuador.Contraloria
