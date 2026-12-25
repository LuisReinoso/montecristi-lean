import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.MovilidadHumana.MovilidadRetornados

/-!
# Solicitud de refugio (Ley Orgánica de Movilidad Humana, Arts. 98 a 104)

Autor: Daniel Sánchez

Quién es persona refugiada, en qué plazo se pide el refugio y en cuál se resuelve, qué pasa si la persona falta
a la entrevista, cuándo se inadmite la solicitud y qué hace falta para el reconocimiento.

La ley mezcla plazos, que corren en días de calendario, y un término, el de la entrevista, que corre en días
hábiles.

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025, que cambió los Arts. 102, 103 y 104 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

/-! ## Art. 98: quién es persona refugiada -/

/-- Situación de una persona fuera de su país. -/
structure SituacionDeRefugio where
  /-- Temor fundado de persecución por etnia, género, religión, nacionalidad, grupo social u opinión política. -/
  temorFundadoPorMotivoProtegido : Bool := false
  fueraDeSuPais : Bool := true
  /-- No puede o no quiere acogerse a la protección de su país, o regresar si no tiene nacionalidad. -/
  noPuedeONoQuiereAcogerse : Bool := false
  /-- Violencia generalizada, agresión extranjera, conflicto interno, violación masiva de derechos humanos u otras
  circunstancias que perturbaron gravemente el orden público. -/
  vidaAmenazadaPorCrisis : Bool := false
  noPuedeAcogerse : Bool := false
  deriving DecidableEq, Repr

/-- Art. 98, numeral 1: quien "Pudiese ser perseguida" por esos motivos y no pueda o quiera acogerse a la protección
de su país. Numeral 2: quien "Ha huido o no pueda retornar a su país porque su vida, seguridad o libertad ha sido
amenazada por la violencia generalizada" u otras circunstancias "y no pueda acogerse a la protección de su país de
nacionalidad o residencia habitual". También si los hechos ocurrieron después de la salida. -/
def esRefugiada (s : SituacionDeRefugio) : Bool :=
  s.fueraDeSuPais &&
    ((s.temorFundadoPorMotivoProtegido && s.noPuedeONoQuiereAcogerse) ||
      (s.vidaAmenazadaPorCrisis && s.noPuedeAcogerse))

/-- La violencia generalizada basta, sin persecución individual. -/
example : esRefugiada { vidaAmenazadaPorCrisis := true, noPuedeAcogerse := true } = true := by decide

/-! ## Arts. 99, 100 y 101: plazos para pedir y para resolver -/

/-- Quien presenta la solicitud. -/
structure SolicitudDeRefugio where
  diasDesdeElIngreso : Nat
  enTerritorioEcuatoriano : Bool := true
  /-- Caso fortuito o fuerza mayor comprobados y aceptados por la máxima autoridad. -/
  fuerzaMayorAceptada : Bool := false
  /-- Niña, niño o adolescente solo, no acompañado o separado. -/
  ninoSinAcompanante : Bool := false
  deriving DecidableEq, Repr

/-- Art. 100: la solicitud, verbal o escrita, se presenta "dentro de los noventa días posteriores a su ingreso al
territorio nacional". Por "razones de caso fortuito o fuerza mayor debidamente comprobadas" se puede aceptar una
solicitud presentada después.

Art. 99, numeral 9: a niñas, niños y adolescentes solos, no acompañados o separados "no podrá aplicarse la inadmisión
de su solicitud por haberla presentado de manera extemporánea". -/
def solicitudATiempo (s : SolicitudDeRefugio) : Bool :=
  s.enTerritorioEcuatoriano &&
    (decide (s.diasDesdeElIngreso ≤ 90) || s.fuerzaMayorAceptada || s.ninoSinAcompanante)

/-- Para un niño solo no hay plazo. -/
theorem nino_sin_plazo (d : Nat) :
    solicitudATiempo { diasDesdeElIngreso := d, ninoSinAcompanante := true } = true := by
  simp [solicitudATiempo]

example : solicitudATiempo { diasDesdeElIngreso := 90 } = true ∧
    solicitudATiempo { diasDesdeElIngreso := 91 } = false := by decide

/-- Días para resolver. Art. 101: "un plazo máximo de ciento ochenta días que podrá extenderse, por una sola ocasión,
por treinta días cuando el caso requiera de mayores elementos de juicio para la toma de su decisión". -/
def plazoParaResolver (extendido : Bool) : Nat := if extendido then 210 else 180

/-- Art. 102: la segunda entrevista se convoca "dentro del plazo de los ciento ochenta días previstos para resolver la
solicitud". No cabe en los treinta días de extensión. -/
def segundaEntrevistaATiempo (diasDesdeLaSolicitud : Nat) : Bool :=
  decide (diasDesdeLaSolicitud ≤ plazoParaResolver false)

example : segundaEntrevistaATiempo 180 = true ∧ segundaEntrevistaATiempo 200 = false ∧
    200 ≤ plazoParaResolver true := by decide

/-! ## Art. 102: falta a la entrevista -/

/-- Art. 102: si la persona no va a la entrevista "sin la debida justificación, dentro del término de 8 días, se
entenderá que ha desistido de la solicitud de refugio y por ello se dispondrá su archivo inmediato".

Los ocho días son hábiles y corren desde la fecha de la entrevista para presentar la justificación (I-3115).
`justificacion` es el día en que se presentó, si se presentó; también vale antes de la entrevista. -/
def seArchivaPorInasistencia (cal : COGEP.Calendario) (diaDeEntrevista : Nat) (justificacion : Option Nat) : Bool :=
  match justificacion with
  | none => true
  | some d => !(decide (d ≤ diaDeEntrevista) || COGEP.enTermino cal 8 diaDeEntrevista d)

/-- Entrevista un lunes (día 0): la justificación vale hasta el jueves de la semana siguiente (día 10). -/
example : seArchivaPorInasistencia (COGEP.semanaHabil []) 0 (some 10) = false ∧
    seArchivaPorInasistencia (COGEP.semanaHabil []) 0 (some 11) = true := by decide

/-- Quien se justifica dentro de los ocho días de calendario siempre llega a tiempo. -/
theorem ocho_dias_corridos_bastan (cal : COGEP.Calendario) (e d : Nat) (h : COGEP.enPlazo 8 e d = true) :
    seArchivaPorInasistencia cal e (some d) = false := by
  simp [seArchivaPorInasistencia, COGEP.plazo_dentro_de_termino cal h]

/-! ## Art. 103: inadmisión de la solicitud -/

/-- Condenas ejecutoriadas de quien pide refugio, según dónde se dictaron. -/
inductive Condena where
  | ninguna
  | soloEnOtroPais
  | enElEcuador
  deriving DecidableEq, Repr

/-- Calificación de la solicitud tras la entrevista. -/
structure CalificacionDeSolicitud where
  guardaRelacionConElRefugio : Bool := true
  enganoOInduccionAError : Bool := false
  amenazaSegunPronunciamiento : Bool := false
  condena : Condena := .ninguna
  buscaEvadirControles : Bool := false
  deriving DecidableEq, Repr

/-- Art. 103: se inadmite la solicitud manifiestamente infundada, fraudulenta, ilegítima o abusiva. Son infundadas
"aquellas que no guardan relación con los criterios establecidos para la concesión de la condición de refugiado";
fraudulentas, "aquellas que conlleven engaño o la intención de inducir a error"; abusivas, las que se presentan "para
evadir controles o cumplimiento de requisitos o disposiciones migratorias".

Son ilegítimas las de quien se considera una amenaza y las de quien tiene "sentencias condenatorias ejecutoriadas
emitidas en contra de la persona solicitante". El Art. 103 no dice en qué país ni por qué delito (I-3116). -/
def solicitudInadmisible (c : CalificacionDeSolicitud) : Bool :=
  !c.guardaRelacionConElRefugio || c.enganoOInduccionAError || c.amenazaSegunPronunciamiento ||
    c.condena != .ninguna || c.buscaEvadirControles

/-- Art. 103: si la negativa queda firme, la persona "deberá regularizar su situación migratoria o abandonar el país
en un plazo máximo de quince días"; si no lo hace, empieza la deportación. -/
def cabeDeportacionTrasNegativa (diasDesdeLaFirmeza : Nat) (regularizada salio : Bool) : Bool :=
  !regularizada && !salio && decide (15 < diasDesdeLaFirmeza)

example : cabeDeportacionTrasNegativa 15 false false = false ∧ cabeDeportacionTrasNegativa 16 false false = true := by
  decide

/-! ## Art. 104: reconocimiento -/

/-- Requisitos del Art. 104. -/
structure ParaReconocer where
  identificada : Bool := true
  /-- Volvió a su país de origen después de pedir el refugio, sin una excepción autorizada. -/
  volvioSinAutorizacion : Bool := false
  mismaSolicitudEnOtroPais : Bool := false
  amenazaSegunPronunciamiento : Bool := false
  condena : Condena := .ninguna
  deriving DecidableEq, Repr

/-- Art. 104: hace falta "No haber retornado a su país de origen desde que presentó la solicitud, salvo las
excepciones debidamente fundamentadas y autorizadas", no tener en trámite la misma solicitud en otro país, no ser una
amenaza y, según el numeral 5, "No tener sentencias condenatorias ejecutoriadas en el Ecuador emitidas en contra de la
persona solicitante". -/
def cumpleParaReconocer (p : ParaReconocer) : Bool :=
  p.identificada && !p.volvioSinAutorizacion && !p.mismaSolicitudEnOtroPais && !p.amenazaSegunPronunciamiento &&
    p.condena != .enElEcuador

/-- Los Arts. 103 y 104 no piden lo mismo: con una condena dictada solo en otro país se cumplen los requisitos del
Art. 104, pero la solicitud ya se inadmitió por el Art. 103. -/
theorem condena_en_otro_pais :
    cumpleParaReconocer { condena := .soloEnOtroPais } = true ∧
      solicitudInadmisible { condena := .soloEnOtroPais } = true := by decide

/-- Quien tiene una solicitud admisible cumple el numeral 5 del Art. 104, si no lo condenan después. -/
theorem admisible_sin_condena (c : CalificacionDeSolicitud) (h : solicitudInadmisible c = false) :
    cumpleParaReconocer { condena := c.condena } = true := by
  cases hc : c.condena <;> simp_all [solicitudInadmisible, cumpleParaReconocer]

end LeyesEcuador.MovilidadHumana
