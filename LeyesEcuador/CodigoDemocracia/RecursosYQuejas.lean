import LeyesEcuador.CodigoDemocracia.InfraccionesElectorales

/-!
# Reformas electorales, recursos, acción de queja y plazos internos (Código de la Democracia, Arts. 7, 55, 140, 239, 243, 248.2, 270, 272, 380 y 381)

Autor: Daniel Sánchez

En qué plazos se reclaman las decisiones electorales en sede administrativa,
ante el Tribunal Contencioso Electoral y dentro de las organizaciones
políticas, y qué sanción cabe en la acción de queja.
-/

namespace LeyesEcuador.CodigoDemocracia

open Constitucion

/-! ## Reformas en el año electoral -/

/-- Art. 7: "Se prohíbe realizar reformas legales en materia electoral que
entren en vigencia durante el año anterior a la celebración de elecciones que va
a normar." El Código mira la fecha de vigencia; el Art. 117 de la Constitución,
la fecha en que se hace la reforma. Un año son 365 días (I-02). -/
def reformaPermitidaArt7 (diasDeVigenciaHastaLaEleccion : Nat) : Bool :=
  365 < diasDeVigenciaHastaLaEleccion

/-- Si la reforma rige desde que se hace, las dos reglas coinciden. -/
theorem art7_es_art117 (d : Nat) : reformaPermitidaArt7 d = reformaElectoralPermitida d := rfl

/-- Una reforma hecha 400 días antes que rige 200 días antes cumple el Art. 117
y no el Art. 7. -/
example : reformaElectoralPermitida 400 = true ∧ reformaPermitidaArt7 200 = false := by decide

/-- Art. 7: el proyecto que propone el Consejo por una inconstitucionalidad se
considera "en un plazo no mayor de treinta días; de no tratarlo, entrará en
vigencia por el ministerio de la ley". -/
def proyectoArt7EnVigencia (tratado : Bool) (dias : Nat) : Bool := !tratado && 30 < dias

/-! ## Plazos de los organismos electorales -/

/-- Art. 55: la Oficina Consular, "en el plazo máximo de un día", remite los
documentos a la Junta Electoral Especial del Exterior. -/
def remisionConsularATiempo (dias : Nat) (ampliadoPorFuerzaMayor : Bool) : Bool :=
  ampliadoPorFuerzaMayor || dias ≤ 1

/-- Art. 140: el Consejo destituye a los responsables si una Junta Provincial
Electoral suspende el escrutinio injustificadamente "por más de doce (12)
horas". -/
def suspensionDestituye (horas : Nat) (justificada : Bool) : Bool := !justificada && 12 < horas

/-- Art. 239: los sujetos políticos, "dentro del plazo de dos días contados a
partir de su notificación", piden corrección, objetan o impugnan. Art. 243: las
impugnaciones "se presentarán en un plazo de dos días luego de emitida la
resolución" y "El Consejo Nacional Electoral resolverá la impugnación en el
plazo de tres días". -/
def reclamoATiempo (dias : Nat) : Bool := dias ≤ 2

def impugnacionResueltaATiempo (dias : Nat) : Bool := dias ≤ 3

/-- Desde la resolución de la junta hasta la del Consejo pasan a lo más cinco
días. -/
theorem impugnacion_en_cinco_dias (a b : Nat) (ha : reclamoATiempo a = true)
    (hb : impugnacionResueltaATiempo b = true) : a + b ≤ 5 := by
  simp only [reclamoATiempo, impugnacionResueltaATiempo, decide_eq_true_eq] at ha hb
  omega

/-- Las causas ante el Tribunal Contencioso Electoral. -/
inductive CausaTCE where
  | recursoSubjetivo
  | queja
  | infraccion
  | conflictoInterno
  deriving Repr, DecidableEq

/-- Art. 248.2: los recursos subjetivos "se resolverán en el plazo de quince
días contados a partir del día siguiente al de la fecha de admisión a trámite
que deberá realizarse en el plazo máximo de dos días de receptado el expediente
completo". Las quejas, las infracciones y los conflictos internos "se
resolverán en el término de treinta días contados a partir del día siguiente al
de la admisión a trámite". -/
def diasParaResolver : CausaTCE → Nat
  | .recursoSubjetivo => 15
  | .queja => 30
  | .infraccion => 30
  | .conflictoInterno => 30

def diasParaAdmitir : Nat := 2

/-- Un recurso subjetivo se resuelve en 17 días desde que llega el expediente. -/
theorem recurso_subjetivo_en_17_dias : diasParaAdmitir + diasParaResolver .recursoSubjetivo = 17 :=
  rfl

/-! ## Acción de queja -/

/-- Art. 270: la queja se presenta "dentro de los cinco días contados desde la
fecha en que se tuvo conocimiento"; se apela al pleno "en el plazo de dos días
desde la notificación de la sentencia", y el pleno se pronuncia "en el término
de cinco días". -/
def quejaATiempo (dias : Nat) : Bool := dias ≤ 5

def apelacionQuejaATiempo (dias : Nat) : Bool := dias ≤ 2

def diasPlenoQueja : Nat := 5

/-- Art. 270: el servidor responsable es sancionado "con multa desde uno hasta
treinta salarios básicos unificados; y/o con la suspensión de los derechos de
participación hasta por dos años y/o la destitución del cargo". "No podrá
sancionarse con suspensión de derechos de participación ni con destitución del
cargo a los consejeros del Consejo Nacional Electoral y a los jueces del
Tribunal Contencioso Electoral." -/
def sancionQuejaValida (salarios mesesSuspension : Nat) (destitucion esConsejeroOJuez : Bool) :
    Bool :=
  salarios ≤ 30 && mesesSuspension ≤ 24
    && (salarios != 0 || mesesSuspension != 0 || destitucion)
    && (!esConsejeroOJuez || (mesesSuspension == 0 && !destitucion))

/-- A un consejero o juez solo cabe la multa. -/
theorem consejero_solo_multa (s m : Nat) (d : Bool) (h : sancionQuejaValida s m d true = true) :
    m = 0 ∧ d = false ∧ 1 ≤ s := by
  cases d
  · simp only [sancionQuejaValida, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_true, Bool.not_false, Bool.false_eq_true, or_false,
      false_or, and_true] at h
    refine ⟨h.2, rfl, ?_⟩
    omega
  · simp [sancionQuejaValida] at h

/-- La multa de la queja cubre todo el rango de las infracciones leves y graves
y parte de las muy graves. -/
theorem queja_cubre_leves_y_graves (n : Nat) (h : multaValida .leve n = true ∨ multaValida .grave n = true) :
    n ≤ 30 ∧ 1 ≤ n := by
  rcases h with h | h <;>
  · unfold multaValida rangoMulta at h
    dsimp only at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega

/-! ## Revisión y conflictos internos -/

/-- Art. 272: el recurso excepcional de revisión se interpone "dentro de los
cinco años posteriores a la resolución en firme". -/
def revisionATiempo (anios : Nat) : Bool := anios ≤ 5

/-- Art. 380: el estatuto se impugna "dentro de los quince días siguientes a la
fecha en que fueron presentados ante el Consejo Nacional Electoral". -/
def impugnacionEstatutoATiempo (dias : Nat) : Bool := dias ≤ 15

/-- Art. 381: las decisiones internas "deberán ser notificadas a los sujetos
políticos intervinientes dentro de las veinticuatro (24) horas" y se apelan "en
idéntico plazo"; el consejo de disciplina y ética decide "dentro de las
veinticuatro (24) horas de presentado"; su decisión se notifica en el mismo
plazo y "será apelable dentro de las cuarenta y ocho (48) horas ante el Tribunal
Contencioso". -/
def horasInternas : List Nat := [24, 24, 24, 24, 48]

/-- Desde la decisión interna hasta la apelación ante el Tribunal pasan a lo
más seis días. -/
theorem conflicto_interno_en_seis_dias : horasInternas.sum = 6 * 24 := by decide

end LeyesEcuador.CodigoDemocracia
