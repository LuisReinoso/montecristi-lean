import LeyesEcuador.CodigoMonetario.ComfSupervision

/-!
# Ámbito y tiempos del control (Ley Orgánica de la Contraloría General del Estado, Arts. 2, 3, 4, 12, 18, 19, 23.1, 96 y 97)

Autor: Daniel Sánchez

Sobre quién y sobre qué bienes llega el control de la Contraloría, hasta cuándo
un recurso sigue siendo público en manos privadas, y en qué momento cabe cada
control: el previo y el continuo los hacen los servidores de la propia entidad;
el posterior, la auditoría.

El inciso final del Art. 2 rige desde el 13-X-2025. Que una entidad financiera
administre o no directamente recursos del Presupuesto General del Estado se
recibe como dato (I-2801). El Art. 3 se lee con la sentencia 003-09-SIN-CC: la
concesión no transfiere el dominio.

Fuente: texto consolidado de Ediciones Legales con reformas hasta el R.O.-5S.
316, 1-VII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.Contraloria

open LeyesEcuador.CodigoMonetario

/-! ## Art. 2: entidades financieras con acciones del Estado -/

/-- Lo que el Art. 2 mira en una entidad para saber si la excluye del control. -/
structure EntidadConAccionesDelEstado where
  esDeDerechoPrivado : Bool
  esDelSistemaFinancieroNacional : Bool
  participacionAccionariaDelEstado : Bool
  administraDirectamenteRecursosDelPresupuesto : Bool
  sometidaALaSuperintendenciaDeBancos : Bool
  deriving Repr, DecidableEq

/-- Art. 2: no están sujetas al control "las personas jurídicas de derecho
privado que formen parte del Sistema Financiero Nacional, con participación
accionaria del Estado, en tanto no administren directamente recursos públicos
provenientes del Presupuesto General del Estado, y se encuentren sometidas a la
supervisión y control de la Superintendencia de Bancos". Son cinco condiciones y
hacen falta todas (I-2801). -/
def excluidaDelControl (e : EntidadConAccionesDelEstado) : Bool :=
  e.esDeDerechoPrivado && e.esDelSistemaFinancieroNacional &&
    e.participacionAccionariaDelEstado && !e.administraDirectamenteRecursosDelPresupuesto &&
    e.sometidaALaSuperintendenciaDeBancos

/-- Un banco privado del que el Estado tiene acciones queda fuera del control;
si pasa a administrar directamente recursos del presupuesto, vuelve a entrar. -/
example : excluidaDelControl ⟨true, true, true, false, true⟩ = true ∧
    excluidaDelControl ⟨true, true, true, true, true⟩ = false := by decide

/-- Art. 2: "si estará sujeto al control de la Contraloría General del Estado las
actuaciones u obligaciones que realicen los accionistas que sean entidades
públicas". Se controla la actuación del accionista público aunque la entidad de
la que es accionista esté excluida. -/
def actuacionControlada (e : EntidadConAccionesDelEstado) (laHaceUnAccionistaPublico : Bool) :
    Bool :=
  laHaceUnAccionistaPublico || !excluidaDelControl e

theorem accionista_publico_siempre_controlado (e : EntidadConAccionesDelEstado) :
    actuacionControlada e true = true := rfl

/-- La exclusión es solo para personas de derecho privado: una entidad pública
del sistema financiero nunca queda excluida por el Art. 2. Sobre ella el control
llega a la gestión administrativa de los recursos públicos y no a la actividad
financiera, como dice el Art. 388 del Código Monetario. -/
theorem banca_publica_no_excluida (e : EntidadConAccionesDelEstado)
    (h : e.esDeDerechoPrivado = false) :
    excluidaDelControl e = false ∧
      actoDeControlValido .contraloria .gestionAdministrativaDeRecursosPublicos = true ∧
      actoDeControlValido .contraloria .actividadFinanciera = false := by
  refine ⟨by simp [excluidaDelControl, h], by decide, by decide⟩

/-! ## Art. 3: cuándo un recurso deja de ser público -/

/-- En qué situación está un recurso público que llegó a manos privadas. -/
inductive SituacionDelRecurso where
  /-- Lo administra una corporación, fundación, compañía u otra entidad privada. -/
  | administradoPorEntidadPrivada
  /-- Se dio en concesión. -/
  | concesionado
  /-- Los títulos que lo representan se transfirieron a privados. -/
  | transferido (conformeALaLey : Bool)
  deriving Repr, DecidableEq

/-- Art. 3: los recursos públicos no pierden su calidad "al ser administrados por
corporaciones, fundaciones, sociedades civiles, compañías mercantiles y otras
entidades de derecho privado", "hasta tanto los títulos, acciones,
participaciones o derechos que representen ese patrimonio, sean transferidos a
personas naturales o personas jurídicas de derecho privado, de conformidad con la
ley". La concesión no es una transferencia (sentencia 003-09-SIN-CC). -/
def sigueSiendoPublico : SituacionDelRecurso → Bool
  | .administradoPorEntidadPrivada => true
  | .concesionado => true
  | .transferido conformeALaLey => !conformeALaLey

/-- Solo hay una forma de que el recurso deje de ser público: la transferencia
hecha conforme a la ley. -/
theorem solo_la_transferencia_legal_lo_privatiza (s : SituacionDelRecurso) :
    sigueSiendoPublico s = false ↔ s = .transferido true := by
  cases s with
  | transferido c => cases c <;> simp [sigueSiendoPublico]
  | _ => simp [sigueSiendoPublico]

/-! ## Arts. 4 y 96: entidades privadas y delegatarias -/

/-- Art. 4: las entidades de derecho privado están sometidas al control
"exclusivamente sobre los bienes, rentas u otras subvenciones de carácter público
de que dispongan, cualesquiera sea su monto". Parte del patrimonio de la entidad
que se puede auditar. -/
def patrimonioAuditable (recursosPublicos _recursosPropios : Nat) : Nat := recursosPublicos

/-- No hay un monto mínimo: basta un centavo público para que haya algo que
auditar, y los recursos propios no cambian la cuenta. -/
theorem sin_monto_minimo (publicos propios : Nat) :
    0 < patrimonioAuditable publicos propios ↔ 0 < publicos := Iff.rfl

/-- Las dos partes de una delegación a la empresa privada. -/
inductive ParteDeLaDelegacion where
  | delegataria
  | institucionDelegante
  deriving Repr, DecidableEq

/-- Art. 4: en la obra pública y los recursos delegados, el control "no se
extenderá a la persona o empresa delegataria, pero si, a la gestión referida a
esa delegación por parte de la institución del Estado delegante". -/
def controlSobreLaDelegacion : ParteDeLaDelegacion → Bool
  | .delegataria => false
  | .institucionDelegante => true

/-- Art. 96: si lo delegado es la prestación de servicios públicos, el control "no
se extenderá a la persona delegataria, pero sí a la gestión referida a esa
delegación por parte de la institución del Estado delegante". -/
def controlSobreElServicioDelegado : ParteDeLaDelegacion → Bool
  | .delegataria => false
  | .institucionDelegante => true

/-- La regla es la misma para la obra delegada (Art. 4) y para el servicio
delegado (Art. 96). -/
theorem delegacion_misma_regla (p : ParteDeLaDelegacion) :
    controlSobreElServicioDelegado p = controlSobreLaDelegacion p := by
  cases p <;> rfl

/-- Art. 97: las personas privadas del Art. 4 "se someterán a su propia
normatividad en materia de contratación", pero su reglamento interno, "cuyo texto
y cumplimiento será materia de auditoría de la Contraloría General del Estado",
es obligatorio. ¿Está en regla la contratación de la entidad privada? -/
def contratacionPrivadaEnRegla (tieneNormativaInterna laCumple : Bool) : Bool :=
  tieneNormativaInterna && laCumple

example : contratacionPrivadaEnRegla false true = false := by decide

/-! ## Arts. 12, 19 y 23.1: cuándo cabe cada control -/

/-- En qué punto está la actividad que se controla. -/
inductive EstadoDeLaActividad where
  | propuesta
  | enEjecucion
  | ejecutada
  deriving Repr, DecidableEq

/-- Formas de control interno y de auditoría que la ley ubica en el tiempo. -/
inductive ControlEnElTiempo where
  /-- Art. 12, literal a. -/
  | previo
  /-- Art. 12, literal b. -/
  | continuo
  /-- Art. 12, literal c. -/
  | posterior
  /-- Art. 19. -/
  | examenEspecial
  /-- Art. 23.1. -/
  | forensePreventiva
  deriving Repr, DecidableEq

/-- Art. 12: en el control previo se analizan las actividades "antes de su
autorización o ejecución"; en el continuo, los servidores "en forma continua
inspeccionarán y constatarán la oportunidad, calidad y cantidad de obras, bienes
y servicios"; el posterior se aplica a las actividades institucionales, "con
posterioridad a su ejecución".

Art. 19: el examen especial también evalúa las actividades "con posterioridad a
su ejecución".

Art. 23.1: la Contraloría "puede realizar auditoría forense preventiva y
concurrente en cualquier momento". -/
def cabe : ControlEnElTiempo → EstadoDeLaActividad → Bool
  | .previo, e => e == .propuesta
  | .continuo, e => e == .enEjecucion
  | .posterior, e => e == .ejecutada
  | .examenEspecial, e => e == .ejecutada
  | .forensePreventiva, _ => true

/-- En cada etapa cabe uno de los tres tiempos del control interno y solo uno. -/
theorem un_tiempo_por_etapa (e : EstadoDeLaActividad) :
    ([ControlEnElTiempo.previo, .continuo, .posterior].filter (cabe · e)).length = 1 := by
  cases e <;> decide

/-- Antes de que la actividad se ejecute, la Contraloría no puede hacer un examen
especial, pero sí una auditoría forense preventiva. -/
theorem antes_solo_la_preventiva :
    cabe .examenEspecial .propuesta = false ∧ cabe .forensePreventiva .propuesta = true := by
  decide

/-- Quién hace el control interno. -/
inductive QuienControla where
  | servidoresDeLaInstitucion
  | unidadDeAuditoriaInterna
  deriving Repr, DecidableEq

/-- Art. 12: en el previo y en el continuo actúan "Los servidores de la
institución"; "La Unidad de Auditoría interna será responsable del control
posterior interno ante las respectivas autoridades". Recibe el estado de la
actividad. -/
def quienHaceElControlInterno : EstadoDeLaActividad → QuienControla
  | .ejecutada => .unidadDeAuditoriaInterna
  | _ => .servidoresDeLaInstitucion

/-! ## Art. 18: lo que la auditoría no puede cambiar -/

/-- Lo que un auditor puede querer hacer con una resolución administrativa. -/
inductive AccionDelAuditor where
  | modificarLaResolucion
  | examinarLaActuacionDelServidor
  deriving Repr, DecidableEq

/-- Art. 18: la auditoría "no podrá modificar las resoluciones adoptadas por los
funcionarios públicos en el ejercicio de sus atribuciones, facultades o
competencias, cuando éstas hubieran definido la situación o puesto término a los
reclamos de los particulares, pero podrá examinar la actuación administrativa del
servidor". Una resolución que no definió la situación no está en esa prohibición;
el artículo tampoco dice que la auditoría pueda cambiarla (I-2802). -/
def prohibidoAlAuditor (definioLaSituacion : Bool) : AccionDelAuditor → Bool
  | .modificarLaResolucion => definioLaSituacion
  | .examinarLaActuacionDelServidor => false

/-- La resolución que ya definió la situación del particular queda como está,
aunque el servidor que la dictó sí pueda ser examinado. -/
theorem resolucion_firme_servidor_examinable :
    prohibidoAlAuditor true .modificarLaResolucion = true ∧
      prohibidoAlAuditor true .examinarLaActuacionDelServidor = false := by decide

end LeyesEcuador.Contraloria
