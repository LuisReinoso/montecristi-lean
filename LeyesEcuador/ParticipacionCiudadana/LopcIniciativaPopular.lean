import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.CodigoDemocracia.ConsultasYRevocatoria
import LeyesEcuador.Constitucion.Legislacion

/-!
# Iniciativa popular normativa (Ley Orgánica de Participación Ciudadana, Arts. 6 a 12)

Autor: Daniel Sánchez

Qué puede proponer la ciudadanía, con cuántas firmas, qué debe traer el proyecto, quién lo admite y
qué pasa si el órgano no lo trata, lo rechaza o la Presidencia lo objeta. Los números se prueban
iguales a los de los Arts. 103 y 135 de la Constitución y 193 y 194 del Código de la Democracia.
La Sentencia 38-14-AN/20 quitó del Art. 10 las palabras "empezar a": en 180 días el órgano debe
tratar la propuesta, no solo empezar a tratarla.
-/

namespace LeyesEcuador.ParticipacionCiudadana

open LeyesEcuador.Constitucion

/-! ## Art. 6: qué se puede proponer -/

/-- Art. 6: la iniciativa "no podrá referirse a crear, modificar o suprimir impuestos, aumentar el
gasto público o modificar la organización territorial político administrativa del país". Las
materias son las del Art. 135 de la Constitución. -/
def materiaPermitidaIniciativa : MateriaProyecto → Bool
  | .impuestos | .aumentoGastoPublico | .divisionPoliticoAdministrativa => false
  | .otra => true

/-- Lo que la ciudadanía no puede proponer es lo que la Constitución reserva a la Presidencia. La
ley extiende el límite a toda norma, también a las ordenanzas. -/
theorem limite_es_la_reserva_presidencial (m : MateriaProyecto) :
    materiaPermitidaIniciativa m = !soloPresidencia m := by
  cases m <;> rfl

/-- Quién propone. -/
inductive ProponenteIniciativa where
  /-- Persona ciudadana; el dato es si goza de sus derechos políticos. -/
  | ciudadania (enGoceDeDerechosPoliticos : Bool)
  /-- Organización social; el dato es si es lícita. -/
  | organizacionSocial (licita : Bool)
  deriving Repr, DecidableEq

/-- Art. 6: pueden proponer normas "Las ciudadanas y los ciudadanos que estén en goce de sus
derechos políticos, así como, organizaciones sociales lícitas". -/
def puedeProponer : ProponenteIniciativa → Bool
  | .ciudadania g => g
  | .organizacionSocial l => l

/-! ## Art. 7: firmas -/

/-- Art. 7: "un número no inferior al cero punto veinticinco por ciento (0.25%) de las personas
inscritas en el registro electoral de la jurisdicción correspondiente". En centésimas de punto. -/
def respaldoIniciativaLopc : Nat := 25

/-- Las tres normas piden el mismo respaldo. -/
theorem respaldo_iniciativa_tres_normas :
    respaldoIniciativaLopc = respaldoMinimo .iniciativaNormativa ∧
      respaldoIniciativaLopc = CodigoDemocracia.respaldoIniciativaArt193 := ⟨rfl, rfl⟩

/-- En un cantón de 40.000 electores bastan 100 firmas para proponer una ordenanza. -/
example : firmasNecesarias .iniciativaNormativa 40000 = 100 := by decide

/-! ## Art. 8: requisitos del proyecto -/

/-- Los requisitos del Art. 8. La calidad de cada pieza la aprecia quien admite. -/
structure ProyectoPopular where
  titulo : Bool
  exposicionDeMotivos : Bool
  propuestaRedactada : Bool
  identidadDeLaComision : Bool
  firmasDeRespaldo : Bool
  descripcionDelProceso : Bool
  unaSolaMateria : Bool
  deriving Repr

/-- Art. 8: "Título o nombre que lo identifique al proyecto de ley"; "Exposición de motivos
conteniendo una explicación sobre el alcance y contenido de las normas"; "La propuesta normativa
adecuadamente redactada"; "se hará constar la identidad de los miembros de la comisión popular
promotora"; "Las firmas de respaldo de acuerdo con la Constitución y la ley"; "La descripción del
proceso de construcción del proyecto de norma presentado". Art. 8: "Toda propuesta normativa debe
regular una sola materia de forma clara y específica." -/
def cumpleRequisitosArt8 (p : ProyectoPopular) : Bool :=
  p.titulo && p.exposicionDeMotivos && p.propuestaRedactada && p.identidadDeLaComision
    && p.firmasDeRespaldo && p.descripcionDelProceso && p.unaSolaMateria

/-- Al proyecto de ley popular que cumple el Art. 8 solo le puede faltar una cosa de las que pide el
Art. 136 de la Constitución: la lista clara de los artículos que deroga o reforma. El Art. 8
solo pide explicar esas normas en la exposición de motivos. -/
theorem lo_que_falta_para_tramitar (p : ProyectoPopular) (derogaciones : Bool)
    (h : cumpleRequisitosArt8 p = true) :
    seTramita ⟨p.unaSolaMateria, p.exposicionDeMotivos, p.propuestaRedactada, derogaciones⟩
      = derogaciones := by
  simp only [cumpleRequisitosArt8, Bool.and_eq_true] at h
  simp only [seTramita, h.1.1.1.1.1.2, h.1.1.1.1.2, h.2, Bool.and_self, Bool.true_and]

/-! ## Art. 9: admisión -/

/-- Art. 9: el órgano "revisará el cumplimiento de los requisitos de admisibilidad y se pronunciará
en el plazo de quince días". -/
def plazoParaAdmitir : Nat := 15

/-- Art. 9: la comisión promotora "podrá subsanarlo en el plazo de treinta días". -/
def plazoParaSubsanar : Nat := 30

/-- Art. 9: la comisión promotora "podrá solicitar su pronunciamiento a la Corte Constitucional,
quien lo hará en el plazo de treinta días". -/
def plazoDeLaCorte : Nat := 30

/-- Qué pasa con la iniciativa tras la revisión. -/
inductive ResultadoAdmision where
  | seAdmite
  /-- Se notifica el incumplimiento y corre el plazo para subsanar. -/
  | seNotificaParaSubsanar
  | noSeAdmite
  deriving Repr, DecidableEq

/-- Art. 9: "No se podrá rechazar la tramitación de una iniciativa popular, salvo el incumplimiento
de uno o varios de los requisitos establecidos en el artículo anterior." Art. 9: "Dicho
incumplimiento se notificará a la comisión popular promotora, quien podrá subsanarlo en el plazo
de treinta días, luego de lo cual, el máximo órgano decidor competente resolverá la procedencia de
la admisibilidad." `notificado` y `hoy` son días; `cumple` es si hoy se cumplen los requisitos. -/
def admision (cumple : Bool) (notificado : Option Nat) (hoy : Nat) : ResultadoAdmision :=
  match cumple, notificado with
  | true, _ => .seAdmite
  | false, none => .seNotificaParaSubsanar
  | false, some n => if hoy - n ≤ plazoParaSubsanar then .seNotificaParaSubsanar else .noSeAdmite

/-- Nadie recibe un rechazo directo: sin notificación previa del incumplimiento no hay
inadmisión. -/
theorem sin_notificacion_no_hay_rechazo (c : Bool) (hoy : Nat) :
    admision c none hoy ≠ .noSeAdmite := by
  cases c <;> simp [admision]

/-- Un proyecto que cumple los requisitos siempre se admite. -/
theorem si_cumple_se_admite (n : Option Nat) (hoy : Nat) : admision true n hoy = .seAdmite := by
  simp [admision]

example : admision false (some 100) 130 = .seNotificaParaSubsanar := by decide
example : admision false (some 100) 131 = .noSeAdmite := by decide

/-- Quiénes integran la comisión de calificación. -/
structure ComisionDeCalificacion where
  primeraFuerza : Nat
  segundaFuerza : Nat
  minorias : Nat
  deriving Repr, DecidableEq

/-- Art. 9: la comisión está "conformada por dos representantes de las dos fuerzas políticas más
votadas y un representante de las minorías". Se lee uno por cada fuerza (I-2707). Art. 9: "De
existir solo dos agrupaciones políticas representadas en el órgano legislativo competente, la
comisión se conformará por dos representantes de la fuerza política más votada y un representante
de la segunda." -/
def comisionDeCalificacion (soloDosAgrupaciones : Bool) : ComisionDeCalificacion :=
  if soloDosAgrupaciones then ⟨2, 1, 0⟩ else ⟨1, 1, 1⟩

/-- Con la lectura de I-2707 la comisión siempre tiene tres integrantes, así que no empata. -/
theorem comision_de_tres (d : Bool) :
    (comisionDeCalificacion d).primeraFuerza + (comisionDeCalificacion d).segundaFuerza
      + (comisionDeCalificacion d).minorias = 3 := by
  cases d <;> rfl

/-- Con solo dos agrupaciones, la primera tiene mayoría en la comisión; con más, ninguna. -/
theorem mayoria_en_la_comision (d : Bool) :
    mayoriaAbsoluta (comisionDeCalificacion d).primeraFuerza 3 = d := by
  cases d <;> decide

/-- Art. 9: "si la Corte Constitucional resolviera que la iniciativa normativa popular fuera
admisible, se procederá a notificar al Consejo Nacional Electoral para su tramitación, caso
contrario, se archivará". Sin pedido a la Corte, la inadmisión queda como está. -/
def siguePeseALaInadmision (pidioALaCorte corteLaAdmite : Bool) : Bool :=
  pidioALaCorte && corteLaAdmite

/-! ## Art. 10: tratamiento en 180 días -/

/-- Hasta dónde llegó el órgano con la propuesta. -/
inductive EtapaDelTratamiento where
  | sinEmpezar
  | empezada
  | decidida
  deriving Repr, DecidableEq

/-- Art. 10: "El órgano con competencia normativa deberá tratar la iniciativa popular normativa, en
el plazo máximo de ciento ochenta días, contados desde la fecha en la que fue notificado por el
Consejo Nacional Electoral; si no lo hace, la propuesta entrará en vigencia de conformidad con la
Constitución." Tratar es conocer, analizar y decidir (Sentencia 38-14-AN/20, párr. 40). -/
def entraEnVigenciaSinDecision (e : EtapaDelTratamiento) (diasDesdeNotificacion : Nat) : Bool :=
  e != .decidida && 180 < diasDesdeNotificacion

/-- Es la misma regla del Art. 194 del Código de la Democracia. -/
theorem vigencia_como_codigo_democracia (e : EtapaDelTratamiento) (n : Nat) :
    entraEnVigenciaSinDecision e n
      = CodigoDemocracia.entraEnVigenciaPorOmision (e == .decidida) n := rfl

/-- La regla hasta 2020, cuando el Art. 10 pedía al órgano "empezar a tratar" la propuesta: con
empezar bastaba. No rige; sirve para medir lo que cambió la sentencia. -/
def entrabaEnVigenciaHasta2020 (e : EtapaDelTratamiento) (diasDesdeNotificacion : Nat) : Bool :=
  e == .sinEmpezar && 180 < diasDesdeNotificacion

/-- La sentencia solo cambia el caso de la propuesta empezada y no decidida. -/
theorem lo_que_cambio_la_sentencia (e : EtapaDelTratamiento) :
    entraEnVigenciaSinDecision e 181 ≠ entrabaEnVigenciaHasta2020 e 181 ↔ e = .empezada := by
  cases e <;> decide

example : entraEnVigenciaSinDecision .empezada 180 = false := by decide
example : entraEnVigenciaSinDecision .decidida 400 = false := by decide

/-! ## Art. 11: consulta popular -/

/-- Qué hizo el órgano con el proyecto. -/
inductive DestinoDelProyecto where
  | aprobadoSinCambios
  /-- Modificado; los datos son si la comisión promotora consintió y si el cambio es relevante. -/
  | modificado (consentida relevante : Bool)
  | rechazado
  deriving Repr, DecidableEq

/-- Art. 11: "En caso de rechazo o modificación no consentida del proyecto de iniciativa popular
normativa por la Asamblea u órgano con competencia normativa, o bien modificación en términos
relevantes, la comisión popular promotora podrá solicitar al Ejecutivo del nivel de gobierno
correspondiente, la convocatoria a consulta popular". La modificación relevante abre la consulta
aunque se haya consentido (I-2708). -/
def puedePedirConsulta : DestinoDelProyecto → Bool
  | .aprobadoSinCambios => false
  | .modificado consentida relevante => !consentida || relevante
  | .rechazado => true

/-- Solo una modificación consentida y sin importancia cierra la consulta. -/
theorem modificacion_que_cierra (c r : Bool) :
    puedePedirConsulta (.modificado c r) = false ↔ c = true ∧ r = false := by
  cases c <;> cases r <;> decide

/-! ## Art. 12: objeción presidencial y cambio de período -/

/-- Lo que puede hacer la Presidencia ante un proyecto aprobado. -/
inductive ObjecionPresidencial where
  | enmienda
  | vetoTotal
  deriving Repr, DecidableEq

/-- Art. 12: ante un proyecto de ley de iniciativa popular, la Presidencia "podrá enmendar el
proyecto, pero no vetarlo totalmente". En los demás proyectos la objeción total sí existe
(Constitución, Art. 138). -/
def objecionPermitida (iniciativaPopular : Bool) : ObjecionPresidencial → Bool
  | .enmienda => true
  | .vetoTotal => !iniciativaPopular

/-- La diferencia pesa un año: tras una objeción total la Asamblea no puede ratificar antes de 365
días, y al proyecto popular esa espera no se le puede imponer. -/
theorem iniciativa_popular_evita_el_anio (dias votos miembros : Nat) (h : dias < 365) :
    ratificaTrasObjecionTotal dias votos miembros = false ∧
      objecionPermitida true .vetoTotal = false :=
  ⟨objecion_total_un_anio dias votos miembros h, rfl⟩

/-- Art. 12: la autoridad "deberá notificar a la comisión popular promotora de forma inmediata, en
el plazo de cinco días desde su recepción". -/
def notificaObjecionATiempo (recepcion notificacion : Nat) : Bool :=
  recepcion == notificacion || COGEP.enPlazo 5 recepcion notificacion

example : notificaObjecionATiempo 10 10 = true := by decide
example : notificaObjecionATiempo 10 15 = true := by decide
example : notificaObjecionATiempo 10 16 = false := by decide

/-- Art. 12: "Una vez emprendido el trámite, la iniciativa popular normativa continuará, no
obstante, la disolución o expiración del mandato del órgano normativo competente." -/
def tramiteContinua (emprendido _seDisolvioOExpiro : Bool) : Bool := emprendido

/-- El fin del mandato del órgano no cambia nada para el trámite. -/
theorem fin_de_mandato_no_archiva (e : Bool) : tramiteContinua e true = tramiteContinua e false :=
  rfl

end LeyesEcuador.ParticipacionCiudadana
