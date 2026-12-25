import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.CodigoFuncionJudicial.CofjPrincipios

/-!
# Concursos e ingreso (Código Orgánico de la Función Judicial, Arts. 36, 36.1, 37, 52, 54, 55, 57, 65, 66, 67, 68, 69, 70, 72, 73, 74 y 75)

Autor: Daniel Sánchez

A la Función Judicial se entra por concurso de cien puntos, mitad méritos y mitad oposición. Este
módulo sigue a la persona que postula: los requisitos, la nota, la acción afirmativa, la impugnación,
el curso de formación, el banco de elegibles, la aceptación y la posesión.

Los términos se cuentan en días hábiles con `COGEP.enTermino` (I-2503).
-/

namespace LeyesEcuador.CodigoFuncionJudicial

open CodigoTributario (Fecha)

/-! ## Arts. 36 y 36.1: los cien puntos -/

/-- Puntaje de una persona que postula, en puntos enteros. -/
structure Puntaje where
  /-- Méritos por formación, experiencia, capacitación y publicaciones. -/
  meritos : Nat
  /-- Suma de los puntos de acción afirmativa que acredita, antes del tope. -/
  accionAfirmativa : Nat
  /-- Pruebas teóricas y prácticas. -/
  oposicion : Nat
  deriving Repr, DecidableEq

/-- Art. 36.1: "se aplicarán medidas de acción afirmativa que tendrán un valor máximo acumulado de
diez puntos", y se aplican "En la fase de méritos de los concursos de oposición y méritos". -/
def puntosAfirmativos (p : Puntaje) : Nat := min p.accionAfirmativa 10

/-- Art. 36: se califica "sobre un total de cien puntos, distribuidos cincuenta puntos en la fase de
méritos y cincuenta en la fase de oposición." La acción afirmativa entra en los cincuenta de méritos
y no los puede pasar (I-2504). -/
def puntajeTotal (p : Puntaje) : Nat :=
  min (p.meritos + puntosAfirmativos p) 50 + min p.oposicion 50

/-- Nadie pasa de cien puntos, tenga los méritos y las condiciones que tenga. -/
theorem puntaje_a_lo_sumo_cien (p : Puntaje) : puntajeTotal p ≤ 100 := by
  simp only [puntajeTotal]; omega

/-- La acción afirmativa mueve el resultado diez puntos como máximo. -/
theorem accion_afirmativa_a_lo_sumo_diez (m a o : Nat) :
    puntajeTotal ⟨m, a, o⟩ ≤ puntajeTotal ⟨m, 0, o⟩ + 10 := by
  simp only [puntajeTotal, puntosAfirmativos]; omega

/-- Y nunca resta. -/
theorem accion_afirmativa_no_resta (m a o : Nat) :
    puntajeTotal ⟨m, 0, o⟩ ≤ puntajeTotal ⟨m, a, o⟩ := by
  simp only [puntajeTotal, puntosAfirmativos]; omega

/-- Quien ya tiene los cincuenta puntos de méritos no gana nada con ella. -/
theorem sin_efecto_con_meritos_completos (m a o : Nat) (h : 50 ≤ m) :
    puntajeTotal ⟨m, a, o⟩ = puntajeTotal ⟨m, 0, o⟩ := by
  simp only [puntajeTotal, puntosAfirmativos]; omega

/-- Condiciones de acción afirmativa que nombra el Art. 36.1. La lista está abierta ("Entre
otras"). -/
inductive CondicionAfirmativa where
  | mujer
  | puebloONacionalidad
  | quintilUnoODos
  | discapacidadAcreditada
  | enfermedadCatastroficaAcreditada
  | movilidadHumana
  /-- Con los años de domicilio en zona rural. -/
  | domicilioRural (anios : Nat)
  deriving Repr, DecidableEq

/-- Art. 36.1, numeral 7: "Estar domiciliada o domiciliado durante los últimos cinco años en una
zona rural." Las demás condiciones no piden tiempo. -/
def daPuntajeAfirmativo : CondicionAfirmativa → Bool
  | .domicilioRural anios => decide (5 ≤ anios)
  | _ => true

example : daPuntajeAfirmativo (.domicilioRural 4) = false := by decide

/-- Instrumentos con los que se quiere calificar a una persona. -/
inductive Prueba where
  | teorica
  | practica
  | psicologica
  | entrevista
  deriving Repr, DecidableEq

/-- Art. 36: en la oposición se rinden "pruebas de conocimiento teóricas y prácticas, que sumadas sus
calificaciones darán un total de cincuenta puntos. Se prohíbe las entrevistas." La prueba psicológica
es previa: verifica la idoneidad y no da puntos. -/
def daPuntosEnOposicion : Prueba → Bool
  | .teorica | .practica => true
  | .psicologica | .entrevista => false

/-! ## Arts. 37, 52, 55 y 57: requisitos de ingreso -/

/-- Lo que se mira de quien postula a una carrera judicial, fiscal o de la defensoría. -/
structure Postulante where
  ecuatoriano : Bool
  enGoceDerechosPoliticos : Bool
  probidadDiligenciaYResponsabilidad : Bool
  tituloTercerNivelReconocido : Bool
  certificadoDeCalificaciones : Bool
  certificadoDePractica : Bool
  /-- Obtuvo el título antes de expedirse el reglamento de la práctica preprofesional. -/
  tituloAnteriorAlReglamentoDePractica : Bool
  relacionDeMotivaciones : Bool
  declaracionJuradaSinCondenas : Bool
  examenesDeConfianza : Bool
  deriving Repr, DecidableEq

/-- Art. 55: "Ser ecuatoriana o ecuatoriano y hallarse en goce de los derechos de participación
política", y "Acreditar probidad, diligencia y responsabilidad en el cumplimiento de sus
obligaciones". -/
def requisitosGenerales (p : Postulante) : Bool :=
  p.ecuatoriano && p.enGoceDerechosPoliticos && p.probidadDiligenciaYResponsabilidad

/-- Art. 57: "deberá ser abogada o abogado con título de tercer nivel legalmente reconocido", y
presenta calificaciones, certificado de práctica, motivaciones y declaración juramentada. El
certificado de práctica "es válido para quienes hubieren obtenido su título con posterioridad a la
expedición del reglamento que regula la práctica pre profesional obligatoria."

Art. 37: "Todo profesional que ingrese al servicio de la Función Judicial y para su permanencia,
deberá pasar los exámenes de confianza". -/
def cumpleRequisitosDeCarrera (p : Postulante) : Bool :=
  requisitosGenerales p && p.tituloTercerNivelReconocido && p.certificadoDeCalificaciones &&
    (p.certificadoDePractica || p.tituloAnteriorAlReglamentoDePractica) &&
    p.relacionDeMotivaciones && p.declaracionJuradaSinCondenas && p.examenesDeConfianza

/-- A quien se graduó antes del reglamento no se le pide el certificado de práctica. -/
example : cumpleRequisitosDeCarrera
    ⟨true, true, true, true, true, false, true, true, true, true⟩ = true := by decide

/-- Para entrar a cualquier carrera hay que ser ecuatoriano. El Art. 200 de la Constitución no lo
pide a los notarios (`CofjNotarias.lean`). -/
theorem carrera_exige_nacionalidad (p : Postulante) (h : cumpleRequisitosDeCarrera p = true) :
    p.ecuatoriano = true ∧ p.tituloTercerNivelReconocido = true := by
  simp only [cumpleRequisitosDeCarrera, requisitosGenerales, Bool.and_eq_true] at h
  simp_all

/-- Art. 52: "El ingreso a las carreras de la Función Judicial se hará a la categoría uno, salvo los
casos en que la Constitución y la ley permiten el ingreso a distinta categoría." -/
def categoriaDeIngreso (excepcionLegal : Option Nat) : Nat := excepcionLegal.getD 1

/-- Art. 52: "Todo ingreso de personal a la Función Judicial se realizará mediante concurso público de
oposición y méritos, sujeto a procesos de impugnación, control social". Son las tres exigencias del
Art. 176 de la Constitución. -/
def ingresoValido (concurso impugnacion controlSocial : Bool) : Bool :=
  concurso && impugnacion && controlSocial

theorem ingreso_como_constitucion (c i s : Bool) :
    ingresoValido c i s = Constitucion.designacionJudicialValida c i s := rfl

/-! ## Arts. 54, 66, 69, 70, 72 y 73: del concurso al banco de elegibles -/

/-- Art. 54: si nadie aprueba, el concurso se declara desierto y se hace otro "en el que no podrán
participar quienes participaron en el concurso que fue declarado desierto." -/
def puedeParticiparEnElNuevo (participoEnElDesierto : Bool) : Bool := !participoEnElDesierto

/-- Art. 66: la impugnación se presenta en un término "no menor a tres ni mayor a ocho días a contarse
desde que se haga público el listado de elegibles." -/
def terminoDeImpugnacionValido (dias : Nat) : Bool := decide (3 ≤ dias ∧ dias ≤ 8)

/-- Art. 66: "La impugnación se presentará por escrito, con firma de responsabilidad y deberá estar
necesariamente acompañada de los medios de prueba correspondientes." -/
def impugnacionAdmisible (cal : COGEP.Calendario) (termino publicacion presentacion : Nat)
    (escrita firmada conPruebas : Bool) : Bool :=
  terminoDeImpugnacionValido termino && COGEP.enTermino cal termino publicacion presentacion &&
    escrita && firmada && conPruebas

/-- Sea cual sea el término que fije el concurso, a los tres días calendario siempre se está a
tiempo. -/
theorem tres_dias_siempre_alcanzan (cal : COGEP.Calendario) (t p a : Nat)
    (ht : terminoDeImpugnacionValido t = true) (h : COGEP.enPlazo 3 p a = true) :
    impugnacionAdmisible cal t p a true true true = true := by
  have h3 := COGEP.plazo_dentro_de_termino cal h
  have ht' : 3 ≤ t := by
    simp only [terminoDeImpugnacionValido, decide_eq_true_eq] at ht; exact ht.1
  simp [impugnacionAdmisible, ht, COGEP.enTermino_mono_dias cal ht' h3]

/-- Etapas del curso de formación inicial. -/
inductive EtapaDeFormacion where
  | general
  | perfilEspecifico
  | practica
  deriving Repr, DecidableEq

/-- Art. 69: quien no acepta el perfil que se le asigna "deberá correr con los gastos deformación del
perfil específico de su preferencia." Y si al terminar el perfil quiere cambiarlo, repite la etapa y
"se suspenderá la beca durante esta nueva etapa". -/
def becaCubrePerfil (aceptaElAsignado cambiaDePerfilAlTerminar : Bool) : Bool :=
  aceptaElAsignado && !cambiaDePerfilAlTerminar

/-- Art. 70: "En ningún caso, la nota mínima para aprobar los cursos será inferior al ochenta por
ciento." La nota mínima que fija el reglamento vale si no baja de ese piso. -/
def notaMinimaValida (porcentajeMinimo : Nat) : Bool := decide (80 ≤ porcentajeMinimo)

/-- Quien saca menos del ochenta por ciento no aprueba con ningún reglamento válido. -/
theorem bajo_ochenta_no_aprueba (minimo nota : Nat) (h : notaMinimaValida minimo = true)
    (hn : nota < 80) : ¬ minimo ≤ nota := by
  simp only [notaMinimaValida, decide_eq_true_eq] at h; omega

/-- Art. 72: "La permanencia en el banco de elegibles será de seis años." -/
def sigueEnElBanco (ingresoAlBanco hoy : Fecha) (nombrado : Bool) : Bool :=
  !nombrado && dentroDeAnios ingresoAlBanco 6 hoy

example : sigueEnElBanco ⟨2020, 9, 30⟩ ⟨2026, 9, 30⟩ false = true ∧
    sigueEnElBanco ⟨2020, 9, 30⟩ ⟨2026, 10, 1⟩ false = false := by decide

/-- Art. 73: las autoridades deben nombrar "al concursante que haya obtenido el mejor puntaje en el
concurso", y si hay varias vacantes "se nombrará, en su orden, a los concursantes que hayan obtenido
los puntajes que siguen al primero." `lista` viene ordenada de mayor a menor. -/
def nombrados (lista : List Nat) (vacantes : Nat) : List Nat := lista.take vacantes

/-- Quien queda fuera no tiene más puntos que ninguno de los nombrados. -/
theorem nadie_mejor_queda_fuera (lista : List Nat) (vacantes : Nat)
    (h : lista.Pairwise (· ≥ ·)) :
    ∀ x ∈ nombrados lista vacantes, ∀ y ∈ lista.drop vacantes, y ≤ x := by
  intro x hx y hy
  rw [← List.take_append_drop vacantes lista] at h
  exact (List.pairwise_append.mp h).2.2 x hx y hy

/-! ## Arts. 74 y 75: aceptar y posesionarse -/

/-- Art. 74: la persona ganadora "debe aceptar o rechazar el cargo en el término de tres días." "La
falta de aceptación expresa del cargo por parte de la ganadora o ganador, en el término previsto en
el inciso anterior, se entenderá como rechazo del cargo." -/
def aceptaElCargo (cal : COGEP.Calendario) (designacion : Nat) (aceptacion : Option Nat) : Bool :=
  match aceptacion with
  | none => false
  | some d => COGEP.enTermino cal 3 designacion d

/-- Callar es rechazar. -/
theorem silencio_es_rechazo (cal : COGEP.Calendario) (d : Nat) : aceptaElCargo cal d none = false := rfl

/-- Art. 75: la posesión es "en el término máximo de quince días contados desde la fecha del
nombramiento." La autoridad "podrá, por una sola vez y por motivos justificados, conceder una
prórroga para la posesión, la que no excederá el término de quince días." La prórroga se suma al
término inicial (I-2505). -/
def terminoDePosesion (prorrogaJustificada : Option Nat) : Nat :=
  15 + min (prorrogaJustificada.getD 0) 15

/-- Nadie tiene más de treinta días hábiles para posesionarse. -/
theorem posesion_a_lo_sumo_treinta (p : Option Nat) :
    15 ≤ terminoDePosesion p ∧ terminoDePosesion p ≤ 30 := by
  simp only [terminoDePosesion]; omega

/-- Art. 75: "El nombramiento caducará si la persona nombrada no se posesiona del cargo, dentro de los
plazos señalados en este artículo." -/
def nombramientoCaduca (cal : COGEP.Calendario) (nombramiento : Nat) (prorroga : Option Nat)
    (posesion : Option Nat) : Bool :=
  match posesion with
  | none => true
  | some d => !COGEP.enTermino cal (terminoDePosesion prorroga) nombramiento d

/-- Nombrada un lunes (día 0), sin feriados, puede posesionarse hasta el lunes de la cuarta semana
(día 21); el martes ya caducó. -/
example : nombramientoCaduca (COGEP.semanaHabil []) 0 none (some 21) = false ∧
    nombramientoCaduca (COGEP.semanaHabil []) 0 none (some 22) = true := by decide

/-- Art. 75: si la ganadora no acepta o no se posesiona, se declara ganador a "la o el participante que
haya obtenido el segundo mayor puntaje y así sucesivamente". Recibe la lista en orden de puntaje y si
cada persona aceptó y se posesionó a tiempo. -/
def ocupaElCargo (participantes : List (Nat × Bool)) : Option Nat :=
  (participantes.find? (·.2)).map (·.1)

example : ocupaElCargo [(95, false), (91, true), (90, true)] = some 91 := by decide

/-- Si nadie acepta, la lista no llena el cargo. -/
theorem nadie_acepta (l : List (Nat × Bool)) (h : ∀ p ∈ l, p.2 = false) : ocupaElCargo l = none := by
  simp only [ocupaElCargo, Option.map_eq_none_iff, List.find?_eq_none]
  intro p hp; simp [h p hp]

/-! ## Arts. 65, 67 y 68: del examen al curso -/

/-- Art. 65: "el orden de los puntajes será vinculante y obligatorio para el acceso al programa de formación inicial." Art. 67: entran a la lista de
candidatos "acorde con el número de cupos disponibles y en el orden de los puntajes obtenidos en las pruebas de selección." `puntajes` viene
ordenada de mayor a menor. -/
def candidatosAFormacion (puntajes : List Nat) (cupos : Nat) : List Nat := puntajes.take cupos

/-- Aprobar no asegura un cupo: con tres aprobados y dos cupos, el tercero no entra. -/
example : candidatosAFormacion [92, 88, 85] 2 = [92, 88] := by decide

/-- Cómo termina el curso de formación inicial. -/
inductive FinDelCurso where
  | aprueba
  | repruebaPorNegligencia
  | repruebaSinNegligencia
  | abandonaSinJustaCausa
  | abandonaConJustaCausa
  | desiste
  deriving Repr, DecidableEq

/-- Art. 68: la garantía cubre el reembolso de la beca "en caso de no aprobar por negligencia, abandonar sin justa causa o desistir del curso." -/
def devuelveLaBeca : FinDelCurso → Bool
  | .repruebaPorNegligencia | .abandonaSinJustaCausa | .desiste => true
  | _ => false

/-- Quien estudió y reprobó no devuelve la beca. -/
example : devuelveLaBeca .repruebaSinNegligencia = false ∧ devuelveLaBeca .desiste = true := by decide

end LeyesEcuador.CodigoFuncionJudicial
