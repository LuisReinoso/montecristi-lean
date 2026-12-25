import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.Constitucion.Educacion
import LeyesEcuador.EducacionSuperior.LoesAutoridades
import LeyesEcuador.EducacionSuperior.LoesCalidad
import LeyesEcuador.EducacionSuperior.LoesCogobierno
import LeyesEcuador.EducacionSuperior.LoesCreacion

/-!
# El CES, el CACES y la Asamblea del Sistema (Ley Orgánica de Educación Superior, Arts. 166 a 171, 173 a 177, 186, 188 a 190 y 192)

Autor: Daniel Sánchez

Quiénes integran el Consejo de Educación Superior (CES), el Consejo de
Aseguramiento de la Calidad (CACES) y la Asamblea del Sistema, qué requisitos
se les pide, cuánto duran, cómo se elige a sus presidentes y qué pasa si el CES
no contesta a tiempo una solicitud de carrera nueva.

El voto dirimente se lee como voto que decide los empates (I-2425). Una
respuesta que llega después de los cuarenta y cinco días ya no puede negar la
carrera (I-2426). Los cinco años que se piden a un consejero del CACES deben
reunirse en la cátedra o en la evaluación, sin sumar ambas (I-2427).

Fuente: Ley Orgánica de Educación Superior, texto consolidado de Lexis con
última reforma del 14-VIII-2026. La sentencia 7-17-IN/22 condicionó el literal
o del Art. 169 y la 35-17-IN/22 desestimó la demanda contra el segundo inciso
del Art. 168 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.EducacionSuperior

/-! ## Arts. 167 y 168: integración del CES -/

inductive MiembroDelCES where
  | representanteDelEjecutivo
  | academico
  | representanteEstudiantil
  /-- Tres rectores de la Asamblea del Sistema y un consejero del CACES. -/
  | delegadoPermanente
  deriving DecidableEq, Repr

/-- Art. 167: "Cuatro representantes del Ejecutivo", "Seis académicos elegidos por
concurso público de merecimientos y oposición", "Tres representantes de las y los
estudiantes que participarán en las sesiones con voz" y cuatro delegados
permanentes: "Tres representantes de la Asamblea del Sistema de Educación
Superior designados por su Directorio" y "Un consejero del Consejo de
Aseguramiento de la Calidad de la Educación Superior". -/
def puestosEnElCES : MiembroDelCES → Nat
  | .representanteDelEjecutivo => 4
  | .academico => 6
  | .representanteEstudiantil => 3
  | .delegadoPermanente => 4

/-- Art. 167: los estudiantes "participarán en las sesiones con voz" y los
delegados permanentes "tendrán derecho a voz, sin voto". -/
def tieneVotoEnElCES : MiembroDelCES → Bool
  | .representanteDelEjecutivo => true
  | .academico => true
  | _ => false

/-- Puestos con derecho a voto: diez. -/
def votosDelCES : Nat :=
  [MiembroDelCES.representanteDelEjecutivo, .academico, .representanteEstudiantil,
    .delegadoPermanente].foldl
    (fun n m => n + if tieneVotoEnElCES m then puestosEnElCES m else 0) 0

/-- Art. 167: el Presidente es elegido "de entre sus miembros por la mayoría de
sus integrantes con derecho a voto" y "tendrá grado académico de doctor
equivalente a PhD". Los delegados permanentes no integran el Consejo. -/
def puedePresidirElCES (m : MiembroDelCES) (tienePhD : Bool) (votos : Nat) : Bool :=
  m != .delegadoPermanente && tienePhD && Constitucion.mayoriaAbsoluta votos votosDelCES

/-- Hacen falta seis votos: los seis académicos pueden elegir solos al
Presidente y los cuatro representantes del Ejecutivo no. -/
theorem los_academicos_pueden_elegir_solos :
    puedePresidirElCES .academico true (puestosEnElCES .academico) = true ∧
      puedePresidirElCES .representanteDelEjecutivo true
        (puestosEnElCES .representanteDelEjecutivo) = false := by decide

/-- Art. 167: los estudiantes "deberán tener un promedio académico general
académico equivalente a Muy Buena y haber aprobado al menos el 80% de la malla
curricular correspondiente a su carrera". Son elegidos "por concurso de oposición
y méritos". -/
def requisitosEstudianteDelCES (promedioMuyBueno : Bool) (aprobados malla : Nat)
    (ganoElConcurso : Bool) : Bool :=
  promedioMuyBueno && Constitucion.alMenos 80 100 aprobados malla && ganoElConcurso

/-- El CES pide más malla aprobada que el cogobierno: quien cumple para el CES
y presenta un plan de trabajo cumple para representar a los estudiantes en su
universidad (Art. 61). -/
theorem estudiante_del_ces_sirve_en_cogobierno (p g : Bool) (a m : Nat)
    (h : requisitosEstudianteDelCES p a m g = true) :
    requisitosRepresentanteEstudiantil p a m true = true := by
  simp only [requisitosEstudianteDelCES, requisitosRepresentanteEstudiantil, Constitucion.alMenos,
    Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨⟨h.1.1, by omega⟩, trivial⟩

/-- Art. 167, literales a y b: los representantes del Ejecutivo deben "tener al
menos título de cuarto nivel registrado" y los académicos "cumplir los mismos
requisitos necesarios para ser Rector universitario o politécnico". Art. 168: no
pueden posesionarse las máximas autoridades de las instituciones reguladas,
"salvo que hayan renunciado previamente a esos cargos"; el modelo lo aplica a los
académicos, de quienes habla ese inciso. -/
def requisitosConVotoEnElCES (m : MiembroDelCES) (cuartoNivelRegistrado : Bool)
    (a : AspiranteAAutoridad) (ganoElConcurso esMaximaAutoridad renuncio : Bool) : Bool :=
  match m with
  | .representanteDelEjecutivo => cuartoNivelRegistrado
  | .academico => requisitosRector false a && ganoElConcurso && (!esMaximaAutoridad || renuncio)
  | _ => false

/-! ## Votaciones y voto dirimente -/

/-- Resultado de una votación. El voto del Presidente ya está contado en
`aFavor` o `enContra`. Art. 170, literal d: el Presidente ejerce "el voto de
calidad en caso de empate en la votación de resoluciones del Pleno" (I-2425). -/
def apruebaConDirimente (aFavor enContra : Nat) (presidenteAFavor : Bool) : Bool :=
  decide (enContra < aFavor) || (decide (aFavor = enContra) && presidenteAFavor)

/-- El voto dirimente no cambia lo que ya tiene mayoría. -/
theorem dirimente_solo_en_empate (f c : Nat) (h : f ≠ c) :
    apruebaConDirimente f c true = apruebaConDirimente f c false := by
  simp [apruebaConDirimente, h]

/-- En el CES pleno, los cuatro votos del Ejecutivo y uno académico empatan
cinco a cinco y decide el Presidente. -/
example : apruebaConDirimente 5 5 true = true ∧ apruebaConDirimente 5 5 false = false := by decide

/-! ## Arts. 166, 168, 171 y 175: incompatibilidades, período y reelección -/

/-- Arts. 166 y 171: los miembros de los dos consejos "no podrán ser autoridades
ejecutivas o académicas de las instituciones objeto de regulación". Es la regla
del Art. 353, numeral 2, de la Constitución para el organismo de acreditación. -/
def compatibleConSerConsejero (esAutoridadDeInstitucionRegulada : Bool) : Bool :=
  Constitucion.acreditadorBienIntegrado esAutoridadDeInstitucionRegulada

/-- Arts. 166, 171 y 175: los consejeros, "terminada su gestión, ya sea por
conclusión del periodo o por renuncia, no podrán postularse para ser máximas
autoridades". Son dos años; un año tiene 365 días (I-02). -/
def exconsejeroPuedePostularse (diasDesdeElFinDeLaGestion : Nat) : Bool :=
  decide (2 * 365 ≤ diasDesdeElFinDeLaGestion)

/-- Arts. 168 y 175: los miembros de los dos consejos duran cinco años y se
reeligen "por una sola vez". `periodosPrevios` cuenta los ya ejercidos. -/
def consejeroPuedeRepetir (periodosPrevios : Nat) : Bool := decide (periodosPrevios ≤ 1)

/-- Es el mismo límite que tienen los rectores. -/
theorem consejeros_como_rectores (n : Nat) :
    consejeroPuedeRepetir n = puedeSerAutoridadOtraVez n := rfl

/-! ## Art. 169: atribuciones con plazo -/

/-- Art. 169, literal a: el Plan de Desarrollo del Sistema "se diseñará y aprobará
durante los primeros noventa (90) días de gestión de los consejeros". -/
def planAprobadoATiempo (diasDeGestion : Nat) : Bool := decide (diasDeGestion ≤ 90)

inductive EstadoDeLaSolicitud where
  | enTramite
  | autorizada
  | negada
  deriving DecidableEq, Repr

/-- Art. 169, literal f: "El término para el tratamiento de una solicitud de
autorización de creación de carreras o programas de grado o postgrado es de hasta
cuarenta y cinco días, transcurridos los cuales, de no darse una respuesta, se
considerará que se ha atendido favorablemente lo solicitado". `respuesta` es el
día de la respuesta y su sentido. Una respuesta posterior al vencimiento no
cambia lo ya autorizado (I-2426). -/
def estadoDeLaSolicitud (cal : COGEP.Calendario) (solicitud hoy : Nat)
    (respuesta : Option (Nat × Bool)) : EstadoDeLaSolicitud :=
  let vencido := decide (solicitud < hoy) && !COGEP.enTermino cal 45 solicitud hoy
  match respuesta with
  | some (dia, favorable) =>
      if COGEP.enTermino cal 45 solicitud dia && decide (dia ≤ hoy) then
        if favorable then .autorizada else .negada
      else if vencido then .autorizada else .enTramite
  | none => if vencido then .autorizada else .enTramite

/-- Si ya venció el término y no hubo respuesta, la carrera queda autorizada. -/
theorem silencio_autoriza_la_carrera (cal : COGEP.Calendario) (s h : Nat) (h1 : s < h)
    (h2 : COGEP.enTermino cal 45 s h = false) :
    estadoDeLaSolicitud cal s h none = .autorizada := by
  simp [estadoDeLaSolicitud, h1, h2]

/-- El silencio del CES vale distinto según lo que se pida: autoriza una carrera
y no autoriza una universidad (Art. 112). -/
theorem silencio_carrera_y_universidad (cal : COGEP.Calendario) (s h : Nat) (h1 : s < h)
    (h2 : COGEP.enTermino cal 45 s h = false) :
    estadoDeLaSolicitud cal s h none = .autorizada ∧ aprobadoPorSilencio (h - s) = false :=
  ⟨silencio_autoriza_la_carrera cal s h h1 h2, rfl⟩

set_option maxRecDepth 4000 in
/-- Sin feriados y con solicitud un lunes, el término acaba el lunes de la
novena semana siguiente (día 63). La negativa del día 63 vale y la del 64 no. -/
example : estadoDeLaSolicitud (COGEP.semanaHabil []) 0 63 none = .enTramite ∧
    estadoDeLaSolicitud (COGEP.semanaHabil []) 0 64 none = .autorizada ∧
    estadoDeLaSolicitud (COGEP.semanaHabil []) 0 70 (some (63, false)) = .negada ∧
    estadoDeLaSolicitud (COGEP.semanaHabil []) 0 70 (some (64, false)) = .autorizada := by decide

/-- Art. 169, literal o: el CES puede suspender los recursos de las universidades
que operan "bajo acuerdos y convenios internacionales" cuando la evaluación o el
informe de Contraloría "concluya que la institución ha pagado con recursos
fiscales valores que no debieron ser asumidos con recursos públicos". La
sentencia 7-17-IN/22 exige debido proceso en la evaluación y en la sanción. -/
def suspensionPorPagosIndebidosValida (evaluacionOContraloriaLoConcluye
    debidoProcesoEnLaEvaluacion debidoProcesoEnLaSancion : Bool) : Bool :=
  evaluacionOContraloriaLoConcluye && debidoProcesoEnLaEvaluacion && debidoProcesoEnLaSancion

/-! ## Arts. 173 a 177: CACES -/

/-- Art. 173: las instituciones, carreras y programas "deberán someterse en forma
obligatoria a la evaluación externa y a la acreditación". En cambio, "La
participación en los procesos de evaluación orientados a obtener la cualificación
académica de calidad superior será voluntaria." -/
def evaluacionObligatoria : FinDeLaEvaluacion → Bool
  | .acreditacion => true
  | .cualificacion => false

/-- Art. 174, literal g: "La vigencia de este certificado será al menos de tres
años". -/
def vigenciaDelCertificadoValida (anios : Nat) : Bool := decide (3 ≤ anios)

/-- Quién nombra a cada consejero del CACES. Art. 175: "Tres académicos
seleccionados por concurso público de méritos y oposición" y "Tres académicos
designados por el Presidente de la República". -/
inductive OrigenEnElCACES where
  | concurso
  | designadoPorElPresidente
  deriving DecidableEq, Repr

/-- Art. 175: "Tres académicos" de cada origen. -/
def puestosEnElCACES (_ : OrigenEnElCACES) : Nat := 3

/-- Art. 176: el Presidente del CACES "será electo de entre los miembros delegados
del Ejecutivo por un período fijo de cinco años" y "tendrá voto dirimente". -/
def puedePresidirElCACES (o : OrigenEnElCACES) (periodosPrevios : Nat) : Bool :=
  o == .designadoPorElPresidente && consejeroPuedeRepetir periodosPrevios

/-- Los tres designados por el Presidente de la República bastan para aprobar
una resolución del CACES en pleno contra los tres del concurso, porque quien
preside es siempre uno de ellos y dirime el empate. Al revés no ocurre. -/
theorem los_designados_deciden_en_el_caces :
    apruebaConDirimente (puestosEnElCACES .designadoPorElPresidente) (puestosEnElCACES .concurso)
        (puedePresidirElCACES .designadoPorElPresidente 0) = true ∧
      apruebaConDirimente (puestosEnElCACES .concurso)
        (puestosEnElCACES .designadoPorElPresidente)
        (puedePresidirElCACES .concurso 0) = false := by decide

/-- Arts. 175 y 177: los consejeros deben "cumplir los mismos requisitos exigidos
para ser rector de una universidad o escuela politécnica", tener "título
profesional y grado académico de doctorado" y acreditar "el desempeño de la
cátedra universitaria o experiencia en procesos de evaluación y acreditación de
instituciones de educación superior por cinco años o más" (I-2427). -/
def requisitosConsejeroDelCACES (a : AspiranteAAutoridad)
    (aniosDeCatedraUniversitaria aniosEnEvaluacion : Nat) : Bool :=
  requisitosRector false a && a.tituloProfesional && a.grado == .doctorado &&
    (decide (5 ≤ aniosDeCatedraUniversitaria) || decide (5 ≤ aniosEnEvaluacion))

/-- Puede haber quien cumpla para rector y no para el CACES: `rectorJusto` tiene
tres años de cátedra. -/
theorem rector_no_implica_consejero :
    requisitosRector false rectorJusto = true ∧
      requisitosConsejeroDelCACES rectorJusto 3 4 = false ∧
      requisitosConsejeroDelCACES rectorJusto 5 0 = true := by decide

/-! ## Arts. 186 a 192: Asamblea del Sistema y su Directorio -/

/-- Art. 186: la Asamblea se forma con "Todos los rectores de las universidades y
escuelas politécnicas públicas y particulares", un profesor titular principal
"por cada universidad y escuela politécnica pública", dos por las particulares,
"Seis representantes de las y los estudiantes", "Ocho rectores representantes de
los institutos superiores" y "Dos representantes de las y los servidores y las y
los trabajadores universitarios y politécnicos". -/
def miembrosDeLaAsamblea (publicas particulares : Nat) : Nat :=
  (publicas + particulares) + publicas + 2 + 6 + 8 + 2

/-- Art. 186: rectores en la Asamblea, contando "Ocho rectores representantes de
los institutos superiores". -/
def rectoresEnLaAsamblea (publicas particulares : Nat) : Nat := publicas + particulares + 8

/-- Los rectores tienen la mayoría absoluta de la Asamblea en cuanto hay tres
universidades particulares, sin que importe cuántas públicas haya. -/
theorem mayoria_de_rectores (pub par : Nat) :
    Constitucion.mayoriaAbsoluta (rectoresEnLaAsamblea pub par) (miembrosDeLaAsamblea pub par)
        = true ↔ 3 ≤ par := by
  unfold Constitucion.mayoriaAbsoluta rectoresEnLaAsamblea miembrosDeLaAsamblea
  constructor
  · intro h
    have := of_decide_eq_true h
    omega
  · intro h
    exact decide_eq_true (by omega)

/-- Art. 188: los representantes de estamentos "durarán dos años en sus funciones,
y podrán ser reelegidos para la misma representación por una sola vez". Art. 189:
igual regla para Presidente y Vicepresidente, que "durarán dos años en sus
funciones". Años ejercidos al terminar el período que se quiere empezar, o `none`
si no se puede. -/
def aniosAlTerminarEnLaAsamblea (periodosPrevios : Nat) : Option Nat :=
  if periodosPrevios ≤ 1 then some ((periodosPrevios + 1) * 2) else none

example : aniosAlTerminarEnLaAsamblea 1 = some 4 ∧ aniosAlTerminarEnLaAsamblea 2 = none := by decide

/-- Art. 189: el Presidente es rector de una institución pública y el
Vicepresidente de una particular, "elegidos por más de la mitad de sus
miembros". -/
def puedeSerElectoEnLaAsamblea (paraPresidente esRector deInstitucionPublica : Bool)
    (votos miembros : Nat) : Bool :=
  esRector && (deInstitucionPublica == paraPresidente) &&
    Constitucion.mayoriaAbsoluta votos miembros

/-- Art. 190: la Asamblea se reúne "en forma extraordinaria, cuando lo convoque su
Presidente o lo decida más de la mitad de sus miembros". -/
def sesionExtraordinariaValida (convocaElPresidente : Bool) (miembrosQueLaDeciden miembros : Nat) :
    Bool :=
  convocaElPresidente || Constitucion.mayoriaAbsoluta miembrosQueLaDeciden miembros

/-- Art. 192: "El Directorio Ejecutivo estará integrado por once miembros": el
Presidente de la Asamblea, "seis por las universidades y escuelas politécnicas
públicas, dos por las universidades y escuelas politécnicas particulares" y dos
representantes de institutos y conservatorios. -/
structure Directorio where
  presidente : Nat := 1
  rectoresPublicas : Nat := 6
  rectoresParticulares : Nat := 2
  institutosYConservatorios : Nat := 2
  deriving DecidableEq, Repr

def Directorio.total (d : Directorio) : Nat :=
  d.presidente + d.rectoresPublicas + d.rectoresParticulares + d.institutosYConservatorios

/-- Las cuentas del artículo cuadran en once y las universidades públicas, con el
Presidente de la Asamblea, tienen siete votos: la mayoría absoluta. -/
theorem directorio_con_mayoria_publica :
    ({} : Directorio).total = 11 ∧
      Constitucion.mayoriaAbsoluta
        (({} : Directorio).presidente + ({} : Directorio).rectoresPublicas) 11 = true := by decide

end LeyesEcuador.EducacionSuperior
