import LeyesEcuador.Constitucion.DerechosPoliticos
import LeyesEcuador.Constitucion.FuncionEjecutiva
import LeyesEcuador.Constitucion.Participacion

/-!
# Elecciones, partidos y revocatoria del mandato (Constitución, Arts. 105, 106, 107, 109, 110, 112, 113, 114, 117, 143, 218, 220, 222, 223 y 224)

Autor: Daniel Sánchez

Cuándo hay segunda vuelta presidencial, cuántas veces se puede reelegir una
autoridad, cuándo y con cuántos votos se revoca un mandato, y cómo se renuevan
el Consejo Nacional Electoral y el Tribunal Contencioso Electoral.
-/

namespace LeyesEcuador.Constitucion

/-! ## Art. 143: primera y segunda vuelta -/

/-- Lo que el Art. 143 necesita saber de la primera vuelta: los votos del
binomio más votado, los del segundo y el total de votos válidos. -/
structure PrimeraVuelta where
  primero : Nat
  segundo : Nat
  validos : Nat
  deriving Repr

/-- Art. 143: "La Presidenta o Presidente y la Vicepresidenta o Vicepresidente
serán elegidos por mayoría absoluta de votos válidos emitidos." -/
def ganaPorMayoria (v : PrimeraVuelta) : Bool := mayoriaAbsoluta v.primero v.validos

/-- Art. 143:

> No será necesaria la segunda votación si el binomio que consiguió el primer
> lugar obtiene al menos el cuarenta por ciento de los votos válidos y una
> diferencia mayor de diez puntos porcentuales sobre la votación lograda por
> el binomio ubicado en el segundo lugar.

Los puntos porcentuales se cuentan sobre los votos válidos. La diferencia
tiene que ser mayor que diez puntos: diez exactos no alcanzan. -/
def ganaConCuarenta (v : PrimeraVuelta) : Bool :=
  alMenos 40 100 v.primero v.validos && v.validos * 10 < (v.primero - v.segundo) * 100

/-- No hay segunda vuelta si el primero gana por cualquiera de las dos vías. -/
def sinSegundaVuelta (v : PrimeraVuelta) : Bool := ganaPorMayoria v || ganaConCuarenta v

/-- Con 40 % y 10 puntos exactos de ventaja hay segunda vuelta; con un voto
más, no. -/
example : sinSegundaVuelta ⟨400, 300, 1000⟩ = false := by decide
example : sinSegundaVuelta ⟨401, 300, 1000⟩ = true := by decide
/-- La mayoría absoluta basta sin importar la ventaja. -/
example : sinSegundaVuelta ⟨501, 499, 1000⟩ = true := by decide

/-- Quien gana sin segunda vuelta tiene más votos que el segundo. Los votos
de los dos no pueden sumar más que los válidos. -/
theorem sin_segunda_vuelta_gana_el_primero (v : PrimeraVuelta)
    (h : v.primero + v.segundo ≤ v.validos) (hs : sinSegundaVuelta v = true) :
    v.segundo < v.primero := by
  simp [sinSegundaVuelta, ganaPorMayoria, ganaConCuarenta, mayoriaAbsoluta, alMenos] at hs
  omega

/-- Con menos del 40 % de los votos válidos siempre hay segunda vuelta. -/
theorem menos_de_cuarenta_hay_segunda (v : PrimeraVuelta)
    (h : v.primero * 100 < v.validos * 40) : sinSegundaVuelta v = false := by
  simp [sinSegundaVuelta, ganaPorMayoria, ganaConCuarenta, mayoriaAbsoluta, alMenos]
  omega

/-! ## Art. 114: reelección -/

/-- Art. 114: "Las autoridades de elección popular podrán reelegirse por una
sola vez, consecutiva o no, para el mismo cargo." `veces` cuenta los períodos
regulares para los que la persona fue elegida en ese cargo (I-06 e I-267). -/
def puedeReelegirseArt114 (veces : Nat) : Bool := veces ≤ 1

/-- El límite del Art. 144 para la Presidencia es el mismo del Art. 114. -/
theorem art144_es_art114 (c : Candidatura) :
    puedeReelegirse c = puedeReelegirseArt114 c.vecesElecto := rfl

/-! ## Arts. 105 y 106: revocatoria del mandato -/

/-- Art. 105: la solicitud "podrá presentarse una vez cumplido el primero y
antes del último año del periodo para el que fue electa la autoridad
cuestionada". `anio` es el año del período en curso, contado desde 1. -/
def revocatoriaEnPlazo (anio periodo : Nat) : Bool := 2 ≤ anio && anio < periodo

/-- En un período de cuatro años, solo en el segundo y el tercero. -/
theorem revocatoria_segundo_o_tercero (anio : Nat) :
    revocatoriaEnPlazo anio 4 = true ↔ anio = 2 ∨ anio = 3 := by
  simp [revocatoriaEnPlazo]
  omega

/-- Art. 105: "un número no inferior al diez por ciento de personas inscritas
en el registro electoral correspondiente" y, para la Presidencia, "un número
no inferior al quince por ciento de inscritos en el registro electoral". En
centésimas de punto, como en `respaldoMinimo`. -/
def respaldoRevocatoria (esPresidente : Bool) : Nat := if esPresidente then 1500 else 1000

/-- Revocar el mandato del Presidente pide más firmas que convocar una
asamblea constituyente (Art. 444: 12 %). -/
theorem revocar_presidente_pide_mas_que_constituyente :
    respaldoMinimo .asambleaConstituyente < respaldoRevocatoria true := by decide

/-- Art. 105: "Durante el periodo de gestión de una autoridad podrá realizarse
sólo un proceso de revocatoria del mandato." -/
def puedeSolicitarRevocatoria (esPresidente : Bool) (anio periodo firmas registro : Nat)
    (yaHubo : Bool) : Bool :=
  revocatoriaEnPlazo anio periodo && !yaHubo
    && registro * respaldoRevocatoria esPresidente ≤ firmas * 10000

/-- Lo que el Art. 106 necesita saber de la votación. Los sufragantes son
todas las personas que votaron, incluidos los votos nulos y blancos (I-18). -/
structure Escrutinio where
  si : Nat
  validos : Nat
  sufragantes : Nat
  deriving Repr

/-- Art. 106:

> Para la aprobación de un asunto propuesto a referéndum, consulta popular o
> revocatoria del mandato, se requerirá la mayoría absoluta de los votos
> válidos, salvo la revocatoria de la Presidenta o Presidente de la República
> en cuyo caso se requerirá la mayoría absoluta de los sufragantes. -/
def apruebaRevocatoria (esPresidente : Bool) (e : Escrutinio) : Bool :=
  if esPresidente then mayoriaAbsoluta e.si e.sufragantes else mayoriaAbsoluta e.si e.validos

/-- Para las demás autoridades la regla es la misma que la del referéndum de
los Arts. 442 y 444: "mayoría absoluta" y "la mitad más uno" se leen igual
(I-17). -/
theorem revocatoria_como_referendum (e : Escrutinio) :
    apruebaRevocatoria false e = apruebaReferendum e.si e.validos := rfl

/-- Lo que alcanza para revocar al Presidente alcanza para revocar a cualquier
otra autoridad, porque nunca hay más votos válidos que sufragantes. -/
theorem revocar_presidente_mas_dificil (e : Escrutinio) (h : e.validos ≤ e.sufragantes)
    (hp : apruebaRevocatoria true e = true) : apruebaRevocatoria false e = true := by
  simp [apruebaRevocatoria, mayoriaAbsoluta] at *
  omega

/-- Con muchos votos nulos y blancos la diferencia importa: 510 votos por el
sí de 1000 válidos revocan a un alcalde, pero no al Presidente si votaron
1100 personas. -/
example : apruebaRevocatoria false ⟨510, 1000, 1100⟩ = true := by decide
example : apruebaRevocatoria true ⟨510, 1000, 1100⟩ = false := by decide

/-- Art. 106: el Consejo Nacional Electoral "convocará en el plazo de quince
días a referéndum, consulta popular o revocatoria del mandato, que deberá
efectuarse en los siguientes sesenta días". -/
def diasParaConvocar : Nat := 15

def diasParaVotar : Nat := 60

/-- Desde que se acepta la solicitud, la votación ocurre a más tardar en 75
días. -/
theorem votacion_en_75_dias : diasParaConvocar + diasParaVotar = 75 := rfl

/-! ## Arts. 218, 220, 222 y 224: Consejo Nacional Electoral y Tribunal Contencioso Electoral -/

/-- Art. 218: el Consejo Nacional Electoral se integra "por cinco consejeras o
consejeros principales, que ejercerán sus funciones por seis años". -/
def consejerosCNE : Nat := 5

def aniosCNE : Nat := 6

/-- Art. 218: el Consejo "se renovará parcialmente cada tres años, dos miembros
en la primera ocasión, tres en la segunda, y así sucesivamente". -/
def aniosRenovacionCNE : Nat := 3

def renovadosEn (k : Nat) : Nat := if k % 2 = 1 then 2 else 3

/-- Dos renovaciones, seis años, renuevan una vez a todos los consejeros. -/
theorem periodo_completo_renueva_todos :
    renovadosEn 1 + renovadosEn 2 = consejerosCNE := by decide

theorem seis_anios_dos_renovaciones : aniosCNE = 2 * aniosRenovacionCNE := rfl

/-- Art. 218: la presidencia del Consejo "ejercerán sus cargos por tres años". -/
def aniosPresidenciaCNE : Nat := 3

theorem presidencia_dos_veces_en_periodo : aniosCNE = 2 * aniosPresidenciaCNE := rfl

/-- Art. 218: "Para ser miembro del Consejo Nacional Electoral se requerirá tener
ciudadanía ecuatoriana y estar en goce de los derechos políticos." -/
def puedeSerConsejeroCNE (ecuatoriano derechosPoliticos : Bool) : Bool :=
  ecuatoriano && derechosPoliticos

/-- Art. 220: el Tribunal tiene "cinco miembros principales, que ejercerán sus
funciones por seis años", renovados como en el Art. 218. -/
def miembrosTCE : Nat := 5

theorem tce_seis_anios : miembrosTCE = consejerosCNE ∧ aniosCNE = 6 := ⟨rfl, rfl⟩

/-- Art. 220: para ser miembro del Tribunal se requiere "tener la ciudadanía
ecuatoriana, estar en goce de los derechos políticos, tener título de tercer
nivel en Derecho legalmente reconocido en el país y haber ejercido con probidad
notoria la profesión de abogada o abogado, la judicatura o la docencia
universitaria en ciencias jurídicas por un lapso mínimo de diez años". -/
structure CandidatoTCE where
  ecuatoriano : Bool
  derechosPoliticos : Bool
  tituloTercerNivelDerecho : Bool
  probidadNotoria : Bool
  aniosEjercicio : Nat
  deriving Repr

def puedeSerMiembroTCE (c : CandidatoTCE) : Bool :=
  c.ecuatoriano && c.derechosPoliticos && c.tituloTercerNivelDerecho
    && c.probidadNotoria && 10 ≤ c.aniosEjercicio

/-- Quien puede integrar el Tribunal cumple también lo que pide el Art. 218 para
el Consejo. -/
theorem tce_cumple_requisitos_cne (c : CandidatoTCE) (h : puedeSerMiembroTCE c = true) :
    puedeSerConsejeroCNE c.ecuatoriano c.derechosPoliticos = true := by
  simp only [puedeSerMiembroTCE, puedeSerConsejeroCNE, Bool.and_eq_true,
    decide_eq_true_eq] at h ⊢
  exact ⟨h.1.1.1.1, h.1.1.1.2⟩

/-- Quién designa a los consejeros y magistrados electorales, y a sus reemplazos. -/
inductive Designante where
  /-- El Consejo de Participación Ciudadana y Control Social. -/
  | consejoParticipacion
  /-- La Función Legislativa. -/
  | funcionLegislativa
  deriving Repr, DecidableEq

/-- Art. 224: los miembros "serán designados por el Consejo de Participación
Ciudadana y Control Social, previa selección mediante concurso público de
oposición y méritos". Art. 222: "La Función Legislativa no podrá designar a los
reemplazos de las personas destituidas." Por eso solo el Consejo designa (I-27). -/
def puedeDesignarElectorales : Designante → Bool
  | .consejoParticipacion => true
  | .funcionLegislativa => false

/-- Solo el Consejo de Participación designa a los miembros electorales. -/
theorem solo_consejo_designa (d : Designante) (h : puedeDesignarElectorales d = true) :
    d = .consejoParticipacion := by
  cases d <;> simp_all [puedeDesignarElectorales]

example : renovadosEn 3 = 2 := by decide
example : renovadosEn 4 = 3 := by decide
/-! ## Arts. 109, 110, 112, 113 y 117: partidos, candidaturas e inhabilidades -/

/-- Art. 109: el registro de afiliados "no podrá ser menor al uno punto cinco por
ciento del registro electoral utilizado en el último proceso electoral". Es 3/200. -/
def registroAfiliadosPartido (afiliados registroElectoral : Nat) : Bool :=
  alMenos 3 200 afiliados registroElectoral

/-- Art. 109: "Los partidos deberán contar con una organización nacional, que
comprenderá al menos al cincuenta por ciento de las provincias del país, dos de las
cuales deberán corresponder a las tres de mayor población". -/
def organizacionNacional (provinciasConOrganizacion provincias : Nat)
    (dosDeLasTresMayores : Bool) : Bool :=
  alMenos 1 2 provinciasConOrganizacion provincias && dosDeLasTresMayores

/-- Con menos de la mitad de las provincias no hay organización nacional. -/
theorem sin_mitad_de_provincias (p t : Nat) (c : Bool) (h : p * 2 < t) :
    organizacionNacional p t c = false := by
  have h1 : alMenos 1 2 p t = false := by
    unfold alMenos
    rw [decide_eq_false_iff_not]
    omega
  simp [organizacionNacional, h1]

example : registroAfiliadosPartido 14 1000 = false := by decide
example : registroAfiliadosPartido 15 1000 = true := by decide

/-- Art. 110: el movimiento que "en dos elecciones pluripersonales sucesivas obtenga
al menos el cinco por ciento de votos válidos a nivel nacional" tiene los derechos
de un partido. `eleccionesSucesivas` cuenta esas elecciones. -/
def adquiereDerechosDePartido (eleccionesSucesivas : Nat) : Bool := 2 ≤ eleccionesSucesivas

example : adquiereDerechosDePartido 1 = false := by decide
example : adquiereDerechosDePartido 2 = true := by decide

/-- Art. 112: "Los movimientos políticos requerirán el respaldo de personas inscritas
en el registro electoral de la correspondiente jurisdicción en un número no inferior
al uno punto cinco por ciento". Es 3/200. -/
def firmasMovimiento (respaldos registroJurisdiccion : Nat) : Bool :=
  alMenos 3 200 respaldos registroJurisdiccion

/-- Art. 112: "Los partidos y movimientos políticos o sus alianzas no podrán postular
candidatas o candidatos a las elecciones al Consejo de Participación Ciudadana y
Control Social". -/
def puedePostularAlCPCCS (esPartidoMovimientoOAlianza : Bool) : Bool := !esPartidoMovimientoOAlianza

theorem ningun_partido_postula_al_cpccs : puedePostularAlCPCCS true = false := rfl

/-- Lo que el Art. 113 necesita saber de quien quiere ser candidato. -/
structure CandidatoPopular where
  /-- Contrato del tipo que indica el Art. 113, numeral 1: obra pública, prestación de servicio público
  o explotación de recursos naturales. -/
  contratoConEstado : Bool
  condenaGrave : Bool
  deudaAlimentos : Bool
  magistradoEnFuncion : Bool
  servicioExteriorFuera : Bool
  candidaturaDelExterior : Bool
  libreNombramientoOPeriodoFijo : Bool
  renunciaSeisMesesAntes : Bool
  renunciaAntesDeInscribir : Bool
  gobiernoDeFacto : Bool
  militarOPolicialActivo : Bool
  deriving Repr

/-- Art. 113: no pueden ser candidatos quienes, entre otros, "tengan contrato con
el Estado", tengan "sentencia condenatoria ejecutoriada por delitos sancionados con
reclusión, o por cohecho, enriquecimiento ilícito o peculado", "adeuden pensiones
alimenticias", "hayan ejercido autoridad ejecutiva en gobiernos de facto" o sean
"miembros de las Fuerzas Armadas y de la Policía Nacional en servicio activo". Los
magistrados y los del servicio exterior se excluyen salvo renuncia seis meses antes
de la elección; los de libre nombramiento, salvo renuncia antes de la inscripción. -/
def inhabilitado (c : CandidatoPopular) : Bool :=
  c.contratoConEstado || c.condenaGrave || c.deudaAlimentos
    || (c.magistradoEnFuncion && !c.renunciaSeisMesesAntes)
    || (c.servicioExteriorFuera && c.candidaturaDelExterior && !c.renunciaSeisMesesAntes)
    || (c.libreNombramientoOPeriodoFijo && !c.renunciaAntesDeInscribir)
    || c.gobiernoDeFacto || c.militarOPolicialActivo

def puedeSerCandidato (c : CandidatoPopular) : Bool := !inhabilitado c

def candidatoLimpio : CandidatoPopular :=
  ⟨false, false, false, false, false, false, false, false, false, false, false⟩

def magistradoEnFuncion : CandidatoPopular := { candidatoLimpio with magistradoEnFuncion := true }

def magistradoRenunciado : CandidatoPopular :=
  { candidatoLimpio with magistradoEnFuncion := true, renunciaSeisMesesAntes := true }

/-- Un magistrado que renunció seis meses antes de la elección sí puede ser candidato. -/
example : puedeSerCandidato magistradoRenunciado = true := by decide

example : puedeSerCandidato magistradoEnFuncion = false := by decide

/-- Art. 117: "Se prohíbe realizar reformas legales en materia electoral durante el
año anterior a la celebración de elecciones." Un año son 365 días (I-02).

La función cubre solo el inciso primero. El segundo prevé un caso aparte: si una declaratoria de
inconstitucionalidad afecta el proceso, "el Consejo Nacional Electoral propondrá a la Función
Legislativa un proyecto de ley para que ésta lo considere en un plazo no mayor de treinta días".
Ese proyecto no está en el modelo. -/
def reformaElectoralPermitida (diasHastaLaEleccion : Nat) : Bool := 365 < diasHastaLaEleccion

theorem un_anio_antes_no_se_reforma : reformaElectoralPermitida 365 = false := by decide

example : reformaElectoralPermitida 366 = true := by decide

/-! ## Art. 107: quién paga los procesos electorales -/

/-- Quién convoca un proceso electoral. -/
inductive ConvocanteElectoral where
  | gobiernoAutonomo
  | presidenciaDeLaRepublica
  | ciudadania
  deriving Repr, DecidableEq

/-- Presupuesto al que se imputan los gastos. -/
inductive PresupuestoElectoral where
  | nivelDeGobierno
  | presupuestoGeneralDelEstado
  deriving Repr, DecidableEq

/-- Art. 107: "Los gastos que demande la realización de los procesos electorales que se
convoquen por disposición de los gobiernos autónomos descentralizados se imputarán al
presupuesto del correspondiente nivel de gobierno; los que se convoquen por disposición de la
Presidenta o Presidente de la República o por solicitud de la ciudadanía se imputarán al
Presupuesto General del Estado." -/
def presupuestoDe : ConvocanteElectoral → PresupuestoElectoral
  | .gobiernoAutonomo => .nivelDeGobierno
  | _ => .presupuestoGeneralDelEstado

/-- Una consulta pedida por la ciudadanía no pesa sobre el presupuesto de un gobierno
autónomo. -/
theorem solicitud_ciudadana_al_general : presupuestoDe .ciudadania = .presupuestoGeneralDelEstado := rfl

example : presupuestoDe .gobiernoAutonomo = .nivelDeGobierno := by decide

/-! ## Art. 221: fallos del Tribunal Contencioso Electoral -/

/-- Art. 221: "Sus fallos y resoluciones constituirán jurisprudencia electoral, y serán de última
instancia e inmediato cumplimiento". -/
def puedeRecurrirFallo (esFalloDelTribunal existeInstanciaSuperior : Bool) : Bool :=
  !esFalloDelTribunal && existeInstanciaSuperior

theorem fallo_del_tribunal_no_se_recurre (existeInstanciaSuperior : Bool) :
    puedeRecurrirFallo true existeInstanciaSuperior = false := rfl

/-! ## Art. 219: funciones del Consejo Nacional Electoral -/

/-- Art. 219, numerales 2, 3, 8 y 10: el CNE "Designar los integrantes de los organismos electorales
desconcentrados", "controlar la propaganda y el gasto electoral", "mantener el registro permanente de las
organizaciones políticas" y "controlar el financiamiento estatal de las campañas electorales". -/
inductive FuncionCNE where
  | designarDesconcentrados
  | controlarGastoElectoral
  | registroOrganizaciones
  | financiamientoEstatal
  deriving Repr, DecidableEq

def esFuncionDelCNE : FuncionCNE → Bool := fun _ => true

theorem todas_son_del_cne (f : FuncionCNE) : esFuncionDelCNE f = true := rfl

example : esFuncionDelCNE .registroOrganizaciones = true := by decide

example : puedeSerMiembroTCE ⟨true, true, true, true, 9⟩ = false := by decide
example : puedeSerMiembroTCE ⟨true, true, true, true, 10⟩ = true := by decide

/-! ## Arts. 108 y 115: organizaciones políticas y campaña -/

/-- Cómo una organización política escoge a sus directivas y candidaturas. -/
inductive MetodoDeSeleccion where
  | eleccionInterna
  | primarias
  | designacionDeLaDirectiva
  deriving Repr, DecidableEq

/-- Art. 108: las organizaciones políticas "Seleccionarán a sus directivas y candidaturas
mediante procesos electorales internos o elecciones primarias." -/
def seleccionValida : MetodoDeSeleccion → Bool
  | .designacionDeLaDirectiva => false
  | _ => true

theorem designacion_a_dedo_invalida : seleccionValida .designacionDeLaDirectiva = false := rfl

/-- Art. 108: las organizaciones garantizarán la "conformación paritaria entre mujeres y hombres
en sus directivas". Se cuenta como paritaria una directiva donde la diferencia entre mujeres y
hombres es a lo sumo uno (I-56), la misma que produce la alternancia del Art. 65. -/
def directivaParitaria (d : List Sexo) : Bool :=
  mujeres d ≤ hombres d + 1 && hombres d ≤ mujeres d + 1

/-- Una directiva elegida en lista alternada es paritaria. -/
theorem alternada_es_paritaria (d : List Sexo) (h : alternadaYSecuencial d = true) :
    directivaParitaria d = true := by
  have := alternancia_da_paridad d h
  simp [directivaParitaria, this.1, this.2]

/-- Art. 115: "Los sujetos políticos no podrán contratar publicidad en los medios de
comunicación y vallas publicitarias." -/
def puedeContratarPublicidad (sujetoPolitico : Bool) : Bool := !sujetoPolitico

theorem candidatura_no_contrata_publicidad : puedeContratarPublicidad true = false := rfl

/-- Art. 115: "Se prohíbe el uso de los recursos y la infraestructura estatales, así como la
publicidad gubernamental, en todos los niveles de gobierno, para la campaña electoral." -/
def usoEstatalEnCampaniaPermitido : Bool := false

/-- Art. 115: el Estado garantiza "de forma equitativa e igualitaria la promoción electoral". El
reparto de espacios entre candidaturas es igualitario si todas reciben lo mismo. -/
def promocionIgualitaria : List Nat → Bool
  | [] => true
  | e :: r => r.all (· == e)

example : promocionIgualitaria [30, 30, 30] = true := by decide
example : promocionIgualitaria [30, 30, 29] = false := by decide

/-! ## Art. 223: publicidad de los organismos electorales -/

/-- Lo que hace un organismo electoral. -/
inductive ActuacionElectoral where
  | acto
  | sesion
  deriving Repr, DecidableEq

/-- Art. 223: "Los actos y las sesiones de los organismos electorales serán públicos." -/
def actuacionElectoralPublica (_a : ActuacionElectoral) (_excepcionEnLaLey : Bool) : Bool := true

/-- A diferencia de los juicios (Art. 168, numeral 5), que la ley puede exceptuar, el Art. 223 no
prevé excepciones. -/
theorem publicidad_electoral_sin_excepcion (a : ActuacionElectoral) (e : Bool) :
    actuacionElectoralPublica a e = true := rfl

end LeyesEcuador.Constitucion
