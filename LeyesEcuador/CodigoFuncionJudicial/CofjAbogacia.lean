import LeyesEcuador.CodigoFuncionJudicial.CofjFacultades

/-!
# Abogacía (Código Orgánico de la Función Judicial, Arts. 324, 325, 326, 327, 328, 329, 330, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341 y 342)

Autor: Daniel Sánchez

Quién puede patrocinar una causa, qué le está prohibido, con qué se le sanciona y cómo se gana el título
con un año de asistencia gratuita.

Dos sentencias de 2026 cambiaron estos artículos. La 78-23-IN/26 dejó ejercer a los abogados declarados en
interdicción por insolvencia fortuita (Art. 329). La 78-22-IN/26 condicionó los Arts. 324 y 332: vale el
título extranjero inscrito como título de tercer nivel en Derecho, sin importar cómo se llame. La Ley
Antimafias cambió el Art. 329, numeral 2, el 11 de noviembre de 2026.
-/

namespace LeyesEcuador.CodigoFuncionJudicial

open CodigoTributario (Fecha)

/-! ## Arts. 324, 326 y 332: para patrocinar -/

/-- Título con el que alguien quiere patrocinar. -/
inductive TituloDeDerecho where
  | abogadoEcuatoriano
  /-- Título extranjero inscrito en el país como tercer nivel en Derecho, con cualquier nombre. -/
  | extranjeroInscrito
  | extranjeroSinInscribir
  | otroEcuatoriano
  deriving Repr, DecidableEq

/-- Art. 324, numeral 1: "Tener título de abogada o abogado otorgado por una facultad de jurisprudencia, derecho o ciencias jurídicas".
Art. 332: también quienes "hayan obtenido su título en el extranjero", con "el reconocimiento de su título, la homologación o
revalidación". Según la sentencia 78-22-IN/26, la denominación del título extranjero no importa. -/
def tituloSirve : TituloDeDerecho → Bool
  | .abogadoEcuatoriano | .extranjeroInscrito => true
  | _ => false

/-- Quien quiere patrocinar una causa. -/
structure Patrocinador where
  titulo : TituloDeDerecho
  enGoceDeDerechosDeParticipacion : Bool
  /-- Terminó el año de práctica preprofesional o está exonerado. -/
  practicaAcreditada : Bool
  inscritoEnElForo : Bool
  incompatiblePorSuCargo : Bool
  impedidoOSuspendido : Bool
  deriving Repr, DecidableEq

/-- Art. 324: además del título, "Hallarse en goce de los derechos de participación política", "Formar parte del Foro mediante su incorporación al
registro" y "No hallarse inmerso en las incompatibilidades para patrocinar". Art. 326: "En ningún caso se entregará este carné sin la
acreditación de haber concluido el año de práctica pre profesional". Art. 329: tampoco quien está impedido. -/
def puedePatrocinarCausa (p : Patrocinador) : Bool :=
  tituloSirve p.titulo && p.enGoceDeDerechosDeParticipacion && p.practicaAcreditada && p.inscritoEnElForo &&
    !p.incompatiblePorSuCargo && !p.impedidoOSuspendido

/-- El título solo no basta: falta el año de práctica y la inscripción. -/
theorem titulo_no_basta :
    puedePatrocinarCausa ⟨.abogadoEcuatoriano, true, false, false, false, false⟩ = false ∧
      puedePatrocinarCausa ⟨.extranjeroInscrito, true, true, true, false, false⟩ = true := by decide

/-- Proceso en que alguien quiere actuar. -/
inductive ClaseDeProceso where
  | ordinario
  | garantiasJurisdiccionales
  | justiciaDePaz
  deriving Repr, DecidableEq

/-- Art. 327: "En todo proceso judicial necesariamente intervendrá un abogado en patrocinio de las partes excepto en los procesos
constitucionales y en los que se sustancien ante las juezas y jueces de paz". Un escrito sin firma de abogado inscrito no se admite,
salvo en esos dos casos. -/
def escritoAdmisible (c : ClaseDeProceso) (firmadoPorAbogadoDelForo : Bool) : Bool :=
  c != .ordinario || firmadoPorAbogadoDelForo

/-- Una acción de protección se puede presentar sin abogado. -/
theorem garantias_sin_abogado : escritoAdmisible .garantiasJurisdiccionales false = true ∧
    escritoAdmisible .ordinario false = false := by decide

/-- Art. 330, numeral 7: el escrito lleva el nombre del abogado, "el número de su matrícula en el Foro, y su firma en los originales, sin cuyos requisitos no
se aceptará el escrito". -/
def escritoConDatosDelAbogado (nombreLegible matricula firma : Bool) : Bool := nombreLegible && matricula && firma

/-- Art. 333: para apelar, el abogado "no requiere poder especial para interponer medios impugnatorios, en representación de su cliente." A una audiencia u otro acto
puede ir "ofreciendo poder o ratificación debiendo legitimar su personería". Devuelve si el acto vale sin poder escrito. -/
def actuaSinPoder (interponeRecurso ofreceRatificacion legitimaDespues : Bool) : Bool :=
  interponeRecurso || (ofreceRatificacion && legitimaDespues)

/-- La apelación firmada solo por el abogado vale; asistir sin poder y no ratificar después, no. -/
example : actuaSinPoder true false false = true ∧ actuaSinPoder false true false = false := by decide

/-- Art. 325: las facultades de Derecho remiten la nómina de graduados "dentro de los ocho días de que lo hayan hecho." -/
def nominaDeGraduadosATiempo (grado remision : Nat) : Bool := COGEP.enPlazo 8 grado remision

/-! ## Arts. 328 y 329: incompatibles e impedidos -/

/-- Cargos que el Art. 328 trata. -/
inductive CargoDelAbogado where
  | altaAutoridad
  /-- Gerente de banco, cooperativa abierta, mutualista, casa de valores o fiduciaria. -/
  | gerenteFinanciero
  | asambleistaPrincipal
  | asambleistaSuplente
  | juezOServidorJudicial
  | alcaldeOPrefecto
  | concejalSuplente
  | miembroDeJuntaParroquial
  | policiaActivo
  | servidorPublico
  | ninguno
  deriving Repr, DecidableEq

/-- Art. 328: no patrocinan las altas autoridades; los gerentes financieros "cuando haya evidente conflicto de intereses"; los asambleístas
principales "y sus suplentes cuando actúen en reemplazo de los principales"; los jueces "y demás servidores judiciales"; "Las autoridades
de elección popular, salvo las y los concejales suplentes y las y los miembros de las juntas parroquiales"; y la policía "en servicio
activo." El servidor público no puede "patrocinar causas en las que intervengan instituciones del Estado, salvo cuando ejerzan su propia
defensa o representación judicial." Se deja aparte a quien litiga en razón de su cargo. -/
def incompatibleParaPatrocinar (c : CargoDelAbogado)
    (conflictoDeIntereses reemplazaAlPrincipal intervieneElEstado defensaPropia : Bool) : Bool :=
  match c with
  | .altaAutoridad | .asambleistaPrincipal | .juezOServidorJudicial | .alcaldeOPrefecto | .policiaActivo => true
  | .gerenteFinanciero => conflictoDeIntereses
  | .asambleistaSuplente => reemplazaAlPrincipal
  | .servidorPublico => intervieneElEstado && !defensaPropia
  | .concejalSuplente | .miembroDeJuntaParroquial | .ninguno => false

/-- Un servidor público puede litigar entre particulares, pero no contra el Estado ni por él. -/
example : incompatibleParaPatrocinar .servidorPublico false false false false = false ∧
    incompatibleParaPatrocinar .servidorPublico false false true false = true ∧
    incompatibleParaPatrocinar .servidorPublico false false true true = false := by decide

/-- Impedimentos del Art. 329. -/
inductive Impedimento where
  | suspendidoPorElConsejo
  | inhabilitadoPorSentencia
  | interdictoPorInsolvenciaFortuita
  | interdictoPorOtraCausa
  | condenadoAPrision
  deriving Repr, DecidableEq

/-- Art. 329: no ejercen los suspendidos por el Consejo "por el tiempo de la suspensión"; los "inhabilitados para ejercer la abogacía mediante
sentencia ejecutoriada, durante el periodo de inhabilitación dispuesto en ella"; "Los interdictos, excepto los profesionales del derecho
declarados en interdicción por insolvencia fortuita"; y los condenados a prisión "durante el tiempo de la condena." -/
def impideEjercer (i : Impedimento) (sigueVigente : Bool) : Bool :=
  match i with
  | .interdictoPorInsolvenciaFortuita => false
  | _ => sigueVigente

/-- Quebrar por mala suerte ya no impide ejercer. -/
theorem insolvencia_fortuita_no_impide (v : Bool) : impideEjercer .interdictoPorInsolvenciaFortuita v = false := rfl

/-- Art. 334: los abogados de un estudio colectivo se sustituyen entre sí si comunicaron su conformación al Consejo, y quienes "hayan
patrocinado indistintamente una causa, serán solidariamente responsables en caso de condena en costas procesales." Lo que se puede
cobrar a cada uno. -/
def costasExigiblesACadaAbogado (_abogadosDelEstudio costas : Nat) : Nat := costas

/-- La solidaridad no divide la cuenta entre los socios. -/
theorem estudio_solidario (n m c : Nat) : costasExigiblesACadaAbogado n c = costasExigiblesACadaAbogado m c := rfl

/-! ## Arts. 335 a 338: sanciones -/

/-- Art. 336: el Consejo impone "multas de hasta tres remuneraciones básicas unificadas." -/
def multaDelConsejoValida (rbu multa : Nat) : Bool := decide (multa ≤ 3 * rbu)

/-- Art. 336: "La mora por el lapso de tres meses del pago de las multas impuestas por las y los jueces o por el Consejo de la Judicatura,
ocasionará la suspensión en el Foro de Abogados, dicha suspensión subsistirá hasta que se haga efectivo el pago." -/
def suspendidoPorMora (vencimiento hoy : Fecha) (pago : Option Fecha) : Bool :=
  match pago with
  | some p => decide (hoy.clave < p.clave) && (CodigoTributario.sumarMeses vencimiento 3).noDespues hoy
  | none => (CodigoTributario.sumarMeses vencimiento 3).noDespues hoy

/-- La suspensión por mora empieza a los tres meses y dura hasta que se pague, sin máximo. -/
example : suspendidoPorMora ⟨2026, 1, 10⟩ ⟨2026, 4, 9⟩ none = false ∧
    suspendidoPorMora ⟨2026, 1, 10⟩ ⟨2026, 4, 10⟩ none = true ∧
    suspendidoPorMora ⟨2026, 1, 10⟩ ⟨2028, 1, 10⟩ none = true ∧
    suspendidoPorMora ⟨2026, 1, 10⟩ ⟨2026, 5, 10⟩ (some ⟨2026, 5, 1⟩) = false := by decide

/-- Lo que le puede pasar a un abogado que falta a una audiencia. -/
inductive SancionPorAusencia where
  /-- Art. 131, numeral 4: multa del juez, hasta dos salarios básicos. -/
  | multaDelJuez
  /-- Arts. 335, numeral 10, y 336: multa del Consejo, hasta tres. -/
  | multaDelConsejo
  /-- Art. 337, numeral 6: suspensión. -/
  | suspensionDeDosMeses
  deriving Repr, DecidableEq

/-- Tope de la multa, en salarios básicos. -/
def topeEnSalarios : SancionPorAusencia → Nat
  | .multaDelJuez => 2
  | .multaDelConsejo => 3
  | .suspensionDeDosMeses => 0

/-- Art. 335, numeral 10: se prohíbe "Ausentarse a cualquier audiencia o diligencia judicial, en la que su presencia sea necesaria para el
desarrollo del juicio, salvo por caso fortuito o fuerza mayor debidamente comprobado." Art. 337, numeral 6: por lo mismo, "La
suspensión durará dos meses." El Art. 131 agrega la multa del juez. La sentencia 10-09-IN/22 condicionó el Art. 336: el Consejo no puede
sancionar a quien el juez ya sancionó por el mismo hecho. Se extiende a la suspensión (I-2535). -/
def sancionQueCabe (yaSancionadoPorElMismoHecho casoFortuito : Bool) : List SancionPorAusencia :=
  if yaSancionadoPorElMismoHecho || casoFortuito then []
  else [.multaDelJuez, .multaDelConsejo, .suspensionDeDosMeses]

/-- Tres sanciones distintas para la misma ausencia; después de la primera ya no cabe ninguna otra. -/
theorem tres_sanciones_una_vez :
    (sancionQueCabe false false).length = 3 ∧ sancionQueCabe true false = [] := by decide

/-- En 2026, faltar puede costarle a un abogado hasta 964 dólares si lo sanciona el juez y hasta 1446 si lo hace el Consejo. -/
example : (Acuerdos.salarioBasico 2026).map (· * topeEnSalarios .multaDelJuez) = some (usd 964) ∧
    (Acuerdos.salarioBasico 2026).map (· * topeEnSalarios .multaDelConsejo) = some (usd 1446) := by decide

/-- Causas de suspensión del Art. 337. -/
inductive CausaDeSuspensionProfesional where
  | condenaPorDelito (mesesDePena : Nat)
  | noRendirCuentas
  | fondosDelCliente
  | prestarseATerceros
  | injuriaReiterada
  | ausenciaAAudiencia
  deriving Repr, DecidableEq

/-- Duración en meses que se puede imponer. Art. 338: "no podrá ser inferior a un mes ni mayor a seis meses, atendiendo a la gravedad de la
falta." Art. 337: por delito, "mientras dure el tiempo de la pena"; por no comparecer, dos meses exactos. La regla especial del Art. 337
prevalece sobre el tope del Art. 338 (I-2536). -/
def suspensionProfesionalValida (c : CausaDeSuspensionProfesional) (meses : Nat) : Bool :=
  match c with
  | .condenaPorDelito pena => decide (meses = pena)
  | .ausenciaAAudiencia => decide (meses = 2)
  | _ => decide (1 ≤ meses ∧ meses ≤ 6)

/-- Quedarse con el dinero de un cliente suspende como mucho seis meses, si no hay condena penal. -/
theorem fondos_del_cliente_seis_meses (m : Nat) (h : suspensionProfesionalValida .fondosDelCliente m = true) :
    m ≤ 6 := by
  simp only [suspensionProfesionalValida, decide_eq_true_eq] at h
  exact h.2

/-- Art. 338: la suspensión se resuelve "por mayoría absoluta de votos presentes", con derecho a la defensa, y "cabe deducir recurso ante el
Pleno del Consejo de la Judicatura." -/
def suspensionAprobada (aFavor presentes : Nat) (garantizoLaDefensa : Bool) : Bool :=
  garantizoLaDefensa && Constitucion.mayoriaAbsoluta aFavor presentes

example : suspensionAprobada 2 3 true = true ∧ suspensionAprobada 1 2 true = false := by decide

/-! ## Arts. 339 a 342: el año de práctica -/

/-- Cómo cumplió su práctica quien egresó. -/
structure Egresado where
  /-- Completó el año lectivo de asistencia legal gratuita. -/
  completoElAnioLectivo : Bool
  evaluacionSatisfactoria : Bool
  /-- Años en un consultorio jurídico gratuito universitario. -/
  aniosEnConsultorio : Nat
  /-- Años de pasantía en una unidad judicial. -/
  aniosDePasantiaJudicial : Nat
  deriving Repr, DecidableEq

/-- Art. 342: se exonera quien prestó servicios "durante por lo menos dos años en un consultorio jurídico gratuito de una universidad, o haber
realizado pasantía por igual tiempo en una unidad judicial." No se suman los dos (I-2537). -/
def exonerado (e : Egresado) : Bool := decide (2 ≤ e.aniosEnConsultorio ∨ 2 ≤ e.aniosDePasantiaJudicial)

/-- Art. 339: "Los y las egresados de las carreras de derecho o ciencias jurídicas deberán realizar en forma obligatoria un año lectivo de
asistencia legal gratuita", que "será requisito para obtener el título profesional". Art. 341: hace falta además
que lo certifiquen: "De registrarse una evaluación satisfactoria, el Consejo de la Judicatura expedirá el Certificado de Aptitud
Profesional". -/
def puedeObtenerElTitulo (e : Egresado) : Bool :=
  exonerado e || (e.completoElAnioLectivo && e.evaluacionSatisfactoria)

/-- Completar el año con mala evaluación no alcanza, y un año en cada lugar tampoco. -/
theorem practica_a_medias :
    puedeObtenerElTitulo ⟨true, false, 0, 0⟩ = false ∧ puedeObtenerElTitulo ⟨false, false, 1, 1⟩ = false ∧
      puedeObtenerElTitulo ⟨false, false, 2, 0⟩ = true := by decide

/-- Art. 340: no hay relación laboral, pero sí "derecho a percibir una compensación económica". La sanción máxima es "la suspensión por un año del
servicio que están brindando", y "En caso de reincidencia la suspensión será de dos años." -/
def suspensionMaximaDelPracticante (reincide : Bool) : Nat := if reincide then 2 else 1

end LeyesEcuador.CodigoFuncionJudicial
