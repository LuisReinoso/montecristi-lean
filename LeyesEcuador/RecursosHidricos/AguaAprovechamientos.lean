import LeyesEcuador.RecursosHidricos.AguaPrelacion

/-!
# Obras, vertidos y aprovechamientos especiales (Ley Orgánica de Recursos Hídricos, Arts. 11 a 13, 31, 37, 38, 80, 81, 105, 107 a 110, 112 a 117, 119 y 121)

Autor: Daniel Sánchez

Reglas propias de cada aprovechamiento: trasvases, aguas residuales, vertidos, agua envasada, industria,
acuicultura, manglares, minería, hidrocarburos, turismo, aguas termales y aguas subterráneas.

Fuente: Ley Orgánica de Recursos Hídricos, Usos y Aprovechamiento del Agua, R.O.-2S. 305,
6-VIII-2014, copia de Ediciones Legales (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.RecursosHidricos

open Constitucion (UsoDelAgua prevaleceSobre)

/-! ## Arts. 11 a 13: infraestructura y fuentes -/

/-- Art. 11: "En caso de estado de excepción o declaratoria de emergencia, en el cual el Estado requiera
del agua para garantizar su provisión, a la población afectada", puede administrar, mantener y usar toda
infraestructura "con independencia de su titularidad". Por eso la titularidad no es un dato. -/
def estadoPuedeUsarLaObra (excepcionOEmergencia requiereElAguaParaLaPoblacion : Bool) : Bool :=
  excepcionOEmergencia && requiereElAguaParaLaPoblacion

/-- Art. 12: "En caso de no existir usuarios conocidos de una fuente, su protección y conservación la
asumirá la Autoridad Única del Agua en coordinación con los Gobiernos Autónomos Descentralizados",
"siempre que sea fuera de un área natural protegida". -/
def laAutoridadAsumeLaFuente (hayUsuariosConocidos enAreaNaturalProtegida : Bool) : Bool :=
  !hayUsuariosConocidos && !enAreaNaturalProtegida

/-- Art. 13: "Cualquier aprovechamiento que se pretenda desarrollar a una distancia del cauce, que se
definirá reglamentariamente, deberá ser objeto de autorización por la Autoridad Única del Agua". La
franja la fija el Reglamento. -/
def dentroDeLaZonaDeProteccion (distancia franja : Nat) : Bool := decide (distancia ≤ franja)

/-! ## Art. 31: trasvases -/

/-- Proyecto de trasvase entre cuencas. -/
structure Trasvase where
  enLaPlanificacionHidrica : Bool
  afectaConsumoHumano : Bool
  afectaRiego : Bool
  justificaciones : Bool
  licenciaAmbiental : Bool
  deriving DecidableEq, Repr

/-- Art. 31: puede construirse "siempre que esté considerado en la planificación hídrica y no atente al
abastecimiento de agua para consumo humano y riego". La Autoridad "exigirá las justificaciones técnicas,
económicas y ambientales del proyecto" y el licenciamiento ambiental. -/
def trasvaseAutorizable (t : Trasvase) : Bool :=
  t.enLaPlanificacionHidrica && !t.afectaConsumoHumano && !t.afectaRiego && t.justificaciones &&
    t.licenciaAmbiental

/-- El Art. 31 protege los dos primeros destinos de la prelación. Un trasvase que quita agua al riego no
se autoriza, aunque sirva para consumo humano en la otra cuenca. -/
theorem trasvase_no_quita_agua_al_riego (t : Trasvase) (h : t.afectaRiego = true) :
    trasvaseAutorizable t = false := by simp [trasvaseAutorizable, h]

/-! ## Arts. 38, 80 y 81: aguas residuales y vertidos -/

/-- Art. 38: no se autoriza el uso de aguas residuales "en los casos que obstruyan, limiten o afecten la
ejecución de proyectos de saneamiento público o cuando incumplan con los parámetros en la normativa para
cada uso". -/
def residualesAutorizables (afectaSaneamientoPublico cumpleParametros : Bool) : Bool :=
  !afectaSaneamientoPublico && cumpleParametros

/-- Qué se descarga. -/
inductive Descarga where
  | aguaResidual (conTratamiento : Bool)
  | lixiviado (puedeContaminar : Bool)
  deriving DecidableEq, Repr

/-- Art. 80: "Queda prohibido el vertido directo o indirecto de aguas o productos residuales, aguas
servidas, sin tratamiento y lixiviados susceptibles de contaminar las aguas del dominio hídrico
público". Para las aguas residuales basta que no tengan tratamiento (I-2916). -/
def vertidoProhibido : Descarga → Bool
  | .aguaResidual conTratamiento => !conTratamiento
  | .lixiviado puedeContaminar => puedeContaminar

/-- Art. 81: "La autorización para realizar descargas estará incluida en los permisos ambientales que se
emitan para el efecto". El permiso no vuelve lícito un vertido que el Art. 80 prohíbe. -/
def descargaLicita (d : Descarga) (permisoAmbiental : Bool) : Bool :=
  !vertidoProhibido d && permisoAmbiental

/-- Un permiso no autoriza a verter aguas servidas sin tratar. -/
theorem el_permiso_no_autoriza_sin_tratamiento (permiso : Bool) :
    descargaLicita (.aguaResidual false) permiso = false := by cases permiso <;> rfl

/-! ## Art. 105: agua envasada -/

/-- De dónde sale el agua que se envasa. -/
inductive OrigenDelAgua where
  | fuenteNatural
  | sistemaPublicoOComunitario
  deriving DecidableEq, Repr

/-- Autorizaciones que tiene el envasador. -/
structure PermisosDeEnvasado where
  autoridadDelAgua : Bool
  autoridadSanitaria : Bool
  municipio : Bool
  /-- El agua pasó por tratamiento, purificación o enriquecimiento según las normas técnicas. -/
  procesoGarantizado : Bool
  deriving DecidableEq, Repr

/-- Art. 105: "Se prohíbe el envasamiento de todo tipo de agua proveniente de sistemas de abastecimiento
públicos o comunitarios. Por excepción, sólo podrá realizarse, previo autorización de la Autoridad Única
del Agua, de la Autoridad Sanitaria Nacional correspondiente y del Gobierno Autónomo Descentralizado
Municipal, siempre que se garantice que se ha sometido al proceso de tratamiento". Para el agua captada
de la fuente, la autorización de la Autoridad del Agua es "requisito obligatorio para realizar las
actividades de envasamiento, producción y comercialización del producto". -/
def puedeEnvasar (o : OrigenDelAgua) (p : PermisosDeEnvasado) : Bool :=
  match o with
  | .fuenteNatural => p.autoridadDelAgua
  | .sistemaPublicoOComunitario =>
    p.autoridadDelAgua && p.autoridadSanitaria && p.municipio && p.procesoGarantizado

/-- Envasar agua de la red pide todo lo que pide envasar agua de una fuente, y más. -/
theorem envasar_de_la_red_es_mas_estricto (p : PermisosDeEnvasado)
    (h : puedeEnvasar .sistemaPublicoOComunitario p = true) : puedeEnvasar .fuenteNatural p = true := by
  simp only [puedeEnvasar, Bool.and_eq_true] at *
  exact h.1.1.1

/-- Arts. 105 y 116: para agua envasada y termal, las solicitudes de "las entidades comunitarias o de la
economía popular y solidaria, titulares de derechos colectivos" "en sus territorios o tierras
comunitarias, tendrán derecho preferente en el otorgamiento de nuevas autorizaciones". -/
def tieneDerechoPreferente (comunitariaOPopular titularDeDerechosColectivos enSuTerritorio nueva : Bool) :
    Bool :=
  comunitariaOPopular && titularDeDerechosColectivos && enSuTerritorio && nueva

/-! ## Arts. 37, 107, 110, 113 y 115: autorizaciones que hacen falta -/

/-- Autorizaciones de la ley. -/
inductive Autorizacion where
  | aprovechamientoProductivo
  | usoParaConsumoHumano
  /-- La da el gobierno autónomo descentralizado y se registra ante la Autoridad del Agua. -/
  | conexionALaRed
  deriving DecidableEq, Repr

/-- Quién aprovecha el agua. -/
inductive Operacion where
  | industriaConFuentePropia
  | industriaDesdeLaRed
  | extraccionDeSal
  | mineria (conCampamento : Bool)
  | hidrocarburos (conCampamento : Bool)
  | turismoRecreativoPermanente
  | servicioDeAguaPotable
  deriving DecidableEq, Repr

/-- Art. 37: la provisión de agua potable y saneamiento "presupone el otorgamiento de una autorización de
uso". Art. 107: la industria con agua de fuentes hídricas pide "la autorización de aprovechamiento
productivo a la Autoridad Única del Agua", y la que toma agua de la red obtiene "del gobierno autónomo
descentralizado la autorización para la conexión". Arts. 110 y 113: "También deberá obtenerse la
autorización de uso del agua para consumo humano en campamentos". Art. 115: "El agua
utilizada en actividades turísticas recreacionales permanentes, deberá contar con la autorización de
aprovechamiento productivo". -/
def autorizacionesNecesarias : Operacion → List Autorizacion
  | .industriaConFuentePropia => [.aprovechamientoProductivo]
  | .industriaDesdeLaRed => [.conexionALaRed]
  | .extraccionDeSal => [.aprovechamientoProductivo]
  | .mineria conCampamento | .hidrocarburos conCampamento =>
    .aprovechamientoProductivo :: (if conCampamento then [.usoParaConsumoHumano] else [])
  | .turismoRecreativoPermanente => [.aprovechamientoProductivo]
  | .servicioDeAguaPotable => [.usoParaConsumoHumano]

/-- Una mina con campamento necesita dos autorizaciones: la del proceso no cubre el agua que beben sus
trabajadores. -/
example : (autorizacionesNecesarias (.mineria true)).length = 2 ∧
    (autorizacionesNecesarias (.mineria false)).length = 1 := by decide

/-- Art. 110: en minería "se respetará estrictamente el orden de prelación que establece la Constitución,
es decir, consumo humano, riego que garantice la soberanía alimentaria, caudal ecológico y actividades
productivas". La mina es una actividad productiva: todos los demás destinos van antes. -/
theorem la_mineria_va_al_final (u : UsoDelAgua) (h : u ≠ .productivo) :
    prevaleceSobre u (usoDe (.productivo .estrategicaOIndustrial)) = true := by
  cases u <;> first | rfl | exact absurd rfl h

/-! ## Arts. 112 y 114: devolución del agua -/

/-- A dónde vuelve el agua de una mina. -/
inductive CauceDeDevolucion where
  | original
  | masAdecuado
  | otro
  deriving DecidableEq, Repr

/-- Art. 112: el agua de actividades mineras "se devolverá al cauce original de donde se la tomó o al cauce
que sea más adecuado, con la obligación del usuario de tratarla antes de su descarga y vertido", en
condiciones "que no afecten a los acuíferos de agua dulce en el subsuelo, fuentes de agua para consumo
humano, riego, ni abrevadero". -/
def devolucionValida (c : CauceDeDevolucion) (tratada afectaFuentes : Bool) : Bool :=
  c != .otro && tratada && !afectaFuentes

/-- Art. 114: para inyectar desechos líquidos de hidrocarburos "se contará previamente con el respectivo
permiso ambiental, el que garantizará condiciones seguras". -/
def inyeccionValida (permisoAmbientalPrevio afectaFuentes : Bool) : Bool :=
  permisoAmbientalPrevio && !afectaFuentes

/-! ## Arts. 108 y 109: acuicultura y manglares -/

/-- Art. 108: la acuicultura "que no se considere incluida en la soberanía alimentaria" causa "el pago de
las tarifas establecidas en la presente Ley, cuando sea consuntivo". -/
def acuiculturaPagaTarifa (deSoberaniaAlimentaria consuntiva : Bool) : Bool :=
  !deSoberaniaAlimentaria && consuntiva

/-- Art. 109: "No se otorgarán autorizaciones de aprovechamiento productivo del agua en manglares. Solo
podrán obtener y renovar dicha autorización y con fines de actividad de acuicultura, quienes cumplan con
el proceso de regularización establecido en el Reglamento". -/
def autorizableEnManglar (esAcuicultura regularizado : Bool) : Bool := esAcuicultura && regularizado

/-! ## Arts. 117, 119 y 121: aguas subterráneas -/

/-- Pozo o galería que se quiere explotar. -/
structure Pozo where
  licenciaDeExploracion : Bool
  perjudicaElAcuiferoOLaCalidad : Bool
  perjudicaElAreaSuperficial : Bool
  interfiereConOtrasAfloraciones : Bool
  deriving DecidableEq, Repr

/-- Art. 117: para explorar "se deberá contar con la respectiva licencia otorgada por la Autoridad Única
del Agua". Para usar el agua hallada se exige "Que su alumbramiento no perjudique las condiciones del
acuífero ni la calidad del agua ni al área superficial comprendida en el radio de influencia del pozo o
galería" y "Que no produzca interferencia con otros pozos, galerías o fuentes de agua". -/
def pozoAutorizable (p : Pozo) : Bool :=
  p.licenciaDeExploracion && !p.perjudicaElAcuiferoOLaCalidad && !p.perjudicaElAreaSuperficial &&
    !p.interfiereConOtrasAfloraciones

/-- Art. 119: la licencia puede darse "en terrenos de terceros siempre que el destino sea el uso para
atender necesidades de consumo humano y riego para soberanía alimentaria". -/
def puedeExplorar (terrenoAjeno : Bool) (uso : UsoDelAgua) : Bool :=
  !terrenoAjeno || uso == .consumoHumano || uso == .riego

/-- En terreno ajeno solo se perfora para los dos primeros destinos de la prelación: nunca para una
actividad productiva. -/
theorem en_terreno_ajeno_solo_los_dos_primeros (u : UsoDelAgua) :
    puedeExplorar true u = true ↔ Constitucion.prelacion u ≤ 2 := by cases u <;> decide

/-- Art. 121: quienes "perforen el suelo y alumbren aguas subterráneas, estarán obligadas a notificar de
manera inmediata a la Autoridad Única del Agua", y a dar los datos técnicos y aplicar las medidas que
dicte. -/
def cumpleElAviso (notificoDeInmediato entregoDatos aplicoMedidas : Bool) : Bool :=
  notificoDeInmediato && entregoDatos && aplicoMedidas

end LeyesEcuador.RecursosHidricos
