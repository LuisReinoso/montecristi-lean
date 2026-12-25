import LeyesEcuador.Constitucion.Asamblea

/-!
# Finanzas públicas (Constitución, Arts. 140, 286, 290, 295, 296, 298 y 301)

Autor: Daniel Sánchez

Qué se puede financiar con qué ingresos, cuándo cabe endeudarse, el
calendario y las mayorías del Presupuesto General del Estado, las
preasignaciones y quién crea tributos.
-/

namespace LeyesEcuador.Constitucion

/-! ## Art. 286: egresos permanentes -/

/-- Lo que el Art. 286 necesita saber de un presupuesto, en centavos.
`prioritarios` es la parte de los egresos permanentes que va a salud,
educación y justicia. Se usa `Nat` y no `Centavos` para que `omega` vea
las cuentas. -/
structure Presupuesto where
  ingresosPermanentes : Nat
  egresosPermanentes : Nat
  prioritarios : Nat
  deriving Repr

/-- Art. 286: "Los egresos permanentes se financiarán con ingresos
permanentes." -/
def reglaGeneral286 (p : Presupuesto) : Bool := p.egresosPermanentes ≤ p.ingresosPermanentes

/-- Art. 286: "Los egresos permanentes para salud, educación y justicia serán
prioritarios y, de manera excepcional, podrán ser financiados con ingresos no
permanentes." Lo demás tiene que caber en los ingresos permanentes. No se
modela cuándo una situación es excepcional (I-59). -/
def cumpleArt286 (p : Presupuesto) : Bool :=
  p.egresosPermanentes - p.prioritarios ≤ p.ingresosPermanentes

theorem general_implica_286 (p : Presupuesto) (h : reglaGeneral286 p = true) :
    cumpleArt286 p = true := by
  unfold reglaGeneral286 at h
  unfold cumpleArt286
  have := of_decide_eq_true h
  exact decide_eq_true (by omega)

/-- La excepción no alcanza al gasto permanente de otros sectores: si ese
gasto solo ya supera los ingresos permanentes, el presupuesto incumple. -/
theorem excepcion_solo_prioritarios (p : Presupuesto)
    (h : p.ingresosPermanentes < p.egresosPermanentes - p.prioritarios) :
    cumpleArt286 p = false := by
  unfold cumpleArt286
  exact decide_eq_false (by omega)

/-! ## Art. 290: endeudamiento -/

/-- Art. 290, numeral 1: "Se recurrirá al endeudamiento público solo cuando
los ingresos fiscales y los recursos provenientes de cooperación internacional
sean insuficientes." -/
def puedeEndeudarse (necesidades ingresosFiscales cooperacion : Centavos) : Bool :=
  ingresosFiscales + cooperacion < necesidades

/-- En qué se gasta un préstamo. -/
inductive DestinoDeuda where
  | infraestructura
  /-- Programas o proyectos de inversión con capacidad financiera de pago. -/
  | inversionConCapacidadDePago
  | inversionSinCapacidadDePago
  | gastoCorriente
  deriving Repr, DecidableEq

/-- Art. 290, numeral 3: "Con endeudamiento público se financiarán
exclusivamente programas y proyectos de inversión para infraestructura, o que
tengan capacidad financiera de pago." -/
def destinoPermitido : DestinoDeuda → Bool
  | .infraestructura | .inversionConCapacidadDePago => true
  | _ => false

/-- Con deuda no se pagan sueldos ni otro gasto corriente. -/
theorem deuda_no_paga_gasto_corriente : destinoPermitido .gastoCorriente = false := rfl

/-! ## Art. 140: proyectos urgentes en materia económica -/

/-- Art. 140: "Mientras se discuta un proyecto calificado de urgente, la
Presidenta o Presidente de la República no podrá enviar otro, salvo que se
haya decretado el estado de excepción." -/
def puedeEnviarUrgente (otroEnTramite estadoExcepcion : Bool) : Bool :=
  !otroEnTramite || estadoExcepcion

/-- Art. 140: la Asamblea debe aprobar, modificar o negar el proyecto "dentro
de un plazo máximo de treinta días a partir de su recepción"; si no lo hace,
el Presidente "lo promulgará como decretoley". `dias` cuenta desde la
recepción. -/
def seVuelveDecretoLey (dias : Nat) (asambleaSePronuncio : Bool) : Bool :=
  !asambleaSePronuncio && 30 < dias

/-! ## Art. 295: aprobación del presupuesto -/

/-- Art. 295: la proforma se presenta "durante los primeros noventa días de
su gestión y, en los años siguientes, sesenta días antes del inicio del año
fiscal respectivo". -/
def diasParaPresentarPrimerAnio : Nat := 90

def diasAntesDelAnioFiscal : Nat := 60

/-- Art. 295: la Asamblea se pronuncia "en los treinta días siguientes"; si
observa, el Ejecutivo responde "en el plazo de diez días" y la Asamblea puede
ratificar "en los diez días siguientes". -/
def diasMaximosTramite : Nat := 30 + 10 + 10

/-- En los años que no son el primero, el presupuesto queda definido al
menos diez días antes de que empiece el año fiscal. -/
theorem presupuesto_antes_del_anio : diasAntesDelAnioFiscal - diasMaximosTramite = 10 := rfl

/-- Art. 120, numeral 1: la posesión del Presidente "tendrá lugar el
veinticuatro de mayo del año de su elección". El 24 de mayo es el día 144 de
un año no bisiesto. -/
def diaPosesion : Nat := 31 + 28 + 31 + 30 + 24

/-- Art. 295: "Hasta que se apruebe el presupuesto del año en que se posesiona
la Presidenta o Presidente de la República, regirá el presupuesto anterior."
Si todos los plazos se agotan, el presupuesto nuevo rige desde el día 284 del
año (11 de octubre): más de nueve meses con el presupuesto anterior. No
aplica cuando la posesión es en otra fecha, como tras el Art. 148. -/
theorem presupuesto_anterior_hasta_octubre :
    diaPosesion + diasParaPresentarPrimerAnio + diasMaximosTramite = 284 := rfl

/-- Lo que hacen la Asamblea y el Ejecutivo con la proforma. -/
structure TramiteProforma where
  /-- La Asamblea se pronunció dentro de los treinta días. -/
  asambleaSePronuncia : Bool
  /-- Su pronunciamiento fue observar (no aprobar). -/
  observa : Bool
  /-- El Ejecutivo aceptó las observaciones. -/
  ejecutivoAcepta : Bool
  /-- Votos para ratificar las observaciones, y total de integrantes. -/
  votosRatificar : Nat
  integrantes : Nat
  deriving Repr

/-- Art. 295: "Si transcurrido este plazo la Asamblea Nacional no se
pronuncia, entrarán en vigencia la proforma y la programación elaboradas por
la Función Ejecutiva." Si observa, la Asamblea "podrá ratificar sus
observaciones, en un solo debate, con el voto de dos tercios de sus
integrantes. De lo contrario, entrarán en vigencia la programación o proforma
enviadas en segunda instancia por la Función Ejecutiva." -/
def prevalecenObservaciones (t : TramiteProforma) : Bool :=
  t.asambleaSePronuncia && t.observa
    && (t.ejecutivoAcepta || alMenos 2 3 t.votosRatificar t.integrantes)

/-- Sin dos tercios y sin el acuerdo del Ejecutivo, rige el presupuesto del
Ejecutivo. -/
theorem sin_dos_tercios_gana_el_ejecutivo (t : TramiteProforma)
    (ha : t.ejecutivoAcepta = false) (hv : alMenos 2 3 t.votosRatificar t.integrantes = false) :
    prevalecenObservaciones t = false := by
  simp [prevalecenObservaciones, ha, hv]

/-- Art. 295: "Las observaciones de la Asamblea Nacional serán sólo por
sectores de ingresos y gastos, sin alterar el monto global de la proforma."
Cada lista tiene el monto de cada sector, en el mismo orden. -/
def observacionValida (proforma observada : List Centavos) : Bool :=
  proforma.length == observada.length && proforma.sum == observada.sum

/-- Pasar 50 millones de un sector a otro es válido; recortar 50 millones,
no. -/
example : observacionValida [usd 300000000, usd 200000000] [usd 250000000, usd 250000000]
    = true := by decide
example : observacionValida [usd 300000000, usd 200000000] [usd 250000000, usd 200000000]
    = false := by decide

/-! ## Art. 298: preasignaciones -/

/-- Destinos de una preasignación presupuestaria. -/
inductive DestinoPreasignacion where
  | gobiernosAutonomos
  | salud
  | educacion
  | educacionSuperior
  | investigacionCienciaTecnologia
  | otro
  deriving Repr, DecidableEq

/-- Art. 298: hay preasignaciones "destinadas a los gobiernos autónomos
descentralizados, al sector salud, al sector educación, a la educación
superior; y a la investigación, ciencia, tecnología e innovación" y "Se
prohíbe crear otras preasignaciones presupuestarias." -/
def preasignacionPermitida : DestinoPreasignacion → Bool
  | .otro => false
  | _ => true

/-! ## Art. 301: quién crea tributos -/

inductive Tributo where
  | impuesto
  | tasa
  | contribucionEspecial
  deriving Repr, DecidableEq

/-- Cómo se intenta crear o cambiar un tributo. -/
inductive Instrumento where
  /-- Ley sancionada por la Asamblea a iniciativa del Ejecutivo. -/
  | leyIniciativaEjecutivo
  /-- Ley con otra iniciativa (asambleístas, ciudadanía). -/
  | leyOtraIniciativa
  /-- Acto normativo de un órgano competente (por ejemplo, una ordenanza). -/
  | actoNormativoCompetente
  deriving Repr, DecidableEq

/-- Art. 301: "Sólo por iniciativa de la Función Ejecutiva y mediante ley
sancionada por la Asamblea Nacional se podrá establecer, modificar, exonerar o
extinguir impuestos. Sólo por acto normativo de órgano competente se podrán
establecer, modificar, exonerar y extinguir tasas y contribuciones." Una ley
es un acto normativo de órgano competente (I-22). -/
def instrumentoValido : Tributo → Instrumento → Bool
  | .impuesto, .leyIniciativaEjecutivo => true
  | .impuesto, _ => false
  | _, _ => true

/-- La Asamblea no puede crear ni subir un impuesto por su cuenta. -/
theorem impuesto_requiere_ejecutivo :
    instrumentoValido .impuesto .leyOtraIniciativa = false := rfl

/-- Un municipio no puede crear impuestos por ordenanza, pero sí tasas. -/
theorem ordenanza_tasa_no_impuesto :
    instrumentoValido .impuesto .actoNormativoCompetente = false ∧
      instrumentoValido .tasa .actoNormativoCompetente = true := ⟨rfl, rfl⟩

/-! ## Art. 296: informes semestrales de ejecución presupuestaria -/

/-- Art. 296: la Función Ejecutiva "presentará cada semestre a la Asamblea Nacional el
informe sobre la ejecución presupuestaria". Un semestre son seis meses (I-45). -/
def mesesPorSemestre : Nat := 6

def informesSemestralesAlAnio : Nat := 12 / mesesPorSemestre

theorem dos_informes_al_anio : informesSemestralesAlAnio = 2 := rfl

/-- Un informe presentado a más de seis meses del anterior llega tarde. -/
def informeAlDia (mesesDesdeElUltimo : Nat) : Bool := mesesDesdeElUltimo ≤ mesesPorSemestre

example : informeAlDia 6 = true := by decide
example : informeAlDia 7 = false := by decide

/-! ## Arts. 287, 288, 291, 292 y 293: fuentes de financiamiento, compras, endeudamiento y presupuesto -/

/-- Art. 287: "Toda norma que cree una obligación financiada con recursos públicos establecerá la fuente
de financiamiento correspondiente". -/
def normaValidaSinFuente (creaObligacionConRecursosPublicos fuenteEstablecida : Bool) : Bool :=
  !creaObligacionConRecursosPublicos || fuenteEstablecida

theorem obligacion_sin_fuente_no_es_valida : normaValidaSinFuente true false = false := rfl

/-- Art. 287, segunda frase: "Solamente las instituciones de derecho público podrán financiarse con tasas
y contribuciones especiales establecidas por ley". -/
def puedeCobrarTasas (derechoPublico establecidasPorLey : Bool) : Bool :=
  derechoPublico && establecidasPorLey
theorem solo_derecho_publico_cobra_tasas (ley : Bool) : puedeCobrarTasas false ley = false := rfl

/-- Aun una institución de derecho público necesita que las tasas estén establecidas por ley. -/
theorem tasas_sin_ley_no_se_cobran (derechoPublico : Bool) :
    puedeCobrarTasas derechoPublico false = false := by
  cases derechoPublico <;> rfl

/-- Art. 288: "Se priorizarán los productos y servicios nacionales, en particular los provenientes de la
economía popular y solidaria, y de las micro, pequeñas y medianas unidades productivas."

Grado de prioridad: 0, ninguna; 1, por ser nacional; 2, la de los nacionales que el artículo destaca. -/
def prioridadEnCompras (nacional economiaPopularOSolidaria mipyme : Bool) : Nat :=
  if !nacional then 0 else if economiaPopularOSolidaria || mipyme then 2 else 1

theorem nacional_tiene_prioridad (e m : Bool) :
    prioridadEnCompras false e m < prioridadEnCompras true e m := by
  cases e <;> cases m <;> decide

/-- Art. 291: "realizarán análisis financieros, sociales y ambientales previos del impacto de los
proyectos que impliquen endeudamiento público". -/
def endeudamientoConAnalisis (implicaEndeudamientoPublico analisisFinanciero analisisSocial
    analisisAmbiental : Bool) : Bool :=
  !implicaEndeudamientoPublico || (analisisFinanciero && analisisSocial && analisisAmbiental)
theorem endeudarse_sin_analisis_no_puede (financiero social : Bool) :
    endeudamientoConAnalisis true financiero social false = false := by
  simp [endeudamientoConAnalisis]

/-- Hacen falta los tres análisis, y con los tres basta. -/
theorem endeudarse_con_los_tres_analisis (f s a : Bool) :
    endeudamientoConAnalisis true f s a = true ↔ f = true ∧ s = true ∧ a = true := by
  cases f <;> cases s <;> cases a <;> decide

/-- Art. 292: el Presupuesto General del Estado incluye "todos los ingresos y egresos del sector público,
con excepción de los pertenecientes a la seguridad social, la banca pública, las empresas públicas y los
gobiernos autónomos descentralizados". -/
def enPresupuestoGeneral (seguridadSocial bancaPublica empresaPublica gobiernoAutonomo : Bool) : Bool :=
  !(seguridadSocial || bancaPublica || empresaPublica || gobiernoAutonomo)

theorem gad_fuera_del_presupuesto_general : enPresupuestoGeneral false false false true = false := rfl

/-- Art. 293: "se ajustarán a los planes regionales, provinciales, cantonales y parroquiales,
respectivamente, en el marco del Plan Nacional de Desarrollo". -/
def presupuestoAjustadoAPlan (planDelMismoNivel enElMarcoDelPlanNacional : Bool) : Bool :=
  planDelMismoNivel && enElMarcoDelPlanNacional
theorem presupuesto_sin_plan_no_es_ajustado (marco : Bool) :
    presupuestoAjustadoAPlan false marco = false := rfl

/-- Ajustarse al plan del propio nivel no basta si sale del marco del Plan Nacional. -/
theorem presupuesto_fuera_del_plan_nacional (plan : Bool) :
    presupuestoAjustadoAPlan plan false = false := by
  cases plan <;> rfl

/-! ## Arts. 299, 300, 303, 305 y 307: cuenta única, tributación, política monetaria, aranceles y renuncia diplomática -/

/-- Art. 299: "Se prohíbe a las entidades del sector público invertir sus recursos en el exterior sin
autorización legal". -/
def puedeInvertirEnExterior (entidadDelSectorPublico autorizacionLegal : Bool) : Bool :=
  !entidadDelSectorPublico || autorizacionLegal
theorem inversion_exterior_sin_autorizacion_prohibida :
    puedeInvertirEnExterior true false = false := rfl

/-- La prohibición alcanza solo al sector público: un particular no la necesita. -/
theorem particular_invierte_en_exterior (autorizacion : Bool) :
    puedeInvertirEnExterior false autorizacion = true := rfl

/-- Art. 300: "Se priorizarán los impuestos directos y progresivos". -/
def prioridadImpuestoDirectoProgresivo (directo progresivo : Bool) : Bool := directo && progresivo
theorem impuesto_directo_progresivo_prioritario :
    prioridadImpuestoDirectoProgresivo true true = true := rfl

/-- Un impuesto que es solo directo, o solo progresivo, no entra en la prioridad. -/
theorem solo_una_cualidad_no_basta :
    prioridadImpuestoDirectoProgresivo true false = false
      ∧ prioridadImpuestoDirectoProgresivo false true = false := ⟨rfl, rfl⟩

/-- Art. 303: "La formulación de las políticas monetaria, crediticia, cambiaria y financiera es facultad
exclusiva de la Función Ejecutiva". -/
inductive FuncionDelEstado where
  | ejecutiva
  | legislativa
  | judicial
  | transparenciaYControlSocial
  | electoral
  deriving Repr, DecidableEq

def formulaPoliticaMonetaria : FuncionDelEstado → Bool
  | .ejecutiva => true
  | _ => false

/-- Si una función puede formular la política monetaria, es la Función Ejecutiva. -/
theorem politica_monetaria_solo_ejecutiva (f : FuncionDelEstado)
    (h : formulaPoliticaMonetaria f = true) : f = .ejecutiva := by
  cases f <;> simp_all [formulaPoliticaMonetaria]

/-- Art. 305: "La creación de aranceles y la fijación de sus niveles son competencia exclusiva de la Función
Ejecutiva". -/
def competenciaArancelaria : FuncionDelEstado → Bool
  | .ejecutiva => true
  | _ => false
/-- Si una función tiene la competencia arancelaria, es la Función Ejecutiva. -/
theorem arancel_solo_ejecutiva (f : FuncionDelEstado) (h : competenciaArancelaria f = true) :
    f = .ejecutiva := by
  cases f <;> simp_all [competenciaArancelaria]

/-- Art. 307: los contratos con extranjeros "llevarán implícita la renuncia de éstas a toda reclamación
diplomática, salvo contrataciones que correspondan al servicio diplomático". -/
def renunciaReclamacionDiplomatica (contratoConExtranjero servicioDiplomatico : Bool) : Bool :=
  contratoConExtranjero && !servicioDiplomatico

theorem contrato_de_servicio_diplomatico_sin_renuncia : renunciaReclamacionDiplomatica true true = false := rfl

/-! ## Arts. 308, 309, 311 y 312: sistema financiero -/

/-- Art. 308: "Se prohíben las prácticas colusorias, el anatocismo y la usura". -/
def cobroPermitido (colusorioOAnatocismoOUsura : Bool) : Bool := !colusorioOAnatocismoOUsura

theorem anatocismo_prohibido : cobroPermitido true = false := rfl

/-- Art. 308: "La regulación y el control del sector financiero privado no trasladarán la responsabilidad
de la solvencia bancaria ni supondrán garantía alguna del Estado". -/
def garantiaEstatalDeSolvencia (_hayRegulacionOControl : Bool) : Bool := false
theorem sin_garantia_estatal_de_solvencia (regulacion : Bool) :
    garantiaEstatalDeSolvencia regulacion = false := rfl

/-- Art. 309: "Los directivos de las entidades de control serán responsables administrativa, civil y
penalmente por sus decisiones". -/
inductive TipoDeResponsabilidad where
  | administrativa
  | civil
  | penal
  deriving Repr, DecidableEq
def directivoResponsable (directivoDeEntidadDeControl : Bool) (_tipo : TipoDeResponsabilidad) :
    Bool :=
  directivoDeEntidadDeControl
/-- El directivo responde en las tres clases de responsabilidad. -/
theorem directivo_de_control_responde (t : TipoDeResponsabilidad) :
    directivoResponsable true t = true := rfl

/-- Art. 311: el sector popular y solidario recibe "un tratamiento diferenciado y preferencial del Estado",
en la medida en que impulse la economía popular y solidaria. -/
def tratamientoPreferencial (iniciativaDelSectorPopularOMipyme impulsaEconomiaPopularYSolidaria : Bool) :
    Bool :=
  iniciativaDelSectorPopularOMipyme && impulsaEconomiaPopularYSolidaria
theorem preferencia_condicionada (iniciativa : Bool) :
    tratamientoPreferencial iniciativa false = false := by
  cases iniciativa <;> rfl

/-- Art. 312: "Se prohíbe la participación en el control del capital, la inversión o el patrimonio de los
medios de comunicación social, a entidades o grupos financieros, sus representantes legales, miembros de su
directorio y accionistas". -/
def puedeControlarMedios (entidadFinanciera : Bool) : Bool := !entidadFinanciera

theorem financiero_no_controla_medios : puedeControlarMedios true = false := rfl

/-! ## Arts. 280, 289, 294, 297 y 339: planificación, deuda, proforma y programas -/

/-- Cómo obliga el Plan Nacional de Desarrollo. -/
inductive Observancia where
  | obligatoria
  | indicativa
  deriving Repr, DecidableEq

/-- Art. 280: la observancia del Plan Nacional de Desarrollo "será de carácter obligatorio para
el sector público e indicativo para los demás sectores". -/
def observanciaDelPlan (sectorPublico : Bool) : Observancia :=
  if sectorPublico then .obligatoria else .indicativa

theorem plan_indicativo_para_privados : observanciaDelPlan false = .indicativa := rfl

/-- Art. 289: la contratación de deuda pública "se regirá por las directrices de la respectiva
planificación y presupuesto, y será autorizada por un comité de deuda y financiamiento". Rige
en todos los niveles del Estado. -/
def deudaContratable (sujetaAPlanificacionYPresupuesto autorizadaPorElComite : Bool) : Bool :=
  sujetaAPlanificacionYPresupuesto && autorizadaPorElComite

theorem deuda_sin_comite : deudaContratable true false = false := rfl

/-- Art. 294: "La Función Ejecutiva elaborará cada año la proforma presupuestaria anual y la
programación presupuestaria cuatrianual." Años que cubre cada instrumento. -/
def aniosProforma : Nat := 1
def aniosProgramacion : Nat := 4

/-- Lo que hace la Asamblea con la proforma. -/
inductive DecisionProforma where
  | aprueba
  | observa
  deriving Repr, DecidableEq

/-- Art. 294: la Asamblea "controlará que la proforma anual y la programación cuatrianual se
adecuen a la Constitución, a la ley y al Plan Nacional de Desarrollo y, en consecuencia, las
aprobará u observará". -/
def decisionSobreProforma (seAdecuaALaConstitucion seAdecuaALaLey seAdecuaAlPlan : Bool) :
    DecisionProforma :=
  if seAdecuaALaConstitucion && seAdecuaALaLey && seAdecuaAlPlan then .aprueba else .observa

theorem proforma_fuera_del_plan : decisionSobreProforma true true false = .observa := rfl

/-- Art. 297: "Todo programa financiado con recursos públicos tendrá objetivos, metas y un plazo
predeterminado para ser evaluado". -/
def programaBienFormulado (objetivos metas plazoDeEvaluacion : Bool) : Bool :=
  objetivos && metas && plazoDeEvaluacion

theorem programa_sin_plazo : programaBienFormulado true true false = false := rfl

/-- Origen de una inversión. -/
inductive OrigenInversion where
  | nacional
  | extranjera
  deriving Repr, DecidableEq

/-- Art. 339: el Estado promoverá las inversiones "otorgando prioridad a la inversión nacional".
La inversión extranjera directa "será complementaria a la nacional". -/
def tienePrioridadSobre (a b : OrigenInversion) : Bool := a == .nacional && b == .extranjera

theorem nacional_antes_que_extranjera : tienePrioridadSobre .nacional .extranjera = true := rfl
theorem extranjera_no_antes_que_nacional : tienePrioridadSobre .extranjera .nacional = false := rfl

end LeyesEcuador.Constitucion
