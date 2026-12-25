import LeyesEcuador.Basico

/-!
# Servicio público (Constitución, Arts. 53, 54, 225, 226 y 228 a 233)

Autor: Daniel Sánchez

Cuándo se puede tener más de un cargo público, qué declaración patrimonial es
obligatoria y cuándo se presume enriquecimiento ilícito, y quién no puede ser
funcionario de un organismo de control. También cuándo responden el Estado y los
proveedores por un servicio, y quién es servidor público.
-/

namespace LeyesEcuador.Constitucion

/-- Art. 230, numeral 1: se prohíbe "desempeñar más de un cargo público
simultáneamente a excepción de la docencia universitaria siempre que su horario lo
permita". -/
def puedeTenerDosCargos (docenciaUniversitaria horarioPermite : Bool) : Bool :=
  docenciaUniversitaria && horarioPermite

/-- Fuera de la docencia universitaria, dos cargos públicos a la vez están
prohibidos, aunque el horario lo permita. -/
theorem otro_cargo_no_docente_prohibido (horarioPermite : Bool) :
    puedeTenerDosCargos false horarioPermite = false := rfl

example : puedeTenerDosCargos true true = true := by decide
example : puedeTenerDosCargos true false = false := by decide

/-- Art. 231: "quienes incumplan este deber no podrán posesionarse en sus cargos". -/
def puedePosesionarse (presentoDeclaracion : Bool) : Bool := presentoDeclaracion

theorem sin_declaracion_no_hay_posesion : puedePosesionarse false = false := rfl

/-- Art. 231: "La falta de presentación de la declaración al término de las
funciones o la inconsistencia no justificada entre las declaraciones hará presumir
enriquecimiento ilícito." La inconsistencia se recibe como dato (I-42). -/
def presumeEnriquecimientoIlicito (noPresentoAlTerminar inconsistenciaNoJustificada : Bool) : Bool :=
  noPresentoAlTerminar || inconsistenciaNoJustificada

/-- Basta una de las dos causas para que haya presunción. -/
theorem una_causa_basta (inconsistencia : Bool) :
    presumeEnriquecimientoIlicito true inconsistencia = true := by
  simp [presumeEnriquecimientoIlicito]

/-- Art. 232: "No podrán ser funcionarias ni funcionarios ni miembros de
organismos directivos de entidades que ejerzan la potestad estatal de control y
regulación, quienes tengan intereses en las áreas que vayan a ser controladas o
reguladas o representen a terceros que los tengan". -/
def puedeSerFuncionarioDeControl (tieneIntereses representaTerceros : Bool) : Bool :=
  !(tieneIntereses || representaTerceros)

/-- Quien llega a un organismo de control no tiene intereses propios ni representa
a quien los tenga. -/
theorem control_sin_intereses (t r : Bool) (h : puedeSerFuncionarioDeControl t r = true) :
    t = false ∧ r = false := by
  cases t <;> cases r <;> simp_all [puedeSerFuncionarioDeControl]

/-! ## Art. 225: sector público -/

/-- Art. 225: "El sector público comprende: 1. Los organismos y dependencias de las
funciones Ejecutiva, Legislativa, Judicial, Electoral y de Transparencia y Control
Social." Y también "Las entidades que integran el régimen autónomo descentralizado",
"Los organismos y entidades creados por la Constitución o la ley para el ejercicio de la
potestad estatal, para la prestación de servicios públicos o para desarrollar actividades
económicas asumidas por el Estado" y "Las personas jurídicas creadas por acto normativo de
los gobiernos autónomos descentralizados para la prestación de servicios públicos". Basta
una de las cuatro categorías. Una universidad particular creada por ley (Art. 354) no
cumple la finalidad del numeral 3. -/
def esSectorPublico (funcionDelEstado regimenAutonomo creadaPorLeyParaFinPublico
    personaDeGADParaServicioPublico : Bool) : Bool :=
  funcionDelEstado || regimenAutonomo || creadaPorLeyParaFinPublico
    || personaDeGADParaServicioPublico

/-- Una persona jurídica creada por un gobierno autónomo descentralizado es sector público
aunque no sea de ninguna función ni de un régimen autónomo. -/
theorem persona_de_gad_es_sector_publico :
    esSectorPublico false false false true = true := rfl

example : esSectorPublico false false false false = false := by decide

/-! ## Art. 233: responsabilidad y sanciones de servidores públicos -/

/-- Art. 233: quienes tienen sentencia condenatoria ejecutoriada por los delitos listados
"estarán impedidos para ser candidatos a cargos de elección popular, para contratar con el Estado,
para desempeñar empleos o cargos públicos". -/
inductive ActividadVedada where
  | candidatoAEleccionPopular
  | contratarConElEstado
  | empleoOCargoPublico
  deriving Repr, DecidableEq
def inhabilitadoPorCorrupcion (condenaEjecutoriadaPorDelitoListado : Bool) (_actividad : ActividadVedada) :
    Bool :=
  condenaEjecutoriadaPorDelitoListado
theorem sin_condena_ejecutoriada_no_inhabilita (a : ActividadVedada) :
    inhabilitadoPorCorrupcion false a = false := rfl

/-- La condena ejecutoriada impide las tres actividades a la vez. -/
theorem condena_inhabilita_en_las_tres (a : ActividadVedada) :
    inhabilitadoPorCorrupcion true a = true := rfl

/-- Art. 233, inciso segundo: "delitos de peculado, cohecho, concusión y enriquecimiento ilícito. La
acción para perseguirlos y las penas correspondientes serán imprescriptibles". Los demás delitos del
inciso tercero solo inhabilitan. -/
def accionPersiguible (peculadoCohechoConcusionOEnriquecimiento : Bool)
    (aniosTranscurridos plazoOrdinario : Nat) : Bool :=
  peculadoCohechoConcusionOEnriquecimiento || aniosTranscurridos ≤ plazoOrdinario
theorem corrupcion_imprescriptible (anios plazo : Nat) : accionPersiguible true anios plazo = true := by
  simp [accionPersiguible]

/-! ## Art. 226: principio de legalidad -/

/-- Art. 226: las instituciones y servidores públicos "ejercerán solamente las competencias y
facultades que les sean atribuidas en la Constitución y la ley". -/
def puedeEjercerLaFacultad (atribuidaPorLaConstitucionOLaLey : Bool) : Bool :=
  atribuidaPorLaConstitucionOLaLey

theorem sin_atribucion_no_hay_facultad : puedeEjercerLaFacultad false = false := rfl

/-! ## Art. 228: ingreso por concurso -/

/-- Cómo llega una persona a su cargo público. -/
inductive TipoDeCargo where
  | carrera
  | eleccionPopular
  | libreNombramientoYRemocion
  deriving Repr, DecidableEq

/-- Art. 228: "El ingreso al servicio público, el ascenso y la promoción en la carrera
administrativa se realizarán mediante concurso de méritos y oposición", "con excepción de las
servidoras y servidores públicos de elección popular o de libre nombramiento y remoción". -/
def requiereConcurso : TipoDeCargo → Bool
  | .carrera => true
  | _ => false

/-- Art. 228: "Su inobservancia provocará la destitución de la autoridad nominadora." -/
def destituirALaNominadora (cargo : TipoDeCargo) (huboConcurso : Bool) : Bool :=
  requiereConcurso cargo && !huboConcurso

theorem nombramiento_sin_concurso : destituirALaNominadora .carrera false = true := rfl

/-- Nombrar sin concurso a alguien de libre nombramiento no acarrea sanción. -/
theorem libre_nombramiento_sin_sancion (c : Bool) :
    destituirALaNominadora .libreNombramientoYRemocion c = false := rfl

/-! ## Arts. 53 y 54: responsabilidad por los servicios -/

/-- Art. 53: "El Estado responderá civilmente por los daños y perjuicios causados a las personas
por negligencia y descuido en la atención de los servicios públicos que estén a su cargo, y por
la carencia de servicios que hayan sido pagados." Son dos causas separadas (I-262). -/
def estadoRespondePorServicio (danioPorNegligencia servicioPagado servicioPrestado : Bool) :
    Bool :=
  danioPorNegligencia || (servicioPagado && !servicioPrestado)

/-- Cobrar un servicio y no prestarlo obliga al Estado aunque no se pruebe negligencia. -/
theorem servicio_cobrado_y_no_prestado (n : Bool) :
    estadoRespondePorServicio n true false = true := by
  simp [estadoRespondePorServicio]

/-- Si el servicio se prestó y no hubo negligencia, no hay responsabilidad por el Art. 53. -/
theorem servicio_prestado_sin_negligencia (p : Bool) :
    estadoRespondePorServicio false p true = false := by
  simp [estadoRespondePorServicio]

/-- Art. 54: quienes presten servicios públicos o produzcan o comercialicen bienes de consumo
"serán responsables civil y penalmente por la deficiente prestación del servicio, por la calidad
defectuosa del producto, o cuando sus condiciones no estén de acuerdo con la publicidad
efectuada o con la descripción que incorpore." -/
def proveedorResponde (servicioDeficiente productoDefectuoso conformeALaPublicidad
    conformeALaDescripcion : Bool) : Bool :=
  servicioDeficiente || productoDefectuoso || !conformeALaPublicidad || !conformeALaDescripcion

/-- Un producto sin defectos que no es lo que se anunció también genera responsabilidad. -/
theorem publicidad_enganosa_basta (d : Bool) :
    proveedorResponde false false false d = true := by
  cases d <;> rfl

/-- La única forma de no responder es cumplir las cuatro condiciones. -/
theorem proveedor_no_responde_iff (s p a d : Bool) :
    proveedorResponde s p a d = false ↔ s = false ∧ p = false ∧ a = true ∧ d = true := by
  cases s <;> cases p <;> cases a <;> cases d <;> decide

/-! ## Art. 229: quién es servidor público -/

/-- Cómo se vincula una persona con la entidad donde trabaja. -/
inductive VinculoLaboral where
  | obrero
  | otroTitulo
  deriving Repr, DecidableEq

/-- Art. 229: "Serán servidoras o servidores públicos todas las personas que en cualquier forma o
a cualquier título trabajen, presten servicios o ejerzan un cargo, función o dignidad dentro del
sector público." El título no es una condición: basta que la entidad sea del sector público
(Art. 225). -/
def esServidorPublico (sectorPublico : Bool) (_v : VinculoLaboral) : Bool := sectorPublico

/-- La ley que rige la relación de trabajo. -/
inductive RegimenDeTrabajo where
  | codigoDelTrabajo
  | leyDelServicioPublico
  deriving Repr, DecidableEq

/-- Art. 229: "Las obreras y obreros del sector público estarán sujetos al Código de Trabajo."
El trabajo en relación de dependencia fuera del sector público se rige por el Código.

Art. 326, numeral 16: "en las entidades de derecho privado en las que haya participación
mayoritaria de recursos públicos, quienes cumplan actividades de representación, directivas,
administrativas o profesionales, se sujetarán a las leyes que regulan la administración pública."
En esas entidades, `otroTitulo` es quien cumple esas actividades. -/
def regimenDeTrabajo (sectorPublico mayoriaDeRecursosPublicos : Bool) (v : VinculoLaboral) :
    RegimenDeTrabajo :=
  match sectorPublico || mayoriaDeRecursosPublicos, v with
  | true, .otroTitulo => .leyDelServicioPublico
  | _, _ => .codigoDelTrabajo

/-- El obrero del Estado es servidor público según el primer inciso y se rige por el Código del
Trabajo según el tercero: las dos cosas a la vez. -/
theorem obrero_publico_es_servidor_con_codigo_del_trabajo (m : Bool) :
    esServidorPublico true .obrero = true
      ∧ regimenDeTrabajo true m .obrero = .codigoDelTrabajo := ⟨rfl, by cases m <;> rfl⟩

/-- La ley del servicio público rige a quien no es obrero y trabaja en el sector público o en una
entidad privada con mayoría de recursos públicos. -/
theorem ley_del_servicio_publico_iff (s m : Bool) (v : VinculoLaboral) :
    regimenDeTrabajo s m v = .leyDelServicioPublico ↔
      (esServidorPublico s v = true ∨ m = true) ∧ v ≠ .obrero := by
  cases s <;> cases m <;> cases v <;> decide

/-- Quien trabaja en una persona jurídica creada por un gobierno autónomo descentralizado es
servidor público (Art. 225, numeral 4). -/
example : esServidorPublico (esSectorPublico false false false true) .otroTitulo = true := by
  decide

end LeyesEcuador.Constitucion
