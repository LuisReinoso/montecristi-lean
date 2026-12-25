import LeyesEcuador.CodigoFuncionJudicial.CofjFacultades

/-!
# Jurisdicción y competencia (Código Orgánico de la Función Judicial, Arts. 134, 152, 153, 154, 155, 157, 158, 160, 160.1, 162, 163, 164, 165, 166, 167, 168, 169, 214, 215, 220, 224, 226, 231, 232, 234, 237, 239 y 242)

Autor: Daniel Sánchez

Quién juzga cada causa. La jurisdicción nace con el nombramiento, se suspende y se pierde; la competencia
la reparte la ley por personas, territorio, materia y grado. El Código también dice qué territorio tiene
un juzgado cuando el Consejo de la Judicatura no lo fijó: a veces el cantón, a veces la provincia o el
distrito, según la materia.
-/

namespace LeyesEcuador.CodigoFuncionJudicial

/-! ## Arts. 152 a 154: la jurisdicción -/

/-- Situación de un juez respecto de su jurisdicción. -/
structure SituacionDelJuez where
  nombrado : Bool
  posesionado : Bool
  /-- Auto de llamamiento a juicio por delito con pena privativa de libertad, sin sentencia. -/
  llamadoAJuicio : Bool
  deLicencia : Bool
  derechosPoliticosSuspendidos : Bool
  /-- Murió, renunció con aceptación, tomó otro cargo público o fue removido o destituido en firme. -/
  perdioLaJurisdiccion : Bool
  deriving Repr, DecidableEq

/-- Art. 152: "La jurisdicción nace por el nombramiento efectuado conforme a la Constitución y la ley" y su
ejercicio empieza con la posesión. Art. 153: se suspende "Por haberse dictado auto de llamamiento a juicio
penal en su contra", "Por licencia, desde que se la obtiene hasta que termina" y "Por suspensión de sus
derechos de participación política." Art. 154: se pierde, entre otras causas, "Por remoción o destitución,
desde que quede en firme la correspondiente resolución." -/
def puedeJuzgar (s : SituacionDelJuez) : Bool :=
  s.nombrado && s.posesionado && !s.llamadoAJuicio && !s.deLicencia && !s.derechosPoliticosSuspendidos &&
    !s.perdioLaJurisdiccion

/-- Un juez llamado a juicio no puede juzgar mientras tanto, aunque siga siendo juez. -/
theorem llamado_a_juicio_no_juzga (s : SituacionDelJuez) (h : s.llamadoAJuicio = true) :
    puedeJuzgar s = false := by simp [puedeJuzgar, h]

/-- Art. 153: en los casos de los numerales 1 y 3 "se suspenderá también la remuneración. En caso de ratificarse
la inocencia, se pagará todos los sueldos no percibidos." Lo que recibe al final, por `meses` de
suspensión. -/
def sueldosAlFinal (sueldoMensual meses : Nat) (inocenciaRatificada : Bool) : Nat :=
  if inocenciaRatificada then sueldoMensual * meses else 0

/-! ## Arts. 157 a 163: cómo se fija la competencia -/

/-- Art. 157: por materia, grado y personas "está determinada en la ley", y el Consejo de la Judicatura podrá
modificarla "únicamente en los casos de creación, traslado, fusión o supresión de salas de cortes,
tribunales y juzgados", con estudio técnico. Por territorio la fija el Consejo. -/
def consejoPuedeModificar (i : Incompetencia) (creaTrasladaFusionaOSuprime estudioTecnico : Bool) : Bool :=
  i == .territorio || (creaTrasladaFusionaOSuprime && estudioTecnico)

/-- Art. 157: la competencia por territorio "Será revisada por lo menos cada cuatro años." -/
def revisionTerritorialAlDia (ultimaRevision hoy : CodigoTributario.Fecha) : Bool :=
  dentroDeAnios ultimaRevision 4 hoy

/-- Art. 162: las partes pueden convenir "expresa o tácitamente en prorrogarle la competencia territorial", y "En
ningún caso se prorroga la competencia en razón de la materia." El artículo solo habla de la territorial,
así que tampoco se prorroga por grado ni por fuero (I-2523). -/
def prorrogable (i : Incompetencia) : Bool := i == .territorio

/-- Lo que las partes pueden arreglar entre ellas no anula nada: solo la materia, que no se prorroga, trae
nulidad. -/
theorem prorrogable_no_anula (i : Incompetencia) (h : prorrogable i = true) : anulaLoActuado i = false := by
  cases i <;> simp_all [prorrogable, anulaLoActuado]

/-- Art. 162: el demandado que comparece "en la instancia sin declinar la competencia" la prorroga
tácitamente. -/
def juezPuedeSeguir (competenteDeOrigen : Bool) (falta : Incompetencia)
    (convenioExpreso comparecioSinDeclinar : Bool) : Bool :=
  competenteDeOrigen || (prorrogable falta && (convenioExpreso || comparecioSinDeclinar))

/-- Art. 160, numeral 1: si la misma demanda se presentó varias veces para aprovechar el sorteo, "será
competente la jueza o el juez al que le haya correspondido el libelo presentado primero". Cada demanda va
con su hora de presentación y el juez que le tocó, en orden de presentación. -/
def juezDeLaDemandaRepetida (demandas : List (Nat × String)) : Option String :=
  (demandas.head?).map (·.2)

/-- Presentarla de nuevo no cambia el juez. -/
theorem repetir_no_cambia_el_juez (d : Nat × String) (mas : List (Nat × String)) :
    juezDeLaDemandaRepetida (d :: mas) = juezDeLaDemandaRepetida [d] := rfl

/-- Art. 160.1: en todo cuerpo pluripersonal con "más de tres miembros para su conformación" los juzgadores se
determinan por sorteo. -/
def integraPorSorteo (miembros : Nat) : Bool := decide (3 < miembros)

/-- Art. 163, numeral 2: fijada la competencia, "no se alterará por causas supervinientes." Solo la cambia "La ley
posterior mediante disposición expresa". Art. 158: el juez tampoco puede "delegar en otro la competencia
que la ley le atribuye". -/
def competenciaCambia (_cambioDeDomicilio leyPosteriorExpresa : Bool) : Bool := leyPosteriorExpresa

/-- El demandado que se muda después de la demanda no cambia de juez. -/
theorem mudarse_no_cambia_el_juez (d : Bool) : competenciaCambia d false = false := rfl

/-- Art. 163, numeral 4: el juez de la causa principal conoce sus incidentes, pero en alimentos "los incidentes
posteriores a la providencia que fija dicha pensión, serán conocidos por jueces cuya competencia sea
establecida" por las reglas de prevención, es decir, por sorteo donde hay varios. -/
def mismoJuezParaElIncidente (esAlimentosTrasFijarPension : Bool) : Bool := !esAlimentosTrasFijarPension

/-! ## Arts. 164 y 165: suspender y perder la competencia -/

/-- Art. 164: la competencia se suspende por un recurso "siempre que la concesión del recurso sea en el efecto
suspensivo o se haya pedido la suspensión en los casos que las leyes procesales lo permiten", y por el
conflicto de competencia "hasta que se dirima el conflicto", salvo prórroga del Art. 162. -/
def competenciaSuspendida (recursoConcedido efectoSuspensivoOPedido conflicto prorrogada : Bool) : Bool :=
  (recursoConcedido && efectoSuspensivoOPedido) || (conflicto && !prorrogada)

/-- Un recurso sin efecto suspensivo no detiene al juez. -/
theorem recurso_no_suspensivo_no_detiene (r : Bool) : competenciaSuspendida r false false false = false := by
  cases r <;> rfl

/-- Art. 165: el juez la pierde en la causa "para la cual ha sido declarado incompetente por sentencia
ejecutoriada", "en la que se ha admitido la excusa o la recusación" y "cuando está ejecutada la sentencia,
en todas sus partes." Presentar la recusación no basta, salvo la del Art. 149. -/
def competenciaPerdida (incompetenteEjecutoriado excusaORecusacionAdmitida ejecutadaEnTodo : Bool) : Bool :=
  incompetenteEjecutoriado || excusaORecusacionAdmitida || ejecutadaEnTodo

/-! ## Arts. 166 a 169: domicilio y fuero -/

/-- Art. 166: "Toda persona tiene derecho a ser demandada ante la jueza o el juez de su domicilio." Art. 167: se
exceptúan los casos en que "las leyes procesales respectivas dispongan lo contrario." -/
def juezDelLugar (domicilioDelDemandado : String) (excepcionProcesal : Option String) : String :=
  excepcionProcesal.getD domicilioDelDemandado

/-- Fuero por el cargo, de menor a mayor grado. -/
inductive Fuero where
  | comun
  | corteProvincial
  | corteNacional
  deriving Repr, DecidableEq

def Fuero.grado : Fuero → Nat
  | .comun => 0
  | .corteProvincial => 1
  | .corteNacional => 2

/-- Art. 168: si alguien está sujeto a dos o más fueros, "la jueza, juez o tribunal de mayor grado será el
competente para juzgarlo", y quien tiene fuero personal "arrastra a los demás imputados, acusados o
demandados". Grado del órgano que juzga a todos. -/
def gradoQueJuzga (procesados : List (List Fuero)) : Nat :=
  (procesados.flatten.map Fuero.grado).foldr max 0

/-- Basta un procesado con fuero de Corte Nacional para que todos vayan allá. -/
theorem el_fuero_arrastra (ps : List (List Fuero)) (p : List Fuero) (hp : p ∈ ps)
    (h : Fuero.corteNacional ∈ p) : 2 ≤ gradoQueJuzga ps := by
  have hm : 2 ∈ ps.flatten.map Fuero.grado :=
    List.mem_map.mpr ⟨.corteNacional, List.mem_flatten.mpr ⟨p, hp, h⟩, rfl⟩
  have key : ∀ l : List Nat, 2 ∈ l → 2 ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a as ih =>
      intro h
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)
  exact key _ hm

/-- Un particular procesado junto con un alcalde y un ministro va a la Corte Nacional. -/
example : gradoQueJuzga [[.comun], [.corteProvincial], [.corteNacional]] = 2 := by decide

/-- Art. 169: el fuero cubre los hechos "ocurridos o realizados en el desempeño de sus funciones, aun cuando al
momento del proceso haya cesado en sus funciones", pero "si el juicio se inició antes de que la funcionaria
o funcionario se hubiera posesionado del cargo, se aplicarán las reglas generales". -/
def conservaFuero (hechoEnFunciones juicioAnteriorALaPosesion _yaCeso : Bool) : Bool :=
  hechoEnFunciones && !juicioAnteriorALaPosesion

/-- Dejar el cargo no quita el fuero, y asumirlo no lo da para un juicio que ya empezó. -/
theorem fuero_sigue_al_acto (c : Bool) :
    conservaFuero true false c = true ∧ conservaFuero true true c = false := ⟨rfl, rfl⟩

/-- Art. 169: "Se prohíbe a los jueces de juzgados dictar medidas cautelares en contra de personas que de manera
pública y notoria ejercieren una función pública sujeta a fuero superior, aún cuando del proceso no
constare dicha calidad." -/
def juzgadoPuedeDictarCautelar (sujetoAFueroSuperior notorio constaEnElProceso : Bool) : Bool :=
  !(sujetoAFueroSuperior && (notorio || constaEnElProceso))

/-! ## Arts. 214 y 215: quién reemplaza al juez -/

/-- Art. 215: el juez de primer nivel que deba "ausentarse más de veinticuatro horas de su unidad" avisa al
director provincial para que designe por sorteo un temporal. -/
def requiereTemporal (horasDeAusencia : Nat) : Bool := decide (24 < horasDeAusencia)

/-- Quién conoce la causa si falta el titular. -/
inductive Subrogante where
  | temporalDelBanco
  | principalDeLaLocalidad
  | principalDelDistritoCercano
  deriving Repr, DecidableEq

/-- Art. 214: el temporal sale "por sorteo del banco de elegibles"; "Si en una localidad no existen juezas o jueces
temporales, la causa será conocida por las juezas y jueces principales de la misma localidad y a falta o
impedimento de éstos, los de la localidad sede del distrito más cercano, siempre por sorteo." -/
def subroga (hayTemporales hayPrincipalesHabiles : Bool) : Subrogante :=
  if hayTemporales then .temporalDelBanco
  else if hayPrincipalesHabiles then .principalDeLaLocalidad
  else .principalDelDistritoCercano

/-! ## Arts. 220 a 246: el territorio cuando el Consejo calla -/

/-- Juzgados y tribunales cuyo territorio por defecto fija el Código. -/
inductive OrganoDePrimerNivel where
  | tribunalPenal
  | garantiasPenales
  | penalEspecializado
  | contravenciones
  | trabajo
  | civil
  | inquilinato
  deriving Repr, DecidableEq

/-- Ámbito territorial. -/
inductive Territorio where
  | cantonal
  | provincial
  | distrital
  deriving Repr, DecidableEq

/-- Si el Consejo de la Judicatura no fijó el territorio: Art. 220, "se entenderá que es provincial"; Art. 224,
"se entenderá que la competencia es provincial"; Art. 226, "se entenderá que es distrital"; Art. 231, "se
entenderá que es cantonal"; Art. 237, "De no determinarse el ámbito territorial, tendrán competencia distrital"; Art. 239, "se entenderá que es
cantonal"; Art. 242, "Si no se determina el ámbito territorial, tendrán competencia cantonal". -/
def territorioPorDefecto : OrganoDePrimerNivel → Territorio
  | .tribunalPenal | .garantiasPenales => .provincial
  | .penalEspecializado | .trabajo => .distrital
  | .contravenciones | .civil | .inquilinato => .cantonal

/-- Lo cercano queda en el cantón: contravenciones, pleitos civiles y arriendos. Lo laboral, en cambio, abarca
el distrito, que según el Art. 155 es la provincia. -/
theorem civil_en_el_canton_trabajo_en_el_distrito :
    territorioPorDefecto .civil = .cantonal ∧ territorioPorDefecto .inquilinato = .cantonal ∧
      territorioPorDefecto .trabajo = .distrital := ⟨rfl, rfl, rfl⟩

/-- Art. 155, numeral 2: las cortes tienen "jurisdicción en una provincia, que constituyen los distritos
judiciales". Con esa definición, distrital y provincial son el mismo territorio (I-2524). -/
def mismaExtension (a b : Territorio) : Bool := (a == .cantonal) == (b == .cantonal)

theorem distrito_es_provincia : mismaExtension .distrital .provincial = true ∧
    mismaExtension .cantonal .distrital = false := by decide

/-- Materia de violencia contra la mujer en un cantón. -/
inductive JuezDeViolencia where
  | especializado
  | garantiasPenales
  | contravenciones
  | familia
  | paz
  deriving Repr, DecidableEq

/-- Contravenciones de violencia contra la mujer o el núcleo familiar. Art. 232, numeral 3: el especializado
debe "Conocer, sustanciar y resolver las contravenciones de violencia contra la mujer". Art. 231, numeral
1: a falta de él, el de contravenciones, "siempre que en su jurisdicción no existan juezas o jueces de
violencia contra la mujer". Art. 234, numeral 3: el de familia, "En los cantones en que no exista juez o
jueza de contravenciones o de violencia contra la mujer y la familia". El Art. 232 pone a los de garantías
penales en lugar del especializado "según lo determine el Consejo de la Judicatura"; se deja fuera de este
orden porque depende de esa resolución (I-2525). -/
def juezDeContravencionDeViolencia (hayEspecializado hayDeContravenciones : Bool) : JuezDeViolencia :=
  if hayEspecializado then .especializado
  else if hayDeContravenciones then .contravenciones
  else .familia

/-- Nunca le toca al juez de paz: Art. 253, numeral 3, "En ningún caso conocerán ni resolverán sobre los
mismos." -/
theorem violencia_nunca_a_juez_de_paz (e c : Bool) : juezDeContravencionDeViolencia e c ≠ .paz := by
  cases e <;> cases c <;> decide

/-! ## Art. 134: requisitos generales -/

/-- Art. 134: para ser juez se requiere "ser ecuatoriano, estar en goce de los derechos de participación política,
ostentar el título de abogado", y para los juzgados además "haber aprobado el curso respectivo de formación
en la Escuela de la Función Judicial." -/
def puedeSerJuezDePrimerNivel (a : Constitucion.Abogado) (aproboElCurso : Bool) : Bool :=
  a.ecuatoriano && a.enGoceDerechosPoliticos && a.tituloTercerNivelDerecho && aproboElCurso

/-- Quien cumple los requisitos de la Corte Nacional y aprueba el curso cumple los del primer nivel. Sin el curso
no: diez años de ejercicio no lo reemplazan. -/
theorem corte_nacional_no_evita_el_curso (a : Constitucion.Abogado)
    (h : Constitucion.cumpleArt183 a = true) (c : Bool) : puedeSerJuezDePrimerNivel a c = c := by
  simp only [Constitucion.cumpleArt183, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩ := h
  simp [puedeSerJuezDePrimerNivel, h1, h2, h3]

/-- El Art. 183 de la Constitución no pide curso para la Corte Nacional, y el Art. 134 de este Código tampoco. -/
theorem curso_como_la_constitucion : Constitucion.debeAprobarCursoYPruebas true = false := rfl

end LeyesEcuador.CodigoFuncionJudicial
