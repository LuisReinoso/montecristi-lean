import LeyesEcuador.Constitucion.Asamblea

/-!
# Organización territorial (Constitución, Arts. 243 a 256 y 269)

Autor: Daniel Sánchez

Cuándo pueden formarse mancomunidades y regiones autónomas, cuánto duran los
consejos regionales, y quién preside los consejos provinciales y los concejos
cantonales con voto dirimente.
-/

namespace LeyesEcuador.Constitucion

/-- Art. 243: "Dos o más regiones, provincias, cantones o parroquias contiguas
podrán agruparse y formar mancomunidades". -/
def puedeMancomunarse (unidadesContiguas : Nat) : Bool := 2 ≤ unidadesContiguas

example : puedeMancomunarse 1 = false := by decide
example : puedeMancomunarse 2 = true := by decide

/-- Art. 244: "Dos o más provincias con continuidad territorial, superficie regional
mayor a veinte mil kilómetros cuadrados y un número de habitantes que en conjunto
sea superior al cinco por ciento de la población nacional, formarán regiones
autónomas de acuerdo con la ley." La superficie es estrictamente mayor, y el
cinco por ciento es estrictamente menor que la población de la región. -/
def puedeFormarRegion (provincias superficieKm2 habitantes poblacionNacional : Nat)
    (continuidad : Bool) : Bool :=
  2 ≤ provincias && continuidad && 20000 < superficieKm2
    && poblacionNacional < 20 * habitantes

theorem una_provincia_no_forma_region (s h n : Nat) (c : Bool) :
    puedeFormarRegion 1 s h n c = false := by
  simp [puedeFormarRegion]

example : puedeFormarRegion 2 20000 800001 16000000 true = false := by decide
example : puedeFormarRegion 2 20001 800001 16000000 true = true := by decide
example : puedeFormarRegion 2 20001 800000 16000000 true = false := by decide

/-- Art. 251: los consejeros regionales se eligen "por un período de cuatro años". -/
def aniosConsejoRegional : Nat := 4

/-- Art. 252: "La prefecta o prefecto será la máxima autoridad administrativa, que
presidirá el Consejo con voto dirimente". Art. 253: "y lo presidirá con voto
dirimente". Art. 251: el gobernador regional "lo presidirá y tendrá voto dirimente".
El voto dirimente solo se usa en los empates. -/
def resuelveConDirimente (votosSi votosNo : Nat) (votoDeQuienPreside : Bool) : Bool :=
  if votosSi = votosNo then votoDeQuienPreside else decide (votosNo < votosSi)

/-- En un empate decide quien preside. -/
theorem empate_decide_quien_preside (votos : Nat) (voto : Bool) :
    resuelveConDirimente votos votos voto = voto := by
  simp [resuelveConDirimente]

example : resuelveConDirimente 4 4 true = true := by decide
example : resuelveConDirimente 4 4 false = false := by decide
example : resuelveConDirimente 5 4 false = true := by decide

/-- Art. 247: "El cantón o conjunto de cantones contiguos en los que existan
conurbaciones, con un número de habitantes mayor al siete por ciento de la
población nacional podrán constituir un distrito metropolitano". -/
def puedeFormarDistritoMetropolitano (habitantes poblacionNacional : Nat)
    (contiguosConConurbacion : Bool) : Bool :=
  contiguosConConurbacion && 100 * habitantes > 7 * poblacionNacional

example : puedeFormarDistritoMetropolitano 700000 10000000 true = false := by decide
example : puedeFormarDistritoMetropolitano 700001 10000000 true = true := by decide
example : puedeFormarDistritoMetropolitano 700001 10000000 false = false := by decide

/-- Art. 249: los cantones con territorio "dentro de una franja fronteriza de
cuarenta kilómetros" reciben "atención preferencial". Basta que parte del
territorio esté dentro de la franja. -/
def atencionPreferencialFrontera (distanciaMinimaAFronteraKm : Nat) : Bool :=
  distanciaMinimaAFronteraKm ≤ 40

example : atencionPreferencialFrontera 40 = true := by decide
example : atencionPreferencialFrontera 41 = false := by decide

/-- Art. 254: "La alcaldesa o alcalde metropolitano será su máxima autoridad
administrativa y presidirá el concejo con voto dirimente". El voto dirimente
solo decide empates, como en el Art. 252. -/
example : resuelveConDirimente 3 3 true = true := by decide

/-- Art. 255: "cuyo vocal más votado la presidirá". Solo el de más votos preside
la junta; un empate no lo define el texto (I-43). -/
def presideLaJunta (votosVocal votosOtroVocal : Nat) : Bool :=
  decide (votosOtroVocal < votosVocal)

example : presideLaJunta 120 100 = true := by decide
example : presideLaJunta 100 120 = false := by decide

/-- Art. 256: "Quienes ejerzan la gobernación territorial y las alcaldías
metropolitanas, serán miembros de un gabinete territorial de consulta". -/
def esMiembroGabineteTerritorial (gobernacion alcaldiaMetropolitana : Bool) : Bool :=
  gobernacion || alcaldiaMetropolitana

example : esMiembroGabineteTerritorial false false = false := by decide
example : esMiembroGabineteTerritorial true false = true := by decide

/-! ## Arts. 245 y 269: iniciativa de regiones y organismo técnico de competencias -/

/-- Art. 245: la Asamblea aprueba el proyecto de ley de regionalización "en un plazo máximo
de ciento veinte días"; en caso de no pronunciarse "se considerará aprobado". -/
def plazoAsambleaRegion : Nat := 120

/-- Art. 245: para negar o archivar el proyecto, la Asamblea "requerirá de los votos de las
dos terceras partes de sus integrantes". -/
def puedeNegarProyectoRegion (votos miembros : Nat) : Bool := alMenos 2 3 votos miembros

/-- Art. 245: el proyecto queda aprobado si pasan 120 días sin que la Asamblea decida. -/
def aprobadoPorSilencio (dias : Nat) (huboDecision : Bool) : Bool :=
  !huboDecision && decide (plazoAsambleaRegion < dias)

/-- Mientras la Asamblea no decida dentro de los 120 días, el silencio no aprueba nada. -/
theorem sin_silencio_antes_de_120_dias (dias : Nat) (h : dias ≤ 120) (hv : Bool) :
    aprobadoPorSilencio dias hv = false := by
  unfold aprobadoPorSilencio plazoAsambleaRegion
  cases hv <;> simp <;> omega

example : puedeNegarProyectoRegion 101 151 = true := by decide
example : puedeNegarProyectoRegion 100 151 = false := by decide

/-- Art. 245: "Si la consulta fuera aprobada por la mayoría absoluta de los votos válidamente
emitidos en cada provincia". -/
def consultaAprobadaEnProvincia (votosSi votosValidos : Nat) : Bool :=
  mayoriaAbsoluta votosSi votosValidos

example : consultaAprobadaEnProvincia 51 100 = true := by decide
example : consultaAprobadaEnProvincia 50 100 = false := by decide

/-- Art. 269, numeral 4: se asignan a los gobiernos autónomos las competencias residuales,
"excepto aquellas que por su naturaleza no sean susceptibles de transferencia". -/
def asignaResidualAGAD (noTransferible : Bool) : Bool := !noTransferible

theorem no_transferible_no_se_asigna : asignaResidualAGAD true = false := rfl

/-! ## Art. 257: circunscripciones territoriales indígenas o afroecuatorianas -/

/-- Art. 257: un territorio adopta el régimen "luego de una consulta aprobada por al menos las
dos terceras partes de los votos válidos". -/
def aprobaRegimenIndigena (votosSi votosValidos : Nat) : Bool := alMenos 2 3 votosSi votosValidos

example : aprobaRegimenIndigena 67 100 = true := by decide
example : aprobaRegimenIndigena 66 100 = false := by decide

/-! ## Art. 238: gobiernos autónomos descentralizados -/

inductive EntidadTerritorial where
  | juntaParroquialRural
  | concejoMunicipal
  | concejoMetropolitano
  | consejoProvincial
  | consejoRegional
  | gobiernoCentral
  deriving Repr, DecidableEq

/-- Art. 238: "Constituyen gobiernos autónomos descentralizados las juntas parroquiales rurales, los
concejos municipales, los concejos metropolitanos, los consejos provinciales y los consejos regionales". -/
def esGAD : EntidadTerritorial → Bool
  | .gobiernoCentral => false
  | _ => true

theorem gobierno_central_no_es_gad : esGAD .gobiernoCentral = false := rfl

/-- Art. 238: "En ningún caso el ejercicio de la autonomía permitirá la secesión del territorio nacional". -/
def permiteSecesion (_ejercicioDeLaAutonomia : Bool) : Bool := false
theorem autonomia_no_permite_secesion (autonomia : Bool) : permiteSecesion autonomia = false := rfl

/-! ## Arts. 258 y 273: Galápagos y transferencia de competencias -/

/-- Art. 258: "Su administración estará a cargo de un Consejo de Gobierno presidido por el representante
de la Presidencia de la República". -/
def presidePorRepresentantePresidencial (representanteDeLaPresidencia : Bool) : Bool :=
  representanteDeLaPresidencia

theorem galapagos_presidido_por_presidencia : presidePorRepresentantePresidencial true = true := rfl

/-- Art. 273: "No habrá transferencia de competencias sin la transferencia de recursos suficientes, salvo
expresa aceptación de la entidad que asuma las competencias". -/
def puedeTransferirCompetencia (recursosSuficientes aceptacionExpresa : Bool) : Bool :=
  recursosSuficientes || aceptacionExpresa

theorem sin_recursos_ni_aceptacion_no_hay_transferencia :
    puedeTransferirCompetencia false false = false := rfl

/-- Art. 273: el organismo técnico "se integrará en partes iguales por delegados del Ejecutivo y de cada
uno de los gobiernos autónomos descentralizados". -/
def delegadosEnPartesIguales (delegadosEjecutivo delegadosGAD : Nat) : Bool := delegadosEjecutivo == delegadosGAD

example : delegadosEnPartesIguales 3 3 = true := by decide

/-! ## Arts. 240 y 246: facultades de los gobiernos autónomos y estatuto regional -/

/-- Qué clase de normas puede dictar un gobierno autónomo. -/
inductive FacultadNormativa where
  | legislativa
  | reglamentaria
  | ninguna
  deriving Repr, DecidableEq

/-- Art. 240: los gobiernos autónomos "de las regiones, distritos metropolitanos, provincias y
cantones tendrán facultades legislativas en el ámbito de sus competencias y jurisdicciones
territoriales. Las juntas parroquiales rurales tendrán facultades reglamentarias." -/
def facultadNormativa : EntidadTerritorial → FacultadNormativa
  | .juntaParroquialRural => .reglamentaria
  | .gobiernoCentral => .ninguna
  | _ => .legislativa

/-- Art. 240: "Todos los gobiernos autónomos descentralizados ejercerán facultades ejecutivas en
el ámbito de sus competencias y jurisdicciones territoriales." -/
def tieneFacultadEjecutiva (e : EntidadTerritorial) : Bool := esGAD e

/-- Todo gobierno autónomo tiene alguna facultad normativa, y las juntas parroquiales son las
únicas que no legislan. -/
theorem gad_con_facultad_normativa (e : EntidadTerritorial) (h : esGAD e = true) :
    facultadNormativa e ≠ .ninguna ∧
      (facultadNormativa e = .reglamentaria ↔ e = .juntaParroquialRural) := by
  cases e <;> simp_all [esGAD, facultadNormativa]

/-- Art. 246: "Las reformas al estatuto se realizarán con sujeción al proceso en él establecido y
requerirán de dictamen favorable de la Corte Constitucional." -/
def reformaDeEstatutoValida (sigueSuProceso dictamenFavorableDeLaCorte : Bool) : Bool :=
  sigueSuProceso && dictamenFavorableDeLaCorte

theorem reforma_sin_dictamen : reformaDeEstatutoValida true false = false := rfl

/-! ## Arts. 389 y 390: gestión de riesgos -/

/-- Art. 389, numeral 3: el sistema debe "Asegurar que todas las instituciones públicas y
privadas incorporen obligatoriamente, y en forma transversal, la gestión de riesgo en su
planificación y gestión". -/
def debeIncorporarGestionDeRiesgo (_institucionPublica : Bool) : Bool := true

theorem privada_tambien_incorpora (publica : Bool) : debeIncorporarGestionDeRiesgo publica = true := rfl

/-- Art. 390: los riesgos se gestionan por "descentralización subsidiaria". "Cuando sus
capacidades para la gestión del riesgo sean insuficientes, las instancias de mayor ámbito
territorial y mayor capacidad técnica y financiera brindarán el apoyo necesario con respeto a su
autoridad en el territorio y sin relevarlos de su responsabilidad." -/
structure GestionDeRiesgo where
  responsableDirectoEsLaInstitucionLocal : Bool
  recibeApoyoDeNivelSuperior : Bool
  deriving Repr, DecidableEq

def gestionSubsidiaria (capacidadSuficiente : Bool) : GestionDeRiesgo :=
  { responsableDirectoEsLaInstitucionLocal := true
    recibeApoyoDeNivelSuperior := !capacidadSuficiente }

/-- El apoyo del nivel superior no traslada la responsabilidad: la institución local sigue
siendo la responsable directa, tenga o no capacidad. -/
theorem apoyo_sin_relevar (c : Bool) :
    (gestionSubsidiaria c).responsableDirectoEsLaInstitucionLocal = true := rfl

theorem apoyo_solo_si_falta_capacidad : (gestionSubsidiaria true).recibeApoyoDeNivelSuperior = false :=
  rfl

end LeyesEcuador.Constitucion
