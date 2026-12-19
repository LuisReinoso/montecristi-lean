import LeyesEcuador.CodigoDemocracia.RecursosYQuejas

/-!
# Aportes prohibidos, cuenta electoral, debates y trámite contencioso electoral (Código de la Democracia)

Autor: Daniel Sánchez

Reglas con plazo, monto o requisito comprobable de los Arts. 72, 202.2, 219,
225, 237, 238, 240 a 242, 249 a 251, 259.1, 269.3, 340 y 360.

Los plazos se reciben ya contados en días desde el hecho que los abre (I-1006).
Los montos van en centavos.
-/

namespace LeyesEcuador.CodigoDemocracia

/-! ## Art. 72: instancias ante el Tribunal Contencioso Electoral -/

/-- Art. 72: en el recurso subjetivo contencioso electoral, "excepto en los
casos previstos en los numerales 12, 13 y 15 del artículo 269 de la presente Ley
y el recurso excepcional de revisión, habrá una sola instancia ante el pleno".
Número de instancias según el numeral del Art. 269 que se invoca. -/
def instanciasDelRecursoSubjetivo (numeralArt269 : Nat) : Nat :=
  if numeralArt269 = 12 ∨ numeralArt269 = 13 ∨ numeralArt269 = 15 then 2 else 1

example : instanciasDelRecursoSubjetivo 13 = 2 ∧ instanciasDelRecursoSubjetivo 1 = 1 := by decide

/-! ## Art. 202.2: debates obligatorios -/

/-- Dignidad para la que se organiza un debate. -/
inductive DignidadDebate where
  | presidencia
  | prefecturaOAlcaldia
  | otra
  deriving Repr, DecidableEq

/-- Art. 202.2: "En las elecciones presidenciales el Consejo Nacional Electoral
realizará un debate obligatorio en primera y segunda vuelta." Para prefectos y
alcaldes, las juntas "organizará debates obligatorios en aquellas
jurisdicciones que cuenten con más de cien mil electores." -/
def debateObligatorio (d : DignidadDebate) (electores : Nat) : Bool :=
  match d with
  | .presidencia => true
  | .prefecturaOAlcaldia => 100000 < electores
  | .otra => false

example : debateObligatorio .prefecturaOAlcaldia 100000 = false := by decide
example : debateObligatorio .prefecturaOAlcaldia 100001 = true := by decide

/-! ## Arts. 219 y 360: aportes prohibidos -/

/-- Origen de un aporte. -/
structure OrigenDelAporte where
  ilicito : Bool
  /-- Persona natural con contrato con el Estado para obra pública, servicios
  públicos o explotación de recursos naturales. -/
  contratistaDelEstado : Bool
  /-- Persona natural con litigios con el Estado por contratos de obras o
  servicios públicos. -/
  litigioConElEstado : Bool
  personaJuridicaPrivada : Bool
  /-- Empresa estatal, concesionario, congregación religiosa o empresa,
  institución o Estado extranjeros (Art. 360). -/
  otroOrigenDelArt360 : Bool
  deriving Repr, DecidableEq

/-- Art. 219: se prohíbe recibir aportes "de origen ilícito", de contratistas
del Estado y de personas "que mantengan litigios judiciales directos o
indirectos con el Estado por contratos de obras o servicios públicos"; "Las
personas jurídicas de derecho privado con capitales nacionales, extranjeros o
mixtos no podrán brindar aportes a las campañas electorales". -/
def aporteDeCampanaProhibido (o : OrigenDelAporte) : Bool :=
  o.ilicito || o.contratistaDelEstado || o.litigioConElEstado || o.personaJuridicaPrivada

/-- Art. 360: las organizaciones no pueden recibir aportes de empresas
estatales, concesionarios, "congregaciones religiosas de cualquier
denominación", contratistas del Estado o extranjeros. "Adicionalmente, se
aplicarán las prohibiciones establecidas para receptar aportes para el
desarrollo de campañas electorales, señaladas en el artículo 219". -/
def aporteOrdinarioProhibido (o : OrigenDelAporte) : Bool :=
  o.otroOrigenDelArt360 || aporteDeCampanaProhibido o

/-- Lo que el Art. 219 prohíbe en campaña lo prohíbe también el Art. 360 fuera
de ella. -/
theorem art360_incluye_art219 (o : OrigenDelAporte) (h : aporteDeCampanaProhibido o = true) :
    aporteOrdinarioProhibido o = true := by
  simp [aporteOrdinarioProhibido, h]

/-- Art. 360: "Se prohíbe a las organizaciones políticas recibir dinero en
calidad de préstamos de personas naturales o jurídicas nacionales o extranjeras
para el funcionamiento ordinario de su gestión anual." -/
def prestamoParaGestionOrdinariaPermitido : Bool := false

/-! ## Art. 225: cuenta bancaria única electoral -/

/-- Art. 225: "Todos los pagos o egresos superiores a cien dólares deberán
hacerse mediante transferencias bancarias o cheques girados exclusivamente
contra estas cuentas". "Los egresos de hasta cien dólares podrán realizarse en
efectivo". -/
def egresoEnEfectivoPermitido (monto : Centavos) : Bool := monto ≤ usd 100

/-- Art. 225: las cuentas "se cancelarán dentro de un plazo perentorio de
treinta días posteriores a la fecha de culminación de la campaña electoral". -/
def cuentaCanceladaATiempo (diasDesdeElFinDeCampana : Nat) : Bool := diasDesdeElFinDeCampana ≤ 30

/-! ## Arts. 237 a 242: reclamos en sede administrativa -/

/-- Art. 237: las reclamaciones presentadas fuera del período de elecciones
"tendrán un plazo máximo de treinta días para su resolución." En período
electoral rigen los plazos de cada trámite. -/
def reclamacionFueraDePeriodoATiempo (dias : Nat) : Bool := dias ≤ 30

/-- Art. 238: las impugnaciones a la adjudicación se presentan "en un plazo
máximo de dos días" y se resuelven "en el plazo de tres días". Son los mismos
plazos de los Arts. 239 y 243 (`reclamoATiempo`, `impugnacionResueltaATiempo`). -/
def impugnacionAdjudicacionATiempo (dias : Nat) : Bool := dias ≤ 2

def impugnacionAdjudicacionResuelta (dias : Nat) : Bool := dias ≤ 3

theorem art238_como_art243 (d : Nat) :
    impugnacionAdjudicacionATiempo d = reclamoATiempo d ∧
      impugnacionAdjudicacionResuelta d = impugnacionResueltaATiempo d := ⟨rfl, rfl⟩

/-- Art. 240: la reclamación sobre el registro electoral se propone "dentro del
plazo de quince días contados a partir de la fecha de publicación del registro
electoral. El Consejo Nacional Electoral tendrá el plazo de dos días para
resolver." -/
def reclamoRegistroATiempo (dias : Nat) : Bool := dias ≤ 15

def reclamoRegistroResuelto (dias : Nat) : Bool := dias ≤ 2

/-- Lo que pide una petición de corrección. -/
inductive PeticionDeCorreccion where
  | ampliacion
  | reforma
  | aclaracion
  | revocatoria
  | sinEspecificar
  deriving Repr, DecidableEq

/-- Art. 241: "La petición no será admisible cuando en ella no se especifique si
se solicita la ampliación, la reforma, la aclaración o la revocatoria." "De las
resoluciones sobre las objeciones en la etapa de inscripción de candidaturas y
de los resultados numéricos provisionales, no cabe solicitud de corrección." -/
def correccionAdmisible (p : PeticionDeCorreccion) (sobreObjecionDeInscripcionOResultadoProvisional :
    Bool) : Bool :=
  p != .sinEspecificar && !sobreObjecionDeInscripcionOResultadoProvisional

/-- Art. 241: la instancia "se pronunciará en el plazo de tres días desde que se
ingresa la solicitud." -/
def correccionResueltaATiempo (dias : Nat) : Bool := dias ≤ 3

/-- Art. 242: "Las objeciones sobre los resultados numéricos podrán ser
presentadas dentro del plazo de dos días desde su notificación a las
organizaciones políticas. Estas objeciones serán resueltas dentro del plazo de
tres días." La objeción se acepta motivada y con sus pruebas. -/
def objecionNumericaAdmitida (dias : Nat) (motivadaYConPruebas : Bool) : Bool :=
  dias ≤ 2 && motivadaYConPruebas

def objecionNumericaResuelta (dias : Nat) : Bool := dias ≤ 3

theorem art242_como_art239 (d : Nat) :
    objecionNumericaAdmitida d true = reclamoATiempo d := by
  simp [objecionNumericaAdmitida, reclamoATiempo]

/-! ## Arts. 249 a 251 y 259.1: audiencias y diligencias -/

/-- Proceso ante el Tribunal Contencioso Electoral. -/
inductive ProcesoContencioso where
  | accionDeQueja
  | infraccionElectoral
  | recursoSubjetivoInternoOGasto
  | otro
  deriving Repr, DecidableEq

/-- Art. 249: "Se realizará una audiencia oral única de prueba y alegatos" en la
acción de queja, las infracciones electorales y el recurso subjetivo por
asuntos internos de las organizaciones o del gasto electoral. -/
def audienciaOralUnica (p : ProcesoContencioso) : Bool := p != .otro

/-- Art. 250: la apertura de paquetes "se realizará en un plazo no menor de
ocho días ni mayor de doce días desde la fecha del auto que la dispone." -/
def aperturaDePaquetesEnPlazo (dias : Nat) : Bool := 8 ≤ dias && dias ≤ 12

/-- Art. 259.1: la verificación de firmas "se realizará en un plazo no menor de
tres días ni mayor de ocho contados desde la fecha del auto que la dispone." -/
def verificacionDeFirmasEnPlazo (dias : Nat) : Bool := 3 ≤ dias && dias ≤ 8

/-- Las dos ventanas comparten solo el octavo día. -/
theorem ventanas_comparten_el_octavo (d : Nat) :
    (aperturaDePaquetesEnPlazo d && verificacionDeFirmasEnPlazo d) = (d == 8) := by
  simp only [aperturaDePaquetesEnPlazo, verificacionDeFirmasEnPlazo]
  by_cases h : d = 8
  · subst h; decide
  · have : (d == 8) = false := by simp [h]
    rw [this]
    by_cases h1 : 8 ≤ d <;> by_cases h2 : d ≤ 12 <;> by_cases h3 : 3 ≤ d <;>
      by_cases h4 : d ≤ 8 <;> simp_all <;> omega

/-- Qué pasa con la audiencia según quién falta. -/
inductive EfectoDeLaInasistencia where
  | rebeldia
  | abandono
  | normal
  deriving Repr, DecidableEq

/-- Art. 251: si el accionado notificado "no compareciere en el día y hora
señalados y no justificare su inasistencia, la audiencia se llevará a cabo en
rebeldía." "La ausencia del legitimado activo a la audiencia se entenderá como
abandono". -/
def efectoDeLaInasistencia (asisteElActivo asisteElAccionado justifica : Bool) :
    EfectoDeLaInasistencia :=
  if !asisteElActivo then .abandono
  else if !asisteElAccionado && !justifica then .rebeldia
  else .normal

/-! ## Art. 269.3: recurso por resultados numéricos -/

/-- Art. 269.3: sobre resultados numéricos solo cabe el recurso subjetivo
"cuando los resultados consignados en las actas de escrutinio emanadas de los
órganos electorales competentes contengan errores aritméticos, que generen
perjuicio a las organizaciones políticas y candidatos." -/
def recursoPorResultadosNumericos (errorAritmetico perjuicio : Bool) : Bool :=
  errorAritmetico && perjuicio

/-! ## Art. 340: afiliación prohibida -/

/-- Art. 340: no pueden afiliarse "Durante el ejercicio de sus funciones" los
miembros de la fuerza pública, jueces, consejeros electorales y del Consejo de
Participación, y fiscales; quien estaba afiliado "deberán desafiliarse previo al
ejercicio del cargo." -/
def puedeEjercerElCargo (cargoDelArt340 afiliadoAlPosesionarse : Bool) : Bool :=
  !(cargoDelArt340 && afiliadoAlPosesionarse)

end LeyesEcuador.CodigoDemocracia
