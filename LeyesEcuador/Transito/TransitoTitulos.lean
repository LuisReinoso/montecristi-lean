import LeyesEcuador.Basico

/-!
# Títulos habilitantes del transporte (LOTTTSV, Arts. 57 a 60, 65 a 69, 72 a 76, 82.1 y 85B)

Autor: Daniel Sánchez

Qué título necesita cada clase de transporte, quién lo da y a quién. La ley no fija cuántos años dura
un título: lo deja al reglamento.
-/

namespace LeyesEcuador.Transito

/-- Las modalidades de transporte comercial del Art. 57. -/
inductive ModalidadComercial where
  | escolarEInstitucional
  | taxi
  | alternativoComunitarioRural
  | tricimoto
  | cargaPesada
  | cargaLiviana
  | mixto
  | turistico
  deriving DecidableEq, Repr

inductive Transporte where
  /-- Servicio público; dice si lo presta directamente el Estado o un GAD. -/
  | publico (prestacionDirectaEstatal : Bool)
  | comercial (m : ModalidadComercial)
  | cuentaPropiaDePersonas
  | cuentaPropiaDeBienes
  | particular
  deriving DecidableEq, Repr

inductive Ambito where
  | intracantonal
  | intraprovincial
  | interprovincial
  | internacional
  deriving DecidableEq, Repr

/-- Lo que hay que obtener antes de operar. -/
inductive Titulo where
  | contratoDeOperacion
  | permisoDeOperacion
  | autorizacion
  /-- No es un título: registro en línea sin costo. -/
  | registroEnLinea
  | ninguno
  deriving DecidableEq, Repr

/-! ## Qué título -/

/-- Art. 57: "Para operar un servicio comercial de transporte se requerirá de un permiso de operación".

Art. 58, número 1: para los bienes propios basta el registro en línea, que "no constituirá un trámite
adicional ni generará costos para el usuario".

Art. 58, número 2: "Para el transporte por cuenta propia de personas se emitirá la autorización por la
Agencia Nacional de Regulación y Control del Transporte Terrestre, Tránsito y Seguridad Vial".

Art. 58.1: el particular "satisface las necesidades propias de transporte de sus propietarios sin fines
de lucro."

Art. 72: la prestación directa "por parte del Estado o de Gobiernos Autónomos Descentralizados no
requerirá contrato de operación."

Art. 76: el contrato de operación es "para la prestación del servicio de transporte público de personas,
animales y/o bienes". -/
def tituloRequerido : Transporte → Titulo
  | .publico true => .ninguno
  | .publico false => .contratoDeOperacion
  | .comercial _ => .permisoDeOperacion
  | .cuentaPropiaDePersonas => .autorizacion
  | .cuentaPropiaDeBienes => .registroEnLinea
  | .particular => .ninguno

/-- Art. 60: el transporte fronterizo "Requerirá de un contrato o permiso de operación". Sirve cualquiera de
los dos. Art. 59: en el internacional, en cambio, "se requerirá de un contrato de operación", como en todo
transporte público. -/
def titulosParaTransporteFronterizo : List Titulo := [.contratoDeOperacion, .permisoDeOperacion]

theorem el_contrato_sirve_en_la_frontera :
    tituloRequerido (.publico false) ∈ titulosParaTransporteFronterizo := by decide

/-- Art. 72: "Son títulos habilitantes de transporte terrestre los contratos de operación, permisos de
operación y autorizaciones previstos en esta Ley." El registro en línea no está en la lista. -/
def esTituloHabilitante : Titulo → Bool
  | .contratoDeOperacion | .permisoDeOperacion | .autorizacion => true
  | .registroEnLinea | .ninguno => false

/-- Operan sin título habilitante el Estado, el particular y quien lleva sus propios bienes. -/
theorem sin_titulo_habilitante (t : Transporte) :
    esTituloHabilitante (tituloRequerido t) = false ↔
      t = .publico true ∨ t = .cuentaPropiaDeBienes ∨ t = .particular := by
  cases t with
  | publico b => cases b <;> simp [tituloRequerido, esTituloHabilitante]
  | comercial m => simp [tituloRequerido, esTituloHabilitante]
  | _ => simp [tituloRequerido, esTituloHabilitante]

/-! ## A quién se da -/

/-- Art. 76: el contrato se entrega "a una persona jurídica que cumpla los requisitos legales" y el
permiso, "a una persona jurídica, con capacidad legal, técnica y financieramente solvente."

Art. 76: "Para el caso del transporte alternativo comunitario rural excepcional, podrá otorgarse el
permiso también a personas naturales." La autorización por cuenta propia es para "una persona natural o
jurídica". -/
def personaNaturalPuede (t : Transporte) : Bool :=
  match t with
  | .publico _ => false
  | .comercial m => decide (m = .alternativoComunitarioRural)
  | .cuentaPropiaDePersonas | .cuentaPropiaDeBienes | .particular => true

/-- El dueño de un taxi no puede tener el permiso a su nombre: hace falta una operadora. -/
example : personaNaturalPuede (.comercial .taxi) = false := rfl

/-- innumerado-tras-85B-1: "Queda prohibida la contratación de servicios de transporte terrestre a personas
naturales, así como, la contratación de quienes oferten el servicio sin el título habilitante respectivo."
La prohibición cede ante quien obtuvo a su nombre el permiso de transporte alternativo comunitario rural,
que otros artículos permiten dar a personas naturales (I-2228). -/
def contratacionPermitida (m : ModalidadComercial) (esPersonaNatural tieneTitulo : Bool) : Bool :=
  tieneTitulo && (!esPersonaNatural || personaNaturalPuede (.comercial m))

/-- La única persona natural que se puede contratar es la del transporte comunitario rural con permiso. -/
theorem persona_natural_solo_comunitario_rural (m : ModalidadComercial) (t : Bool) :
    contratacionPermitida m true t = true ↔ t = true ∧ m = .alternativoComunitarioRural := by
  cases m <;> cases t <;> decide

/-! ## Quién lo da -/

inductive Autoridad where
  | agenciaNacional
  | gadMunicipalOMetropolitano
  | gadRegional
  deriving DecidableEq, Repr

/-- La jurisdicción donde se pide el título. -/
structure Lugar where
  /-- El GAD cantonal ejerce la competencia de tránsito. -/
  gadEjerceCompetencia : Bool
  /-- La provincia forma parte de una región con gobierno autónomo. -/
  enRegion : Bool
  deriving DecidableEq, Repr

/-- Art. 66: los contratos y permisos intracantonales los dan los GAD "o de la Agencia Nacional en los
cantones que no hayan asumido la competencia".

Art. 67: los contratos intraprovinciales son de los GAD regionales "o de la Agencia Nacional, en aquellas
provincias que no formaren parte de una región". El Art. 74 vigente da ese ámbito a la Agencia sin
distinguir, y el Art. 72 le da las rutas de dos o más cantones. Se mantiene la regla especial del Art. 67
(I-2212).

Art. 68: los contratos interprovinciales y, según el Art. 69, los internacionales son "atribución de la
Agencia Nacional de Regulación y Control del Transporte Terrestre, Tránsito y Seguridad Vial".

Art. 74: son de la Agencia los contratos "en los ámbitos interprovincial, intraprovincial e
internacional" y los permisos "de transporte comercial, para todos los ámbitos, a excepción de
intracantonal".

Art. 75: en lo intracantonal el permiso comercial es del GAD, "a excepción de la modalidad de transporte
escolar e institucional, cuya emisión recae en la Agencia Nacional". Donde el GAD no ejerza la
competencia, otorga la Agencia. -/
def otorgante (t : Transporte) (a : Ambito) (l : Lugar) : Option Autoridad :=
  if !esTituloHabilitante (tituloRequerido t) then none
  else match t, a with
    | .cuentaPropiaDePersonas, _ => some .agenciaNacional
    | .comercial .escolarEInstitucional, _ => some .agenciaNacional
    | _, .intracantonal =>
      some (if l.gadEjerceCompetencia then .gadMunicipalOMetropolitano else .agenciaNacional)
    | .publico _, .intraprovincial => some (if l.enRegion then .gadRegional else .agenciaNacional)
    | _, _ => some .agenciaNacional

/-- El municipio solo decide dentro del cantón, y nunca sobre el transporte escolar. -/
theorem municipio_solo_en_el_canton (t : Transporte) (a : Ambito) (l : Lugar)
    (h : otorgante t a l = some .gadMunicipalOMetropolitano) :
    a = .intracantonal ∧ l.gadEjerceCompetencia = true ∧
      t ≠ .comercial .escolarEInstitucional := by
  rcases l with ⟨g, r⟩
  cases t with
  | publico b => cases b <;> cases a <;> cases g <;> cases r <;> revert h <;> decide
  | comercial m => cases m <;> cases a <;> cases g <;> cases r <;> revert h <;> decide
  | _ => cases a <;> cases g <;> cases r <;> revert h <;> decide

/-- Fuera de una región, los Arts. 67 y 74 coinciden: todo lo que sale del cantón es de la Agencia. -/
theorem fuera_del_canton_la_agencia (t : Transporte) (a : Ambito) (l : Lugar) (ha : a ≠ .intracantonal)
    (hr : l.enRegion = false) (ht : esTituloHabilitante (tituloRequerido t) = true) :
    otorgante t a l = some .agenciaNacional := by
  rcases l with ⟨g, r⟩
  simp only at hr
  subst hr
  cases t with
  | publico b => cases b <;> cases a <;> simp_all [otorgante, tituloRequerido, esTituloHabilitante]
  | comercial m =>
    cases m <;> cases a <;> simp_all [otorgante, tituloRequerido, esTituloHabilitante]
  | _ => cases a <;> simp_all [otorgante, tituloRequerido, esTituloHabilitante]

/-- Art. 72: si las rutas exigen "circular por dos o más circunscripciones cantonales", el título lo da la
Agencia. El ámbito deja de ser intracantonal. -/
def ambitoPorCantones (cantones : Nat) (mismaProvincia : Bool) : Ambito :=
  if cantones ≤ 1 then .intracantonal else if mismaProvincia then .intraprovincial else .interprovincial

theorem dos_cantones_van_a_la_agencia (m : ModalidadComercial) (n : Nat) (p : Bool) (l : Lugar)
    (h : 2 ≤ n) : otorgante (.comercial m) (ambitoPorCantones n p) l = some .agenciaNacional := by
  have h1 : ¬ n ≤ 1 := by omega
  cases p <;> cases m <;> simp [ambitoPorCantones, h1, otorgante, tituloRequerido, esTituloHabilitante]

/-! ## Condiciones -/

/-- Art. 73: los títulos responden "a estudios técnicos aprobados por las autoridades competentes, que
justifiquen la necesidad de su otorgamiento". En la carga pesada esos estudios "no condicionarán el
otorgamiento del título habilitante."

Art. 57: la carga pesada "no estará sujeto al establecimiento, autorización o asignación de rutas ni
frecuencias."

Art. 57.1: la póliza de responsabilidad civil y de accidentes personales es "requisito indispensable para
la obtención, renovación y validez de los documentos habilitantes". La necesitan las operadoras de
servicio público y comercial. -/
def tituloProcede (t : Transporte) (estudioDeNecesidadFavorable polizaVigente cumpleLoDemas : Bool) :
    Bool :=
  cumpleLoDemas &&
    match t with
    | .publico _ => estudioDeNecesidadFavorable && polizaVigente
    | .comercial m => (estudioDeNecesidadFavorable || decide (m = .cargaPesada)) && polizaVigente
    | _ => true

/-- La carga pesada es la única operadora que entra al mercado sin que un estudio justifique la necesidad,
pero ninguna opera sin póliza. -/
theorem solo_carga_pesada_sin_estudio (m : ModalidadComercial) (p : Bool) :
    tituloProcede (.comercial m) false p true = true ↔ m = .cargaPesada ∧ p = true := by
  cases m <;> cases p <;> decide

/-- Art. 65: el servicio puerta a puerta es complementario del transporte "interprovincial e
intraprovincial de pasajeros", y sus unidades "deberán corresponder a vehículos eléctricos, incluidos los
de propulsión eléctrica o híbrida." -/
def puertaAPuerta (a : Ambito) (autorizadoPorLaAgencia electricoOHibrido : Bool) : Bool :=
  (decide (a = .interprovincial) || decide (a = .intraprovincial)) && autorizadoPorLaAgencia &&
    electricoOHibrido

/-- Art. 82.1: son infracciones por cuenta propia, entre otras, "Prestar servicio público o comercial" y
"Ejecutar el titular actividades diferentes a las contenidas en la Autorización". La medida del Art. 84A
recae sobre la habilitación "constante en la autorización". -/
def medidaPorCuentaPropiaAplicable (t : Transporte) : Bool := decide (tituloRequerido t = .autorizacion)

/-- Desde la reforma de 2026 los bienes propios solo se registran en línea: no hay autorización que
suspender ni revocar, y la medida alcanza solo al transporte de personas (I-2229). -/
theorem bienes_propios_sin_medida :
    medidaPorCuentaPropiaAplicable .cuentaPropiaDeBienes = false ∧
      medidaPorCuentaPropiaAplicable .cuentaPropiaDePersonas = true := by decide

/-- Art. 85B: las entidades públicas "podrán optar por el arrendamiento de vehículos por cuenta propia
solo en caso de no existir oferta local o nacional." Basta una de las dos ofertas para impedirlo
(I-2213). -/
def puedeArrendarCuentaPropia (ofertaLocal ofertaNacional : Bool) : Bool :=
  !ofertaLocal && !ofertaNacional

/-- innumerado-tras-86-1: "Las cooperativas de transporte terrestre público y los Gobiernos Autónomos
Descentralizados cantonales con población mayor a 200 mil habitantes contarán, adicionalmente, con un
sistema de cobro de pasajes que utilice medios de pago electrónicos." La población se aplica solo a los
GAD (I-2214). -/
def cobroElectronicoObligatorio (esCooperativaDeTransportePublico : Bool) (habitantes : Nat) : Bool :=
  esCooperativaDeTransportePublico || decide (200000 < habitantes)

end LeyesEcuador.Transito
