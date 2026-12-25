import LeyesEcuador.CodigoMonetario.ComfPrudencia
import LeyesEcuador.CodigoMonetario.ComfSanciones
import LeyesEcuador.CodigoMonetario.ComfEntidades

/-!
# Prohibiciones e impedimentos (Código Orgánico Monetario y Financiero, Arts. 254 a 258, 385, 424, 432, 438, 440, 457 y 475)

Autor: Daniel Sánchez

Quién puede hacer actividad financiera, qué tienen prohibido las entidades de cada
sector y con qué gravedad se sanciona, desde qué participación un accionista choca
con la prohibición de tener empresas ajenas, y quién no puede dirigir una entidad
financiera.

Las participaciones van en puntos básicos (1 % = 100) y los montos en centavos.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Art. 254: actividad reservada -/

/-- Art. 254: a quien no es del sistema financiero se le prohíbe "captar recursos de
terceros o realizar, en forma habitual, las actividades financieras definidas en el
Artículo 143 de este Código", y también "hacer publicidad o uso de avisos" que sugieran
que su negocio es financiero. Captar no necesita ser habitual. -/
def violaLaReservaFinanciera (esDelSistema capta haceActividadFinanciera habitual
    sugiereSerFinanciero : Bool) : Bool :=
  !esDelSistema && (capta || (haceActividadFinanciera && habitual) || sugiereSerFinanciero)

/-- Una sola captación basta; un solo préstamo, no. -/
example : violaLaReservaFinanciera false true false false false = true ∧
    violaLaReservaFinanciera false false true false false = false := by decide

/-! ## Art. 255: prohibiciones generales y su gravedad -/

/-- Gravedad de violar cada numeral del Art. 255. Art. 261, numeral 1: son muy graves
las del "artículo 255 numerales 1, 2, 3, 4, 5, 6, 7, 8 y 9". Art. 262, numeral 1: son
graves las de los "numerales 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20 y 21". El
numeral 22 (afectar "los derechos de los usuarios y/o clientes", Art. 255) es grave por
el Art. 262, numeral 2: "No observar las disposiciones relacionadas con los derechos de
los usuarios financieros". -/
def gravedad255 (numeral : Nat) : Option Gravedad :=
  if 1 ≤ numeral && numeral ≤ 9 then some .muyGrave
  else if 10 ≤ numeral && numeral ≤ 22 then some .grave
  else none

/-- Los veintidós numerales tienen gravedad: nueve muy graves y trece graves. -/
theorem numerales_255 :
    ((List.range 30).filter (gravedad255 · == some .muyGrave)).length = 9 ∧
      ((List.range 30).filter (gravedad255 · == some .grave)).length = 13 := by decide

/-- Art. 255: "Las entidades no financieras que otorguen crédito por sobre los límites
establecidos por la Junta están sujetas a las prohibiciones determinadas en los
numerales 9, 11, 12, 14, 15, 16, y 18 de este artículo." -/
def numeral255AplicaANoFinancieras (n : Nat) : Bool := [9, 11, 12, 14, 15, 16, 18].contains n

/-- De las siete, solo la del numeral 9 (créditos sobre los límites) es muy grave. -/
theorem no_financieras_una_muy_grave :
    (List.range 30).filter (fun n => numeral255AplicaANoFinancieras n &&
      gravedad255 n == some .muyGrave) = [9] := by decide

/-! ## Arts. 385, 424, 432, 438, 457 y 475: prohibiciones de cada sector -/

/-- Art. 385: "La inobservancia de las prohibiciones señaladas en los numerales 1, 2 y 3
serán sancionadas como infracciones muy graves y la inobservancia del numeral 4 será
sancionada como infracción grave." El numeral 5 remite a otros artículos. -/
def gravedad385 (numeral : Nat) : Option Gravedad :=
  match numeral with
  | 1 | 2 | 3 => some .muyGrave
  | 4 => some .grave
  | _ => none

/-- Art. 385, numeral 3: las públicas no pueden "Condonar deudas". No viola la
prohibición la condonación que permiten los Arts. 207.1 y 207.2 (I-1442). -/
def condonacionProhibida (permitida207_1 permitida207_2 : Bool) : Bool :=
  !permitida207_1 && !permitida207_2

/-- Condonar un crédito de categoría B es una infracción muy grave. -/
example : condonacionProhibida (condonable true true .b (usd 100)) false = true ∧
    gravedad385 3 = some .muyGrave := by decide

/-- Art. 424: para las privadas, "Las prohibiciones señaladas en los numerales 1, 2 y 3
serán sancionadas como infracciones muy graves y la determinada en el numeral 4 será
sancionada como infracción grave". -/
def gravedad424 (numeral : Nat) : Option Gravedad :=
  match numeral with
  | 1 | 2 | 3 => some .muyGrave
  | 4 => some .grave
  | _ => none

/-- Gravedad de violar el Art. 255 según el sector. Art. 424, numeral 3: una privada
tiene prohibido "Lo determinado en el artículo 255", y eso se sanciona como muy grave.
Con el mismo hecho en las dos listas rige la más grave (Art. 265, I-1443). -/
def gravedad255Segun (s : SectorFinanciero) (numeral : Nat) : Option Gravedad :=
  match gravedad255 numeral, s with
  | some _, .privado => gravedad424 3
  | g, _ => g

/-- Cobrar intereses sobre el máximo (numeral 11) es grave en una cooperativa y muy
grave en un banco. -/
example : gravedad255Segun .popularYSolidario 11 = some .grave ∧
    gravedad255Segun .privado 11 = some .muyGrave := by decide

/-- La lectura del Art. 424 nunca baja la gravedad de los Arts. 261 y 262. -/
theorem privado_no_baja_gravedad {n : Nat} {g : Gravedad} (h : gravedad255 n = some g) :
    ∃ g', gravedad255Segun .privado n = some g' ∧ g.rango ≤ g'.rango := by
  refine ⟨.muyGrave, by simp [gravedad255Segun, h, gravedad424], ?_⟩
  cases g <;> decide

/-- Art. 457: para las cooperativas, "Las prohibiciones señaladas en los numerales 1, 5,
6 y 7 serán sancionadas como infracciones muy graves y las determinadas en los
numerales 2, 3 y 4 serán sancionadas como infracciones graves". El numeral 8 remite a
otras normas. -/
def gravedad457 (numeral : Nat) : Option Gravedad :=
  match numeral with
  | 1 | 5 | 6 | 7 => some .muyGrave
  | 2 | 3 | 4 => some .grave
  | _ => none

/-- Art. 432: las entidades de servicios financieros "no podrán captar recursos
monetarios del público, excepto cuando emitan obligaciones, en los términos de la Ley
de Mercado de Valores. La inobservancia de esta prohibición será sancionada como
infracción muy grave." Gravedad de una captación. -/
def gravedadCaptacionDeServiciosFinancieros (emiteObligaciones : Bool) : Option Gravedad :=
  if emiteObligaciones then none else some .muyGrave

/-- Arts. 438 y 475: las compañías de servicios auxiliares "cuyos accionistas sean
entidades financieras privadas" (Art. 438) o "populares y solidarias" (Art. 475), y también, por
el Art. 475, "las organizaciones de la economía popular y solidaria cuyo objeto sea la
prestación de servicios auxiliares", "no
podrán invertir en el capital de otra persona jurídica, pertenezca o no al sistema
financiero nacional"; hacerlo es "infracción muy grave, sin perjuicio de su
desinversión" (Art. 438). -/
def gravedadInversionDeAuxiliar (accionistaFinanciero esOrganizacionPopularAuxiliar
    invierteEnOtraPersonaJuridica : Bool) : Option Gravedad :=
  if (accionistaFinanciero || esOrganizacionPopularAuxiliar) && invierteEnOtraPersonaJuridica then some .muyGrave else none

/-- Sin accionistas financieros, la compañía auxiliar puede invertir. -/
example : gravedadInversionDeAuxiliar false false true = none ∧
    gravedadInversionDeAuxiliar false true true = some .muyGrave := by decide

/-! ## Art. 256: empresas ajenas a la actividad financiera -/

/-- A quién alcanza la prohibición del Art. 256. -/
inductive SujetoDel256 where
  | entidadFinancieraPrivada
  /-- Art. 256: accionista que es persona "con propiedad patrimonial con influencia". -/
  | accionistaConInfluencia
  /-- Art. 256: quienes "mantengan nexos económicos, societarios de negocios y/o
  familiares y en conjunto superen los porcentaje o valores del artículo 169". -/
  | grupoConNexos
  | administrador
  /-- Art. 256: "Dicha prohibición no aplicará para accionistas que sean entidades del
  sector público." -/
  | accionistaPublico
  | otroAccionista
  deriving Repr, DecidableEq

/-- Art. 256: el sujeto está alcanzado. -/
def alcanzadoPorEl256 : SujetoDel256 → Bool
  | .accionistaPublico | .otroAccionista => false
  | _ => true

/-- Art. 256: son titulares directos quienes tienen "el 6% o más de los títulos
representativos del capital de sociedades mercantiles ajenas a la actividad
financiera"; indirectos, cuando esa propiedad se ejerce por fideicomisos, nexos o "por
medio de sus cónyuges o convivientes". El 6 % se aplica a todos los sujetos y suma lo
directo y lo indirecto (I-1444). -/
def participacionAjenaProhibida (s : SujetoDel256) (directaPb indirectaPb : Nat) : Bool :=
  alcanzadoPorEl256 s && decide (600 ≤ directaPb + indirectaPb)

/-- Repartir un 8 % entre el accionista y su cónyuge no evita la prohibición. -/
example : participacionAjenaProhibida .accionistaConInfluencia 400 400 = true := by decide
example : participacionAjenaProhibida .accionistaConInfluencia 599 0 = false := by decide
example : participacionAjenaProhibida .accionistaPublico 9000 0 = false := by decide

/-- Quien pasa el 25 % del Art. 169 en un banco queda alcanzado; el umbral para
empresas ajenas es menor que el de influencia. -/
def sujetoSegunParticipacion (esPublico : Bool) (participacionEnElBancoPb : Nat) : SujetoDel256 :=
  if esPublico then .accionistaPublico
  else if conInfluencia participacionEnElBancoPb then .accionistaConInfluencia
  else .otroAccionista

example : participacionAjenaProhibida (sujetoSegunParticipacion false 2500) 600 0 = true := by decide
example : participacionAjenaProhibida (sujetoSegunParticipacion false 2499) 600 0 = false := by decide

/-- Art. 256: las acciones incautadas se venden en pública subasta y los valores, "una
vez descontados los gastos en los que hubiera incurrido el Estado y el monto de las
sanciones correspondientes, serán entregados a cada uno de los accionistas o
administradores". -/
def saldoDeLaSubasta (producto gastos sanciones : Nat) : Nat := producto - (gastos + sanciones)

example : saldoDeLaSubasta (usd 500000) (usd 20000) (usd 80000) = usd 400000 := by decide

/-! ## Art. 257: impedimento tras una liquidación -/

/-- Art. 257: los condenados por la liquidación forzosa de una entidad no pueden ser
candidatos, servidores públicos ni "formar parte de una entidad del sistema financiero
nacional". La prohibición "regirá durante cinco años contados a partir de la fecha en
que hubieren cumplido su sentencia condenatoria". `none` si la pena no se ha
cumplido. -/
def impedidoPorLiquidacion (penaCumplida : Option CodigoCivil.Fecha) (hoy : CodigoCivil.Fecha) :
    Bool :=
  match penaCumplida with
  | none => true
  | some f => CodigoCivil.actoEnPlazo (CodigoCivil.finPlazoAnios f 5) hoy

example : impedidoPorLiquidacion (some ⟨2021, 8, 1⟩) ⟨2026, 8, 1⟩ = true := by decide
example : impedidoPorLiquidacion (some ⟨2021, 8, 1⟩) ⟨2026, 8, 2⟩ = false := by decide

/-! ## Art. 258: quién no puede dirigir una entidad -/

/-- Situación de una persona frente a los diez numerales del Art. 258. Los tiempos son
los transcurridos desde el hecho; `none` si no ocurrió. -/
structure SituacionPersonal where
  /-- Numeral 1: gerente, apoderado, auditor o empleado de la entidad o de sus
  subsidiarias. -/
  trabajaEnLaEntidad : Bool
  /-- Numeral 2: dirige otra entidad "de la misma especie" (Art. 258). -/
  dirigeOtraDeLaEspecie : Bool
  /-- Numeral 2: las dos entidades son del sector financiero público. -/
  ambasPublicas : Bool
  /-- Numeral 3: días de mora con una entidad financiera. -/
  diasEnMora : Nat
  /-- Numeral 4: meses desde que el organismo de control lo removió. -/
  mesesDesdeRemocion : Option Nat
  /-- Numeral 5: días desde la última vez que tuvo una obligación en firme con el SRI o
  el IESS; cero si la tiene hoy. -/
  diasDesdeObligacionEnFirme : Option Nat
  /-- Numeral 6: meses desde que le castigaron una obligación. -/
  mesesDesdeCastigo : Option Nat
  /-- Numeral 7: litiga contra la entidad. -/
  litigaContraLaEntidad : Bool
  /-- Numeral 8: condenado con la pena pendiente. -/
  penaPendiente : Bool
  /-- Numeral 8: meses desde que cumplió la pena. -/
  mesesDesdePenaCumplida : Option Nat
  /-- Numeral 9: parentesco con un director, vocal o administrador de una entidad
  privada o popular y solidaria. -/
  parentescoConDirector : Option Parentesco
  /-- Numeral 10: incapacidad legal. -/
  incapaz : Bool
  deriving Repr

/-- El hecho ocurrió dentro de los últimos `n`. En los numerales 4, 6 y 8 el mes empezado
cuenta como mes entero: cinco años justos son 60 y un día más, 61. -/
def enLosUltimos (n : Nat) : Option Nat → Bool
  | none => false
  | some t => decide (t ≤ n)

/-- Art. 258: si la persona cae en el numeral. Numeral 3: mora "por más de sesenta
días". Numerales 4 y 6: "en el transcurso de los últimos cinco años". Numeral 5: "en el
transcurso de los últimos sesenta días tengan obligaciones en firme" (I-1445). Numeral
8: condenados "mientras penda la pena y hasta cinco años después de cumplida". Numeral
9: "el pariente dentro del cuarto grado de consanguinidad o segundo de afinidad". -/
def caeEnNumeral258 (s : SituacionPersonal) (numeral : Nat) : Bool :=
  match numeral with
  | 1 => s.trabajaEnLaEntidad
  | 2 => s.dirigeOtraDeLaEspecie && !s.ambasPublicas
  | 3 => decide (60 < s.diasEnMora)
  | 4 => enLosUltimos 60 s.mesesDesdeRemocion
  | 5 => enLosUltimos 60 s.diasDesdeObligacionEnFirme
  | 6 => enLosUltimos 60 s.mesesDesdeCastigo
  | 7 => s.litigaContraLaEntidad
  | 8 => s.penaPendiente || enLosUltimos 60 s.mesesDesdePenaCumplida
  | 9 => match s.parentescoConDirector with
    | none => false
    | some p => dentroDeGrados 4 2 p
  | 10 => s.incapaz
  | _ => false

/-- Cargo que se quiere ocupar o que ya se ocupa. -/
inductive CargoEnEntidad where
  /-- Miembro del directorio o de los consejos de administración o de vigilancia. -/
  | miembroDelDirectorio
  /-- Representante legal, vicepresidente, gerente, subgerente o auditor interno. -/
  | representanteOGerente
  deriving Repr, DecidableEq

/-- Art. 258: los diez numerales rigen para los directores. "Las prohibiciones
contenidas en los numerales 2 al 9 de este artículo son aplicables a los representantes
legales, vicepresidentes, gerentes, subgerentes y auditores internos". -/
def numeralesDelCargo : CargoEnEntidad → List Nat
  | .miembroDelDirectorio => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  | .representanteOGerente => [2, 3, 4, 5, 6, 7, 8, 9]

/-- Art. 258: las prohibiciones rigen, "a excepción del numeral 7 también en los casos en
los que se trate de hechos supervenientes al ejercicio de las funciones". -/
def impedidoParaDirigir (c : CargoEnEntidad) (superviniente : Bool) (s : SituacionPersonal) :
    Bool :=
  ((numeralesDelCargo c).filter (fun n => !(superviniente && n == 7))).any (caeEnNumeral258 s)

/-- Persona sin ningún impedimento. -/
def sinImpedimentos : SituacionPersonal :=
  { trabajaEnLaEntidad := false, dirigeOtraDeLaEspecie := false, ambasPublicas := false,
    diasEnMora := 0, mesesDesdeRemocion := none, diasDesdeObligacionEnFirme := none,
    mesesDesdeCastigo := none, litigaContraLaEntidad := false, penaPendiente := false,
    mesesDesdePenaCumplida := none, parentescoConDirector := none, incapaz := false }

example : impedidoParaDirigir .miembroDelDirectorio false sinImpedimentos = false := by decide

/-- Un litigio con la entidad impide entrar, pero no saca a quien ya es director. -/
example :
    impedidoParaDirigir .miembroDelDirectorio false
        { sinImpedimentos with litigaContraLaEntidad := true } = true ∧
      impedidoParaDirigir .miembroDelDirectorio true
        { sinImpedimentos with litigaContraLaEntidad := true } = false := by decide

/-- El gerente trabaja en la entidad: puede ser gerente, no director. -/
example :
    impedidoParaDirigir .miembroDelDirectorio false
        { sinImpedimentos with trabajaEnLaEntidad := true } = true ∧
      impedidoParaDirigir .representanteOGerente false
        { sinImpedimentos with trabajaEnLaEntidad := true } = false := by decide

/-- Sesenta días de mora se toleran; sesenta y uno, no. -/
example :
    impedidoParaDirigir .miembroDelDirectorio false { sinImpedimentos with diasEnMora := 60 } = false ∧
      impedidoParaDirigir .miembroDelDirectorio false { sinImpedimentos with diasEnMora := 61 } =
        true := by decide

/-- Lo que impide ser gerente impide también ser director. -/
theorem impedido_gerente_impedido_director (b : Bool) (s : SituacionPersonal)
    (h : impedidoParaDirigir .representanteOGerente b s = true) :
    impedidoParaDirigir .miembroDelDirectorio b s = true := by
  simp only [impedidoParaDirigir, List.any_eq_true, List.mem_filter] at *
  obtain ⟨n, ⟨hn, hb⟩, hc⟩ := h
  refine ⟨n, ⟨?_, hb⟩, hc⟩
  simp only [numeralesDelCargo, List.mem_cons] at *
  exact Or.inr (by simp_all <;> omega)

/-- Art. 258: "No más del 40% de los directores o miembros del consejo de administración
de una entidad que controle un grupo financiero o grupo popular y solidario podrán
integrar también el directorio de sus subsidiarias." -/
def directoresCompartidosValidos (compartidos directores : Nat) : Bool :=
  decide (compartidos * 100 ≤ directores * 40)

/-- De un directorio de siete, dos; de quince, seis. -/
example : directoresCompartidosValidos 2 7 = true ∧ directoresCompartidosValidos 3 7 = false ∧
    directoresCompartidosValidos 6 15 = true := by decide

/-! ## Art. 440: parentesco en el sector popular y solidario -/

/-- Art. 440: "No podrán ser representantes legales de las entidades que conforman el
sector financiero popular y solidario quienes fueren cónyuges o convivientes en unión de
hecho o parientes dentro del cuarto grado de consanguinidad o segundo de afinidad de
miembros de los Consejos de Administración o Vigilancia." -/
def parienteImpideRepresentar (p : Parentesco) : Bool := dentroDeGrados 4 2 p

/-- El Art. 440 repite para las cooperativas el numeral 9 del Art. 258. -/
theorem art440_como_258_9 (p : Parentesco) :
    parienteImpideRepresentar p =
      caeEnNumeral258 { sinImpedimentos with parentescoConDirector := some p } 9 := rfl

end LeyesEcuador.CodigoMonetario
