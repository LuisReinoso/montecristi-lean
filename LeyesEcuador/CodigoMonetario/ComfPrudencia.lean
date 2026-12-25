import LeyesEcuador.CodigoCivil.CivilPago
import LeyesEcuador.CodigoMonetario.ComfServidores
import LeyesEcuador.CodigoMonetario.ComfSeguroDepositos

/-!
# Provisiones, castigos, estados financieros y auditoría (Código Orgánico Monetario y Financiero, Arts. 201, 205, 206, 207, 207.1, 207.2, 219, 225, 228, 231, 233, 235, 238, 242, 426 y 455)

Autor: Daniel Sánchez

Qué provisiones son obligatorias, cuándo se castiga o se condona un crédito,
hasta cuándo se aprueban los estados financieros y cuánto se guardan, quién
necesita auditores y quién no puede serlo, y con cuánto responden los accionistas
y administradores de una entidad que se liquida.

Los montos van en centavos de dólar como `Nat`. Las publicaciones y revisiones
periódicas de los Arts. 221 y 237 están en `ComfServidores.lean`.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Art. 201: atención al público -/

/-- Art. 201: "No se podrá suspender o poner término a la atención al público sin
previa notificación a la respectiva superintendencia y al público en general con
al menos cinco días de anticipación." Días de anticipación de cada aviso. -/
def suspensionDeAtencionAvisada (avisoALaSuperintendencia avisoAlPublico : Option Nat) : Bool :=
  match avisoALaSuperintendencia, avisoAlPublico with
  | some a, some b => decide (5 ≤ a) && decide (5 ≤ b)
  | _, _ => false

/-- Avisar solo a la superintendencia no basta. -/
example : suspensionDeAtencionAvisada (some 30) none = false := by decide
example : suspensionDeAtencionAvisada (some 5) (some 5) = true := by decide

/-! ## Arts. 205 y 206: provisiones -/

/-- Art. 205: "Las pérdidas esperadas de los activos de riesgo se cubrirán con
provisiones, en tanto que las pérdidas inesperadas se cubrirán con capital."
Capital que queda después de una pérdida: solo lo consume la parte que pasa de la
provisión hecha para las pérdidas esperadas. -/
def capitalTrasLaPerdida (capital provision perdida : Nat) : Nat := capital - (perdida - provision)

/-- Una pérdida dentro de lo provisionado no toca el capital. -/
theorem perdida_provisionada_no_toca_capital (c : Nat) {pr pe : Nat} (h : pe ≤ pr) :
    capitalTrasLaPerdida c pr pe = c := by
  simp [capitalTrasLaPerdida, Nat.sub_eq_zero_of_le h]

/-- Clases de provisión del Art. 206. -/
inductive Provision where
  /-- Art. 206, numeral 1: "Provisiones específicas por desvalorización de activos
  y contingentes". -/
  | especifica
  /-- Art. 206, numeral 2: "Provisiones genéricas". -/
  | generica
  /-- Art. 206, numeral 3: "Provisiones por ciclo económico". -/
  | porCicloEconomico
  /-- Art. 206, numeral 4: "Cualquier otra provisión que determine la Junta". -/
  | otraDeLaJunta
  deriving Repr, DecidableEq

/-- Art. 206: "Las entidades financieras públicas y privadas deberán constituir las
siguientes provisiones". En el sector popular y solidario las establece la Junta
por segmentos, "siendo obligatorias para el segmento 1 las contempladas en los
numerales de este artículo". `exigeLaJunta` es si la Junta la ordenó. -/
def provisionObligatoria (s : SectorFinanciero) (segmento1 exigeLaJunta : Bool) (p : Provision) :
    Bool :=
  match p with
  | .otraDeLaJunta => exigeLaJunta
  | _ => s != .popularYSolidario || segmento1 || exigeLaJunta

/-- Una cooperativa pequeña solo provisiona lo que ordena la Junta. -/
example : provisionObligatoria .popularYSolidario false false .generica = false := by decide
example : provisionObligatoria .popularYSolidario true false .generica = true := by decide

/-- En el segmento 1 las provisiones son las mismas que en un banco. -/
theorem segmento1_provisiona_como_banco (j : Bool) (p : Provision) :
    provisionObligatoria .popularYSolidario true j p = provisionObligatoria .privado false j p := by
  cases p <;> cases j <;> rfl

/-! ## Art. 207: castigo de obligaciones -/

/-- Art. 207: el tiempo en mora para castigar lo fija la Junta y "no podrá superar
los tres años". En meses. -/
def moraParaCastigoValida (mesesDeLaJunta : Nat) : Bool := decide (mesesDeLaJunta ≤ 36)

/-- Art. 207: se castiga la obligación irrecuperable que cumplió el tiempo en mora
de la Junta; "Previo al castigo de las obligaciones, estas deberán estar
provisionadas al 100% de su valor registrado en libros." Una entidad en
liquidación puede además castigar la irrecuperable "cuyo monto no supere los
cincuenta dólares de los Estados Unidos de América (USD $ 50)", sin mirar la mora
ni la provisión (I-1433). -/
def puedeCastigarse (enLiquidacion irrecuperable : Bool)
    (mesesEnMora mesesDeLaJunta valorEnLibros provision : Nat) : Bool :=
  irrecuperable &&
    ((decide (mesesDeLaJunta ≤ mesesEnMora) && decide (valorEnLibros ≤ provision)) ||
      (enLiquidacion && decide (valorEnLibros ≤ usd 50)))

/-- Si la mora de la Junta es válida, a los tres años de mora solo falta que la
obligación esté provisionada. -/
theorem castigo_a_los_tres_anios {j m v p : Nat} (hj : moraParaCastigoValida j = true)
    (hm : 36 ≤ m) (hp : v ≤ p) : puedeCastigarse false true m j v p = true := by
  have hj' : j ≤ 36 := of_decide_eq_true hj
  simp only [puedeCastigarse, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact Or.inl ⟨by omega, hp⟩

/-- Efectos del castigo: si la entidad debe seguir cobrando y si el deudor sigue
en mora. -/
structure EfectosDelCastigo where
  sigueElCobro : Bool
  deudorMoroso : Bool
  deriving Repr, DecidableEq

/-- Art. 207: el castigo "no la libera de continuar con el cobro de las sumas
comprometidas, ni tampoco releva al responsable del crédito de su condición de
deudor moroso". El de hasta US$ 50 en liquidación "libera a la entidad de
continuar con el cobro de las sumas comprometidas, pero no releva al responsable
del crédito de su condición de deudor moroso". -/
def efectosDelCastigo (menorEnLiquidacion : Bool) : EfectosDelCastigo :=
  { sigueElCobro := !menorEnLiquidacion, deudorMoroso := true }

/-- Ningún castigo limpia al deudor. -/
theorem castigo_no_perdona (m : Bool) : (efectosDelCastigo m).deudorMoroso = true := rfl

/-! ## Arts. 207.1 y 207.2: condonaciones de la banca pública -/

/-- Categorías de riesgo de una operación de crédito, de la mejor a la peor. El
Art. 207.1 solo nombra la "D"; las demás son las de la calificación de cartera. -/
inductive CategoriaDeRiesgo where
  | a
  | b
  | c
  | d
  | e
  deriving Repr, DecidableEq

/-- Art. 207.1: operaciones "clasificadas desde la categoría "D" (de dudoso
recaudo) en adelante". -/
def desdeCategoriaD : CategoriaDeRiesgo → Bool
  | .d | .e => true
  | _ => false

/-- Art. 207.1: las entidades financieras públicas pueden condonar "siempre que los
montos adeudados no superen los diez mil dólares de los Estados Unidos de América
(USD 10,000), correspondientes al capital, más sus intereses, multas, costas
procesales, recargos y comisiones", según las disposiciones "que emita el
Presidente de la República, a través de Decreto Ejecutivo". El tope mide solo el
capital (I-1434). -/
def condonable (entidadPublica decreto : Bool) (categoria : CategoriaDeRiesgo) (capital : Nat) : Bool :=
  entidadPublica && decreto && desdeCategoriaD categoria && decide (capital ≤ usd 10000)

/-- Lo que se perdona en una condonación total: el capital y lo que se le sumó. -/
def montoCondonado (capital interesesYGastos : Nat) : Nat := capital + interesesYGastos

/-- US$ 9.500 de capital con US$ 3.000 de intereses se puede condonar, aunque el
total pase de US$ 10.000. -/
example : condonable true true .d (usd 9500) = true ∧
    montoCondonado (usd 9500) (usd 3000) = usd 12500 := by decide

example : condonable true true .c (usd 500) = false := by decide

/-- Art. 207.2: "Mediante decreto ejecutivo se podrá disponer que las entidades
financieras públicas, condonen los intereses de operaciones de crédito en mora, que
se encuentren en procesos de reestructuración y refinanciamiento, a excepción del
Banco del Instituto Ecuatoriano de Seguridad Social." -/
def interesesCondonables (entidadPublica esBIESS decreto enMora enReestructuracion : Bool) : Bool :=
  entidadPublica && !esBIESS && decreto && enMora && enReestructuracion

example : interesesCondonables true true true true true = false := by decide

/-! ## Arts. 219 y 225: estados financieros y archivo -/

/-- Art. 219: la junta general "hasta el 31 de marzo de cada año aprobará los
estados financieros auditados de las entidades financieras, con corte al 31 de
diciembre del año anterior". Año de la aprobación y fecha en que se aprueban. -/
def estadosAprobadosATiempo (anio : Nat) (aprobacion : CodigoCivil.Fecha) : Bool :=
  CodigoCivil.actoEnPlazo ⟨anio, 3, 31⟩ aprobacion

/-- Art. 219: los estados financieros van "suscritos por el representante legal y el
contador general de la entidad y contarán con la opinión de los auditores interno y
externo". -/
def estadosCompletos (firmaRepresentante firmaContador opinionInterna opinionExterna : Bool) :
    Bool :=
  firmaRepresentante && firmaContador && opinionInterna && opinionExterna

example : estadosAprobadosATiempo 2026 ⟨2026, 3, 31⟩ = true := by decide
example : estadosAprobadosATiempo 2026 ⟨2026, 4, 1⟩ = false := by decide

/-- Soporte de un archivo contable. -/
inductive SoporteDeArchivo where
  | fisico
  | digital
  deriving Repr, DecidableEq

/-- Art. 225: los archivos físicos se guardan "por el plazo de diez años contados a
partir de la conclusión de la operación correspondiente y por quince años en el
formato digital autorizado por las superintendencias". En años. -/
def aniosDeArchivo : SoporteDeArchivo → Nat
  | .fisico => 10
  | .digital => 15

/-- El archivo todavía se debe conservar. -/
def debeConservarse (s : SoporteDeArchivo) (conclusion hoy : CodigoCivil.Fecha) : Bool :=
  CodigoCivil.actoEnPlazo (CodigoCivil.finPlazoAnios conclusion (aniosDeArchivo s)) hoy

/-- A los doce años de cancelado el crédito, solo se debe el archivo digital. -/
example : debeConservarse .fisico ⟨2014, 6, 30⟩ ⟨2026, 7, 1⟩ = false ∧
    debeConservarse .digital ⟨2014, 6, 30⟩ ⟨2026, 7, 1⟩ = true := by decide

/-! ## Arts. 228, 231, 233, 426 y 455: auditores -/

/-- Art. 455: las cooperativas tienen auditores interno y externo "cuando sus activos
superen USD 5000.000,00 (cinco millones de dólares de los Estados Unidos de
América)". Es el valor de la ley; "se ajustará anualmente conforme al índice de
precios al consumidor". -/
def umbralAuditoresCooperativa : Nat := usd 5000000

/-- Art. 228: las entidades "tendrán un auditor interno y un auditor externo". Art.
426: las privadas "contarán con un auditor interno y externo". Para una cooperativa
rige el umbral vigente del Art. 455 (I-1435). -/
def debeTenerAuditores (esCooperativa : Bool) (umbralVigente activos : Nat) : Bool :=
  !esCooperativa || decide (umbralVigente < activos)

/-- Una cooperativa del segmento 1 siempre tiene auditores. -/
theorem segmento1_con_auditores {a : Nat} (h : enSegmento1 umbralSegmento1 a = true) :
    debeTenerAuditores true umbralAuditoresCooperativa a = true := by
  have h' : usd 80000000 < a := of_decide_eq_true h
  have hu : usd 5000000 < usd 80000000 := by decide
  exact decide_eq_true (Nat.lt_trans hu h')

example : debeTenerAuditores true umbralAuditoresCooperativa (usd 5000000) = false := by decide

/-- Art. 231: el auditor externo "podrá ser contratado por las entidades financieras
por un periodo de hasta cinco años". Contratos seguidos con la misma entidad, en
meses; se suman (I-1436). -/
def contratacionDeAuditorValida (contratosSeguidos : List Nat) : Bool :=
  decide (contratosSeguidos.sum ≤ 60)

/-- Renovar cinco años por tres más no es posible. -/
example : contratacionDeAuditorValida [60] = true ∧ contratacionDeAuditorValida [60, 36] = false := by
  decide

/-- Quién puso fin al contrato del auditor externo. -/
inductive QuienTermina where
  | organismoDeControl
  | entidadFinanciera
  deriving Repr, DecidableEq

/-- Art. 231: las superintendencias pueden terminar el contrato "a su solo criterio y
de forma motivada"; "La entidad financiera no podrá terminar el contrato con el
auditor externo sin contar con la autorización del organismo de control
respectivo." -/
def terminacionValida (q : QuienTermina) (motivada autorizacion : Bool) : Bool :=
  match q with
  | .organismoDeControl => motivada
  | .entidadFinanciera => autorizacion

/-- Art. 231: la entidad sustituye al auditor cuyo contrato terminó el organismo de
control "en un plazo no mayor a 30 días". -/
def sustitucionDeAuditorATiempo (dias : Nat) : Bool := decide (dias ≤ 30)

/-- Art. 233: "No puede ser auditor externo la persona natural o jurídica que hubiese
prestado servicios, diferentes a los de auditoría externa, a la entidad financiera
en el año inmediatamente anterior." Último día de esos servicios, `none` si no los
hubo, y día de la contratación. -/
def puedeSerAuditorExterno (finDeOtroServicio : Option CodigoCivil.Fecha)
    (contratacion : CodigoCivil.Fecha) : Bool :=
  match finDeOtroServicio with
  | none => true
  | some f => CodigoCivil.derechoNacidoOExpirado (CodigoCivil.finPlazoAnios f 1) contratacion

/-- Art. 233: el auditor externo "no podrá, dentro del año siguiente a la terminación
de su contrato, prestar ningún otro servicio a la entidad auditada". Durante el
contrato (`none`) tampoco. -/
def auditorPuedePrestarOtroServicio (finDelContrato : Option CodigoCivil.Fecha)
    (hoy : CodigoCivil.Fecha) : Bool :=
  match finDelContrato with
  | none => false
  | some f => CodigoCivil.derechoNacidoOExpirado (CodigoCivil.finPlazoAnios f 1) hoy

/-- La espera es la misma para pasar de consultor a auditor que de auditor a
consultor. -/
theorem espera_simetrica (f h : CodigoCivil.Fecha) :
    puedeSerAuditorExterno (some f) h = auditorPuedePrestarOtroServicio (some f) h := rfl

/-- Art. 233: en los grupos financieros, las entidades "tendrán obligatoriamente el
mismo auditor externo o firmas corresponsales o asociadas con este". Cada entidad
del grupo con el identificador de la red de su auditor. -/
def grupoConUnSoloAuditor (redes : List Nat) : Bool :=
  match redes with
  | [] => true
  | r :: rs => rs.all (· == r)

example : puedeSerAuditorExterno (some ⟨2025, 5, 31⟩) ⟨2026, 5, 31⟩ = false := by decide
example : puedeSerAuditorExterno (some ⟨2025, 5, 31⟩) ⟨2026, 6, 1⟩ = true := by decide
example : grupoConUnSoloAuditor [7, 7, 8] = false := by decide

/-! ## Art. 235: reserva de los informes de auditoría -/

/-- Quién pide un informe de auditoría. -/
inductive SolicitanteDelInforme where
  | publico
  | fiscaliaOContraloriaEnInvestigacion
  | juntaDePolitica
  deriving Repr, DecidableEq

/-- Art. 235: "Los informes de auditoría son reservados al público por el plazo de
diez años." No lo son "en los procesos de investigación a cargo de la Fiscalía
General del Estado o la Contraloría General del Estado", ni "cuando sean solicitados
por la Junta". El plazo corre desde la fecha del informe (I-1437). -/
def informeDeAuditoriaReservado (s : SolicitanteDelInforme) (emision hoy : CodigoCivil.Fecha) :
    Bool :=
  match s with
  | .publico => CodigoCivil.actoEnPlazo (CodigoCivil.finPlazoAnios emision 10) hoy
  | _ => false

example : informeDeAuditoriaReservado .publico ⟨2018, 2, 1⟩ ⟨2026, 2, 1⟩ = true := by decide
example : informeDeAuditoriaReservado .juntaDePolitica ⟨2018, 2, 1⟩ ⟨2026, 2, 1⟩ = false := by decide

/-! ## Art. 238: responsabilidad por la solvencia -/

/-- Conducta que llevó a la liquidación: dolo, un grado de culpa o ninguna. -/
inductive Conducta where
  | dolo
  | culpa (grado : CodigoCivil.Pago.Culpa)
  | ninguna
  deriving Repr, DecidableEq

/-- Con qué responde un accionista o administrador. -/
inductive AlcanceDeResponsabilidad where
  /-- Art. 238: "hasta por el monto de sus acciones o participaciones". -/
  | susAcciones
  /-- Art. 238: "inclusive con su patrimonio personal". -/
  | patrimonioPersonal
  /-- Art. 238: "solidariamente y por la totalidad del déficit patrimonial". -/
  | todoElDeficitSolidario
  deriving Repr, DecidableEq

/-- Art. 238: en la liquidación forzosa de una entidad privada, el accionista con
propiedad patrimonial con influencia responde con su patrimonio personal "en caso de
que hayan incurrido en culpa grave o dolo y culpa leve"; basta una de las tres
(I-1438). Quienes "ejerzan la administración de la entidad financiera privada" y "los
administradores de las entidades del sistema financiero nacional", también las que no
son privadas, responden por todo el déficit "aun por culpa levísima". -/
def alcanceDeResponsabilidad (liquidacionForzosa entidadPrivada conInfluencia administra : Bool)
    (c : Conducta) : AlcanceDeResponsabilidad :=
  if !liquidacionForzosa then .susAcciones
  else if administra && c != .ninguna then .todoElDeficitSolidario
  else if entidadPrivada && conInfluencia && c != .ninguna && c != .culpa .levisima then .patrimonioPersonal
  else .susAcciones

/-- Lo que se le puede cobrar a una persona por un déficit. Con el patrimonio
personal el artículo no pone otro tope que el déficit. -/
def cobroPorDeficit (a : AlcanceDeResponsabilidad) (acciones deficit : Nat) : Nat :=
  match a with
  | .susAcciones => min acciones deficit
  | _ => deficit

/-- La culpa levísima separa a los dos: el administrador responde y el accionista
con influencia que no administra, no. -/
example : alcanceDeResponsabilidad true true true true (.culpa .levisima) = .todoElDeficitSolidario ∧
    alcanceDeResponsabilidad true true true false (.culpa .levisima) = .susAcciones := by decide

/-- El administrador de una cooperativa liquidada responde igual. -/
example : alcanceDeResponsabilidad true false false true .dolo = .todoElDeficitSolidario := by decide

example : alcanceDeResponsabilidad true true true false (.culpa .leve) = .patrimonioPersonal := by decide

/-- Un accionista pequeño que no administra, ni es vinculado o funcionario incurso en los
actos del Art. 305, no arriesga más que sus acciones. -/
theorem accionista_comun_limitado (l p : Bool) (c : Conducta) (a d : Nat) :
    cobroPorDeficit (alcanceDeResponsabilidad l p false false c) a d ≤ a := by
  have : alcanceDeResponsabilidad l p false false c = .susAcciones := by
    cases l <;> cases p <;> rfl
  rw [this]
  exact Nat.min_le_left _ _

/-! ## Art. 242: a quién se entrega la información -/

/-- Quién pide información a una entidad financiera. -/
inductive SolicitanteDeInformacion where
  | organismoDeControl
  | servicioDeRentasInternas
  | juntaDePolitica
  /-- Art. 242: el Banco Central, la COSEDE, la autoridad de drogas y la unidad de
  análisis financiero. -/
  | bancoCentralCosedeDrogasUAF
  | otraInstitucionDelEstado
  deriving Repr, DecidableEq

/-- Camino que sigue un pedido de información. -/
inductive CanalDeInformacion where
  | directo
  | porElOrganismoDeControl
  | segunSuPropiaNorma
  deriving Repr, DecidableEq

/-- Art. 242: a los organismos de control y al Servicio de Rentas Internas se entrega
"de manera directa, sin restricción, trámite o intermediación alguna". A la Junta,
"a través de los organismos de control". Los pedidos del Banco Central, la COSEDE, la
autoridad de drogas y la UAF "serán procesados de acuerdo con las disposiciones de
este Código y la ley". Los de otras instituciones, "a través de los organismos de
control, los que, previa determinación sobre su causa y fines, la recabarán y
entregarán". -/
def canalDeInformacion : SolicitanteDeInformacion → CanalDeInformacion
  | .organismoDeControl | .servicioDeRentasInternas => .directo
  | .juntaDePolitica | .otraInstitucionDelEstado => .porElOrganismoDeControl
  | .bancoCentralCosedeDrogasUAF => .segunSuPropiaNorma

/-- Un ministerio no puede pedir los datos directamente al banco. -/
example : canalDeInformacion .otraInstitucionDelEstado = .porElOrganismoDeControl := by decide

end LeyesEcuador.CodigoMonetario
