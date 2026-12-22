import LeyesEcuador.CodigoMonetario.ComfLimitesCredito
import LeyesEcuador.CodigoMonetario.ComfSolvencia

/-!
# Entidades financieras: control, fusiones, participaciones y operaciones (Código Orgánico Monetario y Financiero, Arts. 74, 78, 80, 144, 145, 159, 162.1, 164, 169, 170, 171, 172, 174, 176, 179, 181, 183, 184, 194, 195, 198 y 200)

Autor: Daniel Sánchez

Quién controla a quién, qué límites tiene la COSEDE cuando invierte o cobra, qué
participación hace de una sociedad una subsidiaria o una afiliada, cuándo una
fusión es ordinaria o extraordinaria, qué operaciones puede hacer cada sector y
cuánto tiempo puede conservar una entidad los bienes que recibió en pago.

Las participaciones van en puntos básicos (1 % = 100) y los montos en centavos.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Arts. 74, 78 y 198: organismos de control -/

/-- Art. 74: la Superintendencia de Economía Popular y Solidaria "tendrá las
funciones determinadas en los artículos 71 y 62 excepto los numerales 19 y 28".
Los numerales del Art. 62 van de 1 a 36. -/
def numeral62AplicaASEPS (n : Nat) : Bool :=
  decide (1 ≤ n) && decide (n ≤ 36) && n != 19 && n != 28

/-- Comparte 34 de los 36 numerales de la Superintendencia de Bancos. -/
theorem seps_34_funciones : ((List.range 40).filter numeral62AplicaASEPS).length = 34 := by decide

/-- Superintendencia que controla a una empresa no financiera que da crédito. -/
inductive ControlDelCreditoNoFinanciero where
  | superintendenciaDeCompanias
  | superintendenciaDeEconomiaPopular
  deriving Repr, DecidableEq

/-- Art. 78: las personas jurídicas fuera del sistema financiero que "efectúen
operaciones de crédito por sobre los límites que establezca la Junta" quedan
controladas por la Superintendencia de Compañías, salvo las que "estén bajo el
control de la Superintendencia de Economía Popular y Solidaria". Art. 198: "Para
este efecto, las ventas a plazo se considerarán como operaciones de crédito." El
límite es un dato. -/
def controlDelCreditoNoFinanciero (esEconomiaPopular : Bool) (creditos ventasAPlazo limite : Nat) :
    Option ControlDelCreditoNoFinanciero :=
  if limite < creditos + ventasAPlazo then
    some (if esEconomiaPopular then .superintendenciaDeEconomiaPopular
      else .superintendenciaDeCompanias)
  else none

/-- Las ventas a plazo pueden bastar para quedar bajo control. -/
example : controlDelCreditoNoFinanciero false 0 500 400 = some .superintendenciaDeCompanias := by
  decide

example : controlDelCreditoNoFinanciero false 200 200 400 = none := by decide

/-! ## Art. 80: funciones de la COSEDE con límite -/

/-- Art. 80, numeral 6: la regla de menor costo se establece "a requerimiento del
organismo de control y en un plazo no superior a diez días". -/
def reglaDeMenorCostoATiempo (dias : Nat) : Bool := decide (dias ≤ 10)

/-- Art. 80, numeral 7: la COSEDE puede invertir en la entidad que recibe los
activos "hasta con dos (2) años de gracia y hasta veinte (20) años plazo". En
meses. -/
def inversionDeExclusionValida (mesesDeGracia mesesDePlazo : Nat) : Bool :=
  decide (mesesDeGracia ≤ 24) && decide (mesesDePlazo ≤ 240)

/-- Art. 80, numeral 7: la tasa es el "promedio ponderada de los rendimientos del
portafolio del Seguro de Depósitos más un margen determinado por la COSEDE". En
puntos básicos. -/
def tasaDeInversionDeExclusion (promedioPortafolioPb margenPb : Nat) : Nat :=
  promedioPortafolioPb + margenPb

/-- Art. 80, numeral 7: "Si existieren diferencias entre el valor nominal y el
valor de mercado, la Corporación de Seguro de Depósitos se constituirá en
acreedora de los accionistas y administradores". Monto de esa acreencia cuando
compró a valor nominal. -/
def acreenciaContraAccionistas (valorNominal valorDeMercado : Nat) : Nat :=
  valorNominal - valorDeMercado

/-- Art. 80: la Corporación "no ejecutará acciones de cobro sobre aquellas
obligaciones de una entidad financiera en liquidación forzosa que en su totalidad
no superen los cinco mil (USD $ 5.000) dólares de los Estados Unidos de América y
cuyo costo beneficio de la gestión de recuperación afecte negativamente al
patrimonio". Se piden las dos condiciones. -/
def seAbstieneDeCobrar (total costoDeCobrar recuperable : Nat) : Bool :=
  decide (total ≤ usd 5000) && decide (recuperable < costoDeCobrar)

/-- Una deuda pequeña que sí conviene cobrar se cobra. -/
example : seAbstieneDeCobrar (usd 4000) (usd 300) (usd 2500) = false := by decide
example : seAbstieneDeCobrar (usd 4000) (usd 3000) (usd 2500) = true := by decide

/-! ## Arts. 144, 145 y 200: autorización y permiso -/

/-- Art. 144: las entidades, "además de esta autorización y antes del inicio de
operaciones, deberán obtener del organismo de control el respectivo permiso de
funcionamiento". Art. 200: las oficinas, "antes del inicio de operaciones,
deberán obtener del organismo de control el respectivo permiso de
funcionamiento". Una oficina opera si la entidad puede operar y ella tiene su
propio permiso. -/
def puedeOperar (autorizacion permiso : Bool) (permisoDeOficina : Option Bool) : Bool :=
  autorizacion && permiso &&
    (match permisoDeOficina with
      | none => true
      | some p => p)

example : puedeOperar true true (some false) = false := by decide

/-- Art. 144: "Solamente las personas jurídicas autorizadas por los respectivos
organismos de control podrán utilizar las denominaciones" del sistema financiero,
y nadie puede usar "expresiones que por una semejanza fonética o semántica,
induzcan a confusión". La semejanza la califica la superintendencia. -/
def puedeUsarNombre (autorizada esDenominacionReservada induceAConfusion : Bool) : Bool :=
  autorizada || (!esDenominacionReservada && !induceAConfusion)

example : puedeUsarNombre false true false = false := by decide

/-- Art. 145: la autorización puede revocarse por "No realizar el mínimo de
operaciones determinadas por el organismo de control durante un período de por lo
menos seis meses consecutivos" o por "Haber suministrado información falsa o
fraudulenta u omitido información relevante para obtener la autorización". -/
def causalDeRevocatoria (mesesSeguidosBajoElMinimo : Nat) (informacionFalsaUOmitida : Bool) :
    Bool :=
  decide (6 ≤ mesesSeguidosBajoElMinimo) || informacionFalsaUOmitida

example : causalDeRevocatoria 5 false = false ∧ causalDeRevocatoria 6 false = true := by decide

/-! ## Art. 159: catastro público -/

/-- Art. 159, numeral 5: "En caso de tener como accionistas a personas jurídicas
que representen más del 2% del capital social, el registro incluirá el detalle de
los accionistas hasta llegar a las personas naturales que representen, de manera
directa o indirecta, más del 2% del capital social de tales personas jurídicas."
La Junta puede reducir el porcentaje; aquí va el de la ley. -/
def exigeDetalleDeAccionistas (esPersonaJuridica : Bool) (participacionPb : Nat) : Bool :=
  esPersonaJuridica && decide (200 < participacionPb)

/-- Una sociedad con el 2 % exacto no obliga a detallar; con más, sí. -/
example : exigeDetalleDeAccionistas true 200 = false ∧ exigeDetalleDeAccionistas true 201 = true := by
  decide

/-! ## Art. 162.1: bancos múltiples y especializados -/

/-- Clases de banco. -/
inductive ClaseDeBanco where
  | multiple
  | especializado
  deriving Repr, DecidableEq

/-- Art. 162.1: son múltiples los que "tienen operaciones autorizadas en dos o más
segmentos de crédito"; especializados, los que "tienen operaciones autorizadas en
un segmento de crédito y que en los demás segmentos sus operaciones no superan
los umbrales determinados por la Junta". `none` si no cumple ninguna. -/
def claseDeBanco (segmentosAutorizados : Nat) (superaUmbralEnOtros : Bool) : Option ClaseDeBanco :=
  if 2 ≤ segmentosAutorizados then some .multiple
  else if segmentosAutorizados = 1 && !superaUmbralEnOtros then some .especializado
  else none

/-- Un banco con un solo segmento autorizado que pasa el umbral en otro no encaja
en ninguna clase: necesita autorización para ese segmento. -/
example : claseDeBanco 1 true = none := by decide

/-! ## Arts. 164, 169 y 183: participaciones -/

/-- Relación de una sociedad con la entidad que tiene parte de su capital. -/
inductive RelacionSocietaria where
  | subsidiaria
  | afiliada
  | ninguna
  deriving Repr, DecidableEq

/-- Art. 164: subsidiaria es la sociedad en que hay una participación "superior al
50% del capital suscrito y pagado de la compañía"; afiliada, con participación
"inferior al 50% y no menor al 20% del capital suscrito y pagado de la compañía o
en la que ejerce una influencia en su gestión". Art. 183: "La inversión entre el
20% y el 50% le convertirá en afiliada." Con el 50 % exacto es afiliada
(I-1429). -/
def relacionSocietaria (participacionPb : Nat) (influenciaEnLaGestion : Bool) : RelacionSocietaria :=
  if 5000 < participacionPb then .subsidiaria
  else if decide (2000 ≤ participacionPb) || influenciaEnLaGestion then .afiliada
  else .ninguna

example : relacionSocietaria 5001 false = .subsidiaria := by decide
example : relacionSocietaria 5000 false = .afiliada := by decide
example : relacionSocietaria 1999 false = .ninguna := by decide
example : relacionSocietaria 1000 true = .afiliada := by decide

/-- Una entidad del exterior a la que el Art. 193 exige solvencia propia (más del
20 % de participación) siempre es subsidiaria o afiliada. -/
theorem con_solvencia_exterior_hay_relacion {p : Nat} (h : 2000 < p) (i : Bool) :
    relacionSocietaria p i ≠ .ninguna := by
  unfold relacionSocietaria
  split
  · decide
  · have : decide (2000 ≤ p) = true := decide_eq_true (by omega)
    simp [this]

/-- Art. 183: ni la entidad ni sus accionistas con influencia pueden participar en
entidades "constituidas o por constituirse en paraísos fiscales o jurisdicciones de
menor imposición a la del Ecuador", ni donde "los estándares de supervisión sean
inferiores a los nacionales". -/
def inversionExteriorPermitida (autorizada paraisoFiscal supervisionInferior : Bool) : Bool :=
  autorizada && !paraisoFiscal && !supervisionInferior

/-- Art. 169: tienen propiedad patrimonial con influencia quienes "posean, directa
o indirectamente, el 25% o más del capital suscrito y pagado o del capital
social". -/
def conInfluencia (participacionPb : Nat) : Bool := decide (2500 ≤ participacionPb)

/-- Un accionista con influencia pasa del 12 % del Art. 216: todos sus parientes
hasta el cuarto grado de consanguinidad son personas vinculadas. -/
theorem parientes_del_accionista_con_influencia (r : ReferenciaVinculo)
    (h : conInfluencia r.participacionPb = true)
    (hr : r.accionistaConInfluencia = conInfluencia r.participacionPb) (g : Nat)
    (hg : 1 ≤ g ∧ g ≤ 4) : vinculadoPorParentesco (.consanguinidad g) r = true := by
  have h' : 2500 ≤ r.participacionPb := of_decide_eq_true h
  have h12 : decide (1200 < r.participacionPb) = true := decide_eq_true (by omega)
  simp only [vinculadoPorParentesco, parienteCercano, parienteLejano, hr, h, h12, Bool.true_or,
    Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-! ## Arts. 170 a 172, 174 y 176: fusiones -/

/-- Clases de fusión (Art. 171). -/
inductive ClaseDeFusion where
  | ordinaria
  | extraordinaria
  deriving Repr, DecidableEq

/-- Art. 171: la ordinaria es la de "entidades financieras que no estuvieren en
situación de deficiencia de patrimonio técnico". "La fusión extraordinaria se
produce entre una entidad que se encuentre en situación de deficiencia de
patrimonio técnico con otra entidad que no se hallare en tal situación". Si las dos tienen deficiencia no hay
fusión (I-1431). Art. 170: "La fusión es la unión de dos o más entidades del
sistema financiero nacional del mismo sector". -/
def claseDeFusion (mismoSector deficienciaA deficienciaB : Bool) : Option ClaseDeFusion :=
  if !mismoSector then none
  else match deficienciaA, deficienciaB with
    | false, false => some .ordinaria
    | true, true => none
    | _, _ => some .extraordinaria

/-- Dos entidades que cumplen el 9 % del Art. 190 se fusionan de forma
ordinaria. -/
theorem solventes_fusion_ordinaria {p a p' a' : Nat} (h : solvenciaSuficiente p a = true)
    (h' : solvenciaSuficiente p' a' = true) :
    claseDeFusion true (!solvenciaSuficiente p a) (!solvenciaSuficiente p' a') =
      some .ordinaria := by
  simp [claseDeFusion, h, h']

/-- Art. 171: en la extraordinaria "siempre será necesaria la aceptación expresa
del representante legal de la entidad que no se encontrare en situación de
deficiencia". Art. 176: las dos clases necesitan aprobación previa del organismo
de control. En la ordinaria, el "informe previo de la Superintendencia de Control
de Poder de Mercado cuando supere los límites por sector y/o segmento financiero";
"En caso de fusión extraordinaria, no serán necesarios estos requisitos." -/
def fusionAprobable (c : ClaseDeFusion) (organismoAprueba aceptaLaSolvente superaLimites
    informeDePoderDeMercado : Bool) : Bool :=
  organismoAprueba &&
    (match c with
      | .ordinaria => !superaLimites || informeDePoderDeMercado
      | .extraordinaria => aceptaLaSolvente)

/-- La concentración no frena una fusión extraordinaria. -/
theorem extraordinaria_sin_control_de_concentracion (o a l i : Bool) :
    fusionAprobable .extraordinaria o a l i = fusionAprobable .extraordinaria o a false false := rfl

/-- Art. 172: el proceso extraordinario "estará exenta del pago de tributos. Igual
exención tendrán las cooperativas de ahorro y crédito cuando se fusionen con
otras." -/
def fusionExentaDeTributos (c : ClaseDeFusion) (entreCooperativas : Bool) : Bool :=
  c == .extraordinaria || entreCooperativas

/-- Dos bancos sanos pagan tributos al fusionarse; dos cooperativas sanas, no. -/
example : fusionExentaDeTributos .ordinaria false = false ∧
    fusionExentaDeTributos .ordinaria true = true := by decide

/-- Art. 174: "En el caso de fusión por absorción, la entidad financiera absorbente
se hará cargo del pasivo de la absorbida." -/
def pasivoTrasLaAbsorcion (absorbente absorbida : Nat) : Nat := absorbente + absorbida

/-! ## Arts. 179, 181 y 184: entrar al país y salir de él -/

/-- Art. 181: siete requisitos para que una entidad extranjera abra sucursal u
oficina (numerales 1 a 7). "Todos los requerimientos establecidos en los
literales precedentes serán obligatorios. La no presentación de alguno anulará el
proceso." La sucursal exige además que en el país de la matriz haya "legislación
que regule el riesgo de sus operaciones" e intercambio de información. -/
def sucursalAutorizable (requisitos : Fin 7 → Bool) (legislacionDeRiesgo intercambioDeInformacion :
    Bool) : Bool :=
  decide (∀ i, requisitos i = true) && legislacionDeRiesgo && intercambioDeInformacion

/-- Falta un requisito, por ejemplo no estar en un paraíso fiscal (numeral 3, el
índice 2): no se autoriza. -/
theorem un_requisito_faltante_anula (r : Fin 7 → Bool) (i : Fin 7) (h : r i = false) (l x : Bool) :
    sucursalAutorizable r l x = false := by
  have : ¬ ∀ i, r i = true := fun hall => by simp [hall i] at h
  simp [sucursalAutorizable, this]

/-- Art. 184: para participar en una entidad extranjera u abrir una oficina
afuera, la nacional "deberá cumplir con las siguientes condiciones": la anuencia
de la autoridad extranjera, la declaración juramentada, las normas del país y la
aceptación de inspecciones. -/
def participacionExteriorAutorizable (anuencia declaracionJuramentada normasDelPais
    aceptaInspecciones : Bool) : Bool :=
  anuencia && declaracionJuramentada && normasDelPais && aceptaInspecciones

/-! ## Art. 194: operaciones de cada sector -/

/-- Literales del numeral 1 del Art. 194. -/
inductive LiteralDeOperacion where
  /-- a. Operaciones activas. -/
  | activa
  /-- b. Operaciones pasivas. -/
  | pasiva
  /-- c. Operaciones contingentes. -/
  | contingente
  /-- d. Servicios. -/
  | servicio
  deriving Repr, DecidableEq

/-- Art. 194, numeral 1: operaciones de los sectores público y privado, por
literal y numeral: trece activas, cinco pasivas, dos contingentes y cinco
servicios. -/
def operacionesPublicoYPrivado : List (LiteralDeOperacion × Nat) :=
  (List.range 13).map (fun i => (.activa, i + 1)) ++
    (List.range 5).map (fun i => (.pasiva, i + 1)) ++
    (List.range 2).map (fun i => (.contingente, i + 1)) ++
    (List.range 5).map (fun i => (.servicio, i + 1))

/-- Art. 194, numeral 2, literal a: el sector popular y solidario hace las del
"numeral 1 literal a numerales 4, 7, 8, 10 y 13; literal b numerales 1, 2, 3 y 4;
literal c numeral 1; y, literal d numerales 1, 3 y 4 de este artículo". -/
def operacionesCompartidas : List (LiteralDeOperacion × Nat) :=
  [(.activa, 4), (.activa, 7), (.activa, 8), (.activa, 10), (.activa, 13), (.pasiva, 1),
    (.pasiva, 2), (.pasiva, 3), (.pasiva, 4), (.contingente, 1), (.servicio, 1), (.servicio, 3),
    (.servicio, 4)]

/-- El sector popular comparte 13 de las 25 operaciones, y todas existen en el
numeral 1. -/
theorem compartidas_13_de_25 :
    operacionesCompartidas.length = 13 ∧ operacionesPublicoYPrivado.length = 25 ∧
      operacionesCompartidas.all (operacionesPublicoYPrivado.contains ·) = true := by decide

/-- Otras operaciones del sector popular y solidario (Art. 194, numeral 2,
literales b a g). -/
inductive OperacionPopular where
  | prestamoASocio
  | prestamoAClienteNoSocio
  | depositoEnEntidadNacional
  | tarjetaDeDebito
  | tarjetaDeCredito
  | obligacionesDeLargoPlazo
  | inversionEnCajaCentral
  | divisas
  deriving Repr, DecidableEq

/-- Art. 194, numeral 2: "Las mutualistas podrán otorgar préstamos a sus
clientes"; las demás, solo a sus socios. "Las entidades del segmento 1 del sector
financiero popular y solidario podrán emitir u operar tarjetas de crédito". -/
def operacionPopularPermitida (esMutualista segmento1 : Bool) : OperacionPopular → Bool
  | .prestamoAClienteNoSocio => esMutualista
  | .tarjetaDeCredito => segmento1
  | _ => true

/-- Una cooperativa que pasa el umbral del Art. 447 puede emitir tarjetas de
crédito. -/
example : operacionPopularPermitida false (enSegmento1 umbralSegmento1 (usd 90000000))
    .tarjetaDeCredito = true := by decide

/-- Art. 179: las oficinas de representación "solo servirán para actuar como
centros de información a sus clientes y para efectuar las operaciones señaladas en
el artículo 194 numeral 1 literal a) numerales 1 y 3 de este Código": préstamos y
depósitos en entidades financieras. -/
def operacionesDeOficinaDeRepresentacion : List (LiteralDeOperacion × Nat) :=
  [(.activa, 1), (.activa, 3)]

/-- Una oficina de representación no capta: no tiene operaciones pasivas. -/
theorem oficina_no_capta (n : Nat) :
    (LiteralDeOperacion.pasiva, n) ∉ operacionesDeOficinaDeRepresentacion := by
  simp [operacionesDeOficinaDeRepresentacion]

/-! ## Art. 195: bienes recibidos en pago -/

/-- Qué corresponde con un bien recibido en dación en pago o adjudicación. -/
inductive EtapaDelBien where
  /-- "podrán ser conservados hasta por un año al valor de recepción"
  (Art. 195). -/
  | conservacion
  /-- "vencido este plazo, deberán ser enajenados en pública subasta" (Art. 195), y
  mientras no se vendan se provisionan. -/
  | subastaYProvision
  /-- "serán vendidos por la Superintendencia en subasta pública" (Art. 195). -/
  | ventaPorLaSuperintendencia
  deriving Repr, DecidableEq

/-- Art. 195: las entidades no pueden mantener esos bienes "por un período que
exceda de un año adicional al plazo de un año originalmente otorgado". Etapa
según los meses completos desde que se recibió. -/
def etapaDelBien (mesesDesdeLaRecepcion : Nat) : EtapaDelBien :=
  if mesesDesdeLaRecepcion < 12 then .conservacion
  else if mesesDesdeLaRecepcion < 24 then .subastaYProvision
  else .ventaPorLaSuperintendencia

/-- Art. 195: "la entidad financiera deberá constituir provisiones a razón de un
doceavo mensual del valor en libros, comenzando en el mes inmediato posterior al
del vencimiento del plazo". Provisión acumulada, sin pasar del valor en libros
(I-1432). -/
def provisionDelBien (valorEnLibros mesesDesdeLaRecepcion : Nat) : Nat :=
  min valorEnLibros (valorEnLibros * (mesesDesdeLaRecepcion - 12) / 12)

/-- En el primer año no hay provisión. -/
theorem primer_anio_sin_provision (v : Nat) {m : Nat} (h : m ≤ 12) : provisionDelBien v m = 0 := by
  simp [provisionDelBien, Nat.sub_eq_zero_of_le h]

/-- Cuando se acaba el segundo año, el bien está provisionado entero: el plazo
máximo y los doce doceavos terminan juntos. -/
theorem provision_completa_al_final (v : Nat) {m : Nat} (h : 24 ≤ m) : provisionDelBien v m = v := by
  simp only [provisionDelBien]
  apply Nat.min_eq_left
  rw [Nat.le_div_iff_mul_le (by omega)]
  exact Nat.mul_le_mul_left v (by omega)

/-- Un bien de US$ 120.000 a los quince meses: tres doceavos, US$ 30.000. -/
example : provisionDelBien (usd 120000) 15 = usd 30000 := by decide

end LeyesEcuador.CodigoMonetario
