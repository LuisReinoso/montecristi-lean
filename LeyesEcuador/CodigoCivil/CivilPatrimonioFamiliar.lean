import LeyesEcuador.CodigoCivil.Parentesco
import LeyesEcuador.CodigoCivil.Nulidad

/-!
# Patrimonio familiar: efectos, cuantía, trámite y extinción (Código Civil, Arts. 839 a 858)

Autor: Daniel Sánchez

> Art. 843: "La cuantía de los bienes que integren el patrimonio familiar, no puede exceder de cuarenta y
> ocho mil dólares de los Estados Unidos de América, como base, y de un adicional de cuatro mil dólares
> de los Estados Unidos de América por cada hijo."

Los montos están en centavos y se redondean hacia abajo (I-01). Quién puede constituirlo está en el módulo
del usufructo (Arts. 835 a 837), que usa el límite de este módulo para la vivienda del cónyuge sobreviviente
(Art. 834).

Lean prueba que lo que se constituye por leyes especiales y lo que se puede ampliar no pasan juntos del
límite (Arts. 843 y 848), que cada hijo lo sube en US$ 4.000 y que un acreedor con título frena la
autorización hasta que se le pague o asegure (Art. 847).
-/

namespace LeyesEcuador.CodigoCivil.PatrimonioFamiliar

open LeyesEcuador.CodigoCivil

/-! ## Arts. 839 a 841: qué se puede hacer con los bienes -/

/-- Lo que se quiere hacer con un bien del patrimonio familiar. -/
inductive Acto where
  /-- Venta o donación por el dueño, sin crédito de por medio. -/
  | enajenacion
  | embargoOrdinario
  | hipotecaOrdinaria
  /-- Ejecución de los créditos de vivienda del Art. 465, inciso sexto, del Código Orgánico Monetario y
  Financiero. -/
  | ejecucionDeCreditoDeVivienda
  /-- Venta por el deudor en mora de esos créditos: si se comprobó que no puede pagar de otro modo y si la
  entidad acreedora la autoriza. -/
  | ventaDelDeudorEnMora (sinOtroMedioDePago autorizaLaAcreedora : Bool)
  /-- Servidumbre anterior al patrimonio, o forzosa y legal. -/
  | servidumbrePreestablecidaOLegal
  | servidumbreVoluntariaNueva
  /-- Art. 840: división, comodato, sociedad, renta vitalicia o anticresis fuera de las reglas del Título. -/
  | divisionComodatoSociedadRentaOAnticresis
  /-- Art. 841: arriendo; dice si el juez calificó la necesidad o conveniencia. -/
  | arriendo (calificadoPorElJuez : Bool)
  deriving DecidableEq, Repr

/-- Art. 839: los bienes "son inalienables y no están sujetos a embargo ni gravamen real, excepto el caso de las
ejecuciones que se realicen para el cobro de los créditos a que se refiere el sexto inciso del Artículo 465 del
Código Orgánico Monetario y Financiero, el de las servidumbres preestablecidas y las que llegaren a ser forzosas y
legales." El deudor en mora puede vender, "en cuyo caso, la entidad acreedora podrá autorizar la enajenación total o
parcial del inmueble, sin necesidad de licencia judicial." Art. 840: "Tampoco podrán dichos bienes ser objeto de
división, comodato, sociedad, renta vitalicia, ni anticresis, sino de acuerdo con este Título." Art. 841: el arriendo
cabe "En los casos de necesidad o conveniencia calificados por el juez". -/
def actoPermitido : Acto → Bool
  | .ejecucionDeCreditoDeVivienda | .servidumbrePreestablecidaOLegal => true
  | .ventaDelDeudorEnMora sinOtroMedio autoriza => sinOtroMedio && autoriza
  | .arriendo calificado => calificado
  | _ => false

example : actoPermitido .embargoOrdinario = false ∧ actoPermitido (.ventaDelDeudorEnMora true false) = false ∧
    actoPermitido (.arriendo true) = true := by decide

/-! ## Art. 842: administración -/

/-- Quién administra. -/
inductive Administrador where
  | ambosConyuges
  | elOtroConyuge
  /-- El que nombran los beneficiarios mayores y los curadores de los menores. -/
  | elNombradoPorLosBeneficiarios
  /-- El que nombra el juez a pedido de la mayoría. -/
  | elNombradoPorElJuez
  | elDesignadoPorElInstituyente
  deriving DecidableEq, Repr

/-- Art. 842: administran los cónyuges "si ambos lo han constituido". "En caso de muerte o de impedimento legal de uno
de los cónyuges, le reemplazará el otro, y a falta de ambos, el administrador que nombraren los beneficiarios mayores de
edad y el curador o curadores". El juez nombra administrador "cuando la mayoría de los que deben aprovechar de la cosa
común, así lo determinare": más de la mitad de todos los beneficiarios (I-1524). Art. 842: "La administración del
patrimonio familiar instituido por un célibe, corresponderá a la persona que designare el instituyente, quien podrá
designarse a sí mismo." -/
def administrador (instituyenteCelibe puedeUno puedeOtro : Bool) (beneficiarios pidenAlJuez : Nat) : Administrador :=
  if beneficiarios < 2 * pidenAlJuez then .elNombradoPorElJuez
  else if instituyenteCelibe then .elDesignadoPorElInstituyente
  else if puedeUno && puedeOtro then .ambosConyuges
  else if puedeUno || puedeOtro then .elOtroConyuge
  else .elNombradoPorLosBeneficiarios

example : administrador false true false 4 2 = .elOtroConyuge ∧ administrador false true true 4 3 = .elNombradoPorElJuez ∧
    administrador false false false 4 0 = .elNombradoPorLosBeneficiarios ∧
    administrador true true false 4 0 = .elDesignadoPorElInstituyente := by decide

/-! ## Arts. 843 y 848: cuantía -/

/-- Art. 843: cuarenta y ocho mil dólares "como base", y "un adicional de cuatro mil dólares de los Estados Unidos de
América por cada hijo." Cuentan todos los hijos (I-1533). -/
def limite (hijos : Nat) : Nat := usd 48000 + usd 4000 * hijos

theorem cada_hijo_suma_cuatro_mil (n : Nat) : limite (n + 1) = limite n + usd 4000 := by
  simp only [limite, usd]
  omega

example : limite 0 = usd 48000 ∧ limite 3 = usd 60000 := by decide

/-- Art. 843: "La cuantía del patrimonio familiar establecida por leyes especiales se imputará a las sumas fijadas en
el inciso anterior." Art. 848: si los bienes valen menos que el máximo, "se podrá posteriormente ampliar hasta
completar su límite". Lo que todavía se puede constituir. -/
def margenParaAmpliar (hijos yaConstituido porLeyesEspeciales : Nat) : Nat :=
  limite hijos - yaConstituido - porLeyesEspeciales

theorem no_se_pasa_del_limite (h y e : Nat) (hy : y + e ≤ limite h) :
    y + e + margenParaAmpliar h y e = limite h := by
  simp only [margenParaAmpliar]
  omega

example : margenParaAmpliar 2 (usd 30000) (usd 20000) = usd 6000 := by decide

/-! ## Arts. 844 a 847 y 858: validez y trámite -/

/-- Lo que se prueba ante el juez. -/
structure Solicitud where
  /-- Embargados, hipotecados, en litigio, en anticresis o en poder de un tercero con título inscrito. -/
  bienesConCargas : Bool
  valor : Nat
  hijos : Nat
  /-- Art. 846: días de publicación en un periódico. -/
  diasDePublicacion : Nat
  /-- Art. 846: días de carteles en la parroquia. -/
  diasDeCarteles : Nat
  /-- Art. 847: se opone un acreedor con suficiente título. -/
  seOponeUnAcreedor : Bool
  deudaCanceladaOAsegurada : Bool
  deriving DecidableEq, Repr

/-- Art. 845: se justifica "Que los bienes no estén embargados, hipotecados, en litigio, anticresis o en poder de tercer
poseedor con título inscrito" y "Que su valor no exceda del determinado en el Art. 843." Art. 846: "Esta publicación se
hará durante tres días, y, además, se fijarán carteles durante diez días, en la parroquia". Art. 847: si se opone un
acreedor con suficiente título, "el juez no concederá la autorización judicial mientras el instituyente o
instituyentes no cancelaren la obligación o aseguraren suficientemente el pago." -/
def cabeAutorizar (s : Solicitud) : Bool :=
  !s.bienesConCargas && decide (s.valor ≤ limite s.hijos) && decide (3 ≤ s.diasDePublicacion) &&
    decide (10 ≤ s.diasDeCarteles) && (!s.seOponeUnAcreedor || s.deudaCanceladaOAsegurada)

theorem el_acreedor_frena (s : Solicitud) (h : s.seOponeUnAcreedor = true)
    (h' : s.deudaCanceladaOAsegurada = false) : cabeAutorizar s = false := by
  simp [cabeAutorizar, h, h']

/-- Una casa de US$ 55.000 cabe con dos hijos y no con uno. -/
example : cabeAutorizar ⟨false, usd 55000, 2, 3, 10, false, false⟩ = true ∧
    cabeAutorizar ⟨false, usd 55000, 1, 3, 10, false, false⟩ = false ∧
    cabeAutorizar ⟨false, usd 55000, 2, 3, 9, false, false⟩ = false := by decide

/-- Art. 844: "Para la validez del acto se requiere: 1. Autorización del juez competente;" y que la escritura, con la
sentencia inserta, "se inscriba en el registro de gravámenes de la propiedad del cantón". Art. 858: el que no se
constituye según el Título "no tendrá valor legal. Esta disposición no comprende al seguro de desgravamen establecido
por el Instituto Ecuatoriano de Seguridad Social." -/
def tieneValorLegal (autorizacionJudicial sentenciaInserta inscrita esSeguroDeDesgravamen : Bool) : Bool :=
  esSeguroDeDesgravamen || (autorizacionJudicial && sentenciaInserta && inscrita)

/-! ## Art. 849: beneficiarios -/

/-- Quién se propone como beneficiario. -/
inductive Beneficiario where
  | conyuge
  | hijo (edad : Nat) (incapaz : Bool)
  /-- Descendiente que no es hijo: grado de consanguinidad. -/
  | descendiente (grado : Nat)
  | otro
  deriving DecidableEq, Repr

/-- Art. 849: se establece "en beneficio de los cónyuges, de los hijos menores de edad, de los mayores de edad incapaces,
y de los descendientes hasta el segundo grado de consanguinidad." Garantiza también a los que "llegaren a existir
posteriormente." El hijo mayor de edad y capaz no entra (I-1534). -/
def puedeSerBeneficiario : Beneficiario → Bool
  | .conyuge => true
  | .hijo e incapaz => !esMayorDeEdad e || incapaz
  | .descendiente g => decide (g ≤ 2)
  | .otro => false

/-- El nieto entra; el bisnieto y el hijo mayor capaz, no. -/
example : puedeSerBeneficiario (.hijo 25 false) = false ∧ puedeSerBeneficiario (.hijo 25 true) = true ∧
    puedeSerBeneficiario (.descendiente nietoYAbuelo.grado) = true ∧
    puedeSerBeneficiario (.descendiente (Consanguinidad.mk 3 0).grado) = false := by decide

/-! ## Art. 850: acción de acreedores y alimentarios -/

/-- Art. 850: los acreedores y las personas a quienes el instituyente deba alimentos "podrán ejercer en contra de éste,
acción rescisoria, dentro del plazo de prescripción que se contará desde la inscripción de la escritura." El plazo es el
cuadrienio de la rescisión, contado desde la inscripción (I-1535). Meses desde la inscripción. -/
def accionRescisoriaATiempo (mesesDesdeLaInscripcion : Nat) : Bool := rescisionOportuna mesesDesdeLaInscripcion

example : accionRescisoriaATiempo 47 = true ∧ accionRescisoriaATiempo 48 = false := by decide

/-! ## Arts. 851 y 854 a 856: extinción y tributos -/

/-- Hechos que miran a la extinción. -/
structure Situacion where
  constituyenteCelibe : Bool
  todosLosBeneficiariosFallecieron : Bool
  terminoElMatrimonio : Bool
  acuerdoDeLosConyuges : Bool
  /-- Hijo o nieto de uno o ambos con derecho a ser beneficiario. -/
  hayHijoONietoConDerecho : Bool
  subrogacionAutorizada : Bool
  deriving DecidableEq, Repr

/-- Art. 851: se extingue por "El fallecimiento de todos los beneficiarios, si el constituyente es célibe"; "La
terminación del estado de matrimonio, siempre que hubieren fallecido los beneficiarios"; "El acuerdo entre los cónyuges
si no existiere algún hijo o nieto de uno de ellos o de ambos, que tuviere derecho a ser beneficiario"; y "La subrogación
por otro patrimonio que podrá ser autorizada por el juez o el notario o notaria". -/
def seExtingue (s : Situacion) : Bool :=
  (s.constituyenteCelibe && s.todosLosBeneficiariosFallecieron) ||
    (s.terminoElMatrimonio && s.todosLosBeneficiariosFallecieron) ||
    (s.acuerdoDeLosConyuges && !s.hayHijoONietoConDerecho) || s.subrogacionAutorizada

/-- El divorcio por sí solo no lo extingue. -/
example : seExtingue ⟨false, false, true, false, true, false⟩ = false ∧
    seExtingue ⟨false, false, false, true, true, false⟩ = false ∧
    seExtingue ⟨false, false, false, true, false, false⟩ = true := by decide

/-- Art. 854: "Para la constitución del patrimonio familiar no se pagará el impuesto de alcabala, y tanto el notario como
el registrador de la propiedad cobrarán únicamente la mitad de los derechos que les asigne la ley para casos
similares." -/
def costoDeConstituir (_alcabala derechosNotariales derechosDeRegistro : Nat) : Nat :=
  derechosNotariales / 2 + derechosDeRegistro / 2

example : costoDeConstituir (usd 480) (usd 200) (usd 100) = usd 150 := by decide

/-- Art. 855: fallecidos los instituyentes, no se recauda el impuesto hereditario "sino en los casos de extinción del
mismo". Art. 856: mientras subsista, los bienes "estarán exentos de impuestos, salvo el gravamen a la propiedad predial".
Impuestos que se cobran. -/
def impuestosCobrables (predial hereditario otros : Nat) (subsiste : Bool) : Nat :=
  if subsiste then predial else predial + hereditario + otros

theorem subsistiendo_solo_el_predial (p h o : Nat) : impuestosCobrables p h o true = p := rfl

end LeyesEcuador.CodigoCivil.PatrimonioFamiliar
