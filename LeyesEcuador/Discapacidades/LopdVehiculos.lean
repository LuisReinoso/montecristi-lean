import LeyesEcuador.Basico

/-!
# Vehículos exentos de tributos (Ley Orgánica de las Personas con Discapacidad, Arts. 88 a 90 y 92 a 95)

Autor: Daniel Sánchez

La exención de tributos al comercio exterior, IVA e ICE en la importación o la
compra local de vehículos para personas con discapacidad: el tope del precio
FOB, la antigüedad del vehículo, la espera de cinco años entre dos
exenciones, la prohibición de transferir durante cuatro años, las
transferencias excepcionales y quién puede conducir.

Cuando el vehículo se transfiere antes de los cinco años se pagan los tributos
"proporcionales" al tiempo que falta. El modelo cuenta ese tiempo en meses del
plazo de sesenta; el mes en curso cuenta como transcurrido y el monto se
redondea hacia abajo (I-1618). La forma exacta del cálculo la remite la ley al
Código Orgánico de la Producción, Comercio e Inversiones, que el proyecto no
formaliza.

El Art. 91 (reliquidación) queda sin regla que se pueda calcular.
-/

namespace LeyesEcuador.Discapacidades

/-! ## Art. 88: tope del precio FOB -/

/-- El destino del vehículo. -/
inductive DestinoDelVehiculo where
  /-- Uso personal: lo conduce la persona con discapacidad o sirve para trasladarla. -/
  | personal
  /-- Transporte colectivo, importado por una persona jurídica sin fines de lucro
  dedicada a la atención de personas con discapacidad. -/
  | colectivo
  deriving DecidableEq, Repr

/-- Art. 88: vehículos para uso personal "cuyo precio FOB sea de hasta un monto
equivalente a sesenta salarios básicos unificados del trabajador en general";
de transporte colectivo, "cuyo precio FOB sea de hasta un monto equivalente a
ciento veinte salarios básicos unificados del trabajador en general". Número de
salarios básicos del tope. -/
def salariosDelTopeFOB : DestinoDelVehiculo → Nat
  | .personal => 60
  | .colectivo => 120

/-- Art. 88: "Cuando el valor FOB supere los montos establecidos en los incisos
anteriores no aplicará este beneficio." -/
def dentroDelTopeFOB (d : DestinoDelVehiculo) (precioFOB salarioBasico : Centavos) : Bool :=
  decide (precioFOB ≤ salariosDelTopeFOB d * salarioBasico)

/-- Con el salario básico de 2026 (US$ 482), el tope es US$ 28.920 para uso
personal y US$ 57.840 para transporte colectivo. Un centavo más y no hay
exención. -/
example : dentroDelTopeFOB .personal (usd 28920) (usd 482) = true ∧
    dentroDelTopeFOB .personal (usd 28920 + 1) (usd 482) = false ∧
    dentroDelTopeFOB .colectivo (usd 57840) (usd 482) = true := by decide

/-- El tope colectivo es el doble del personal. -/
theorem tope_colectivo_doble (s : Nat) :
    salariosDelTopeFOB .colectivo * s = 2 * (salariosDelTopeFOB .personal * s) := by
  simp only [salariosDelTopeFOB]; omega

/-! ## Arts. 88 a 90: autorización, antigüedad y nueva exención -/

/-- Art. 89: la importación "deberá ser autorizada por la autoridad aduanera,
previo el cumplimiento de los requisitos correspondientes, en el plazo máximo
de treinta (30) días". El Art. 90 fija el mismo plazo al Servicio de Rentas
Internas para la compra local: "en el plazo máximo de treinta (30) días". -/
def autorizacionATiempo (dias : Nat) : Bool := decide (dias ≤ 30)

/-- Art. 89: el vehículo importado goza de la exención "siempre que sea nuevo o
que su año modelo corresponda a los últimos tres años anteriores a la
importación. Para el cálculo de los años de antigüedad, se tomará en cuenta
exclusivamente el periodo comprendido entre el año modelo y el año de
embarque." El Art. 88 dice lo mismo: "El vehículo a importarse podrá ser nuevo
o de hasta tres años de fabricación." -/
def antiguedadAdmisible (anioModelo anioDeEmbarque : Nat) : Bool :=
  decide (anioDeEmbarque - anioModelo ≤ 3)

/-- Art. 90: en la compra local, la exención rige "siempre que sea nuevo". -/
def compraLocalAdmisible (esNuevo : Bool) : Bool := esNuevo

/-- Un modelo 2023 embarcado en 2026 entra; un modelo 2022, no. -/
example : antiguedadAdmisible 2023 2026 = true ∧ antiguedadAdmisible 2022 2026 = false := by
  decide

/-- Art. 89: el beneficiario "podrá acceder a una nueva exoneración una vez
transcurridos cinco años, contados a partir del levante de la declaración
aduanera de importación". El Art. 90 cuenta los cinco años "a partir de la
compra local", y el Art. 88 permite importar "por una sola vez cada cinco
años". Meses desde el levante o la compra. Art. 89: antes de los cinco años cabe otra si el
vehículo "haya sufrido un siniestro que signifique su pérdida total" y "previo el pago de los
tributos proporcionales por el tiempo que falte para completar el plazo de cinco años"
(`tributosProporcionales`). -/
def nuevaExencionPermitida (mesesDesdeLaAnterior : Nat) (perdidaTotalConTributosPagados : Bool) :
    Bool :=
  decide (60 ≤ mesesDesdeLaAnterior) || perdidaTotalConTributosPagados

example : nuevaExencionPermitida 24 false = false ∧ nuevaExencionPermitida 24 true = true := by
  decide

/-! ## Tributos proporcionales -/

/-- Los tributos que faltan para completar los cinco años (sesenta meses): la
parte de los tributos exonerados que corresponde a los meses que faltan, con
el mes en curso contado como transcurrido y redondeo hacia abajo (I-1618).
Después de los cinco años no se paga nada. -/
def tributosProporcionales (tributosExonerados : Centavos) (mesesTranscurridos : Nat) :
    Centavos :=
  tributosExonerados * (60 - min mesesTranscurridos 60) / 60

/-- Nunca se paga más de lo exonerado. -/
theorem proporcionales_le (t : Centavos) (m : Nat) : tributosProporcionales t m ≤ t := by
  unfold tributosProporcionales
  exact Nat.div_le_of_le_mul (Nat.mul_comm 60 t ▸ Nat.mul_le_mul_left t (Nat.sub_le 60 _))

/-- Cumplidos los cinco años no se paga nada. -/
theorem proporcionales_tras_cinco_anios (t : Centavos) {m : Nat} (h : 60 ≤ m) :
    tributosProporcionales t m = 0 := by
  simp [tributosProporcionales, Nat.min_eq_right h]

/-- Con US$ 12.000 exonerados y cuatro años cumplidos (48 meses), faltan doce
meses: se pagan US$ 2.400. -/
example : tributosProporcionales (usd 12000) 48 = usd 2400 := by decide

/-! ## Arts. 92, 93 y 95: prohibición de transferir y transferencias excepcionales -/

/-- Por qué se transfiere el vehículo. -/
inductive CausaDeTransferencia where
  /-- Transferencia ordinaria, del Art. 92. -/
  | ordinaria
  /-- Art. 93, numeral 1, y Art. 95: fallecimiento de la persona con discapacidad. -/
  | fallecimiento
  /-- Art. 93, numeral 2: pérdida total del vehículo asegurado. -/
  | perdidaTotal
  /-- Art. 93, numeral 3: imposibilidad económica emergente. -/
  | imposibilidadEconomica
  deriving DecidableEq, Repr

/-- Art. 92: el vehículo "no podrá ser objeto de enajenación". "Transcurrido el
plazo de cuatro años, contados desde la fecha de la importación o compra local
de los vehículos, podrán ser enajenados". Art. 93: "Excepcionalmente, podrá
transferirse el dominio del vehículo con anterioridad al plazo determinado en
esta Ley". En el numeral 3, la transferencia se pide "dentro del plazo de un
año, contado desde el levante de la importación o adquisición". -/
def transferenciaPermitida (c : CausaDeTransferencia) (mesesDesdeElLevante : Nat) : Bool :=
  match c with
  | .ordinaria => decide (48 ≤ mesesDesdeElLevante)
  | .fallecimiento => true
  | .perdidaTotal => true
  | .imposibilidadEconomica => decide (mesesDesdeElLevante ≤ 12)

/-- Arts. 92, 93 y 95: en todos los casos se pagan los tributos proporcionales
"por el tiempo restante para completar el plazo de cinco años". Cambia el
momento desde el que se cuenta: en la transferencia ordinaria y en la pérdida
total, desde la importación o la compra; en la imposibilidad económica,
"calculados desde la fecha de la presentación de la solicitud de
transferencia"; en el fallecimiento, "calculados desde la fecha del
fallecimiento de la persona con discapacidad". El modelo recibe los meses ya
contados hasta ese momento. -/
def tributosPorTransferencia (c : CausaDeTransferencia) (tributosExonerados : Centavos)
    (mesesHastaElHechoQueCuenta : Nat) : Option Centavos :=
  if transferenciaPermitida c mesesHastaElHechoQueCuenta then
    some (tributosProporcionales tributosExonerados mesesHastaElHechoQueCuenta)
  else none

/-- A los tres años no se puede vender el vehículo, salvo por una causa
excepcional. -/
example : tributosPorTransferencia .ordinaria (usd 12000) 36 = none ∧
    tributosPorTransferencia .perdidaTotal (usd 12000) 36 = some (usd 4800) := by decide

/-- La imposibilidad económica solo vale dentro del primer año. -/
example : transferenciaPermitida .imposibilidadEconomica 12 = true ∧
    transferenciaPermitida .imposibilidadEconomica 13 = false := by decide

/-- Art. 93, numeral 3: quien usa la causa de imposibilidad económica queda
"impedida de acogerse nuevamente a este beneficio, hasta que transcurra los
cinco años contados desde la fecha de levante de la importación o
adquisición". Es la misma espera que para una nueva exención. -/
theorem espera_tras_imposibilidad (m : Nat) :
    nuevaExencionPermitida m false = decide (60 ≤ m) := by simp [nuevaExencionPermitida]

/-- Art. 92: las autoridades levantan la prohibición de enajenar "en un plazo
máximo de sesenta días contados desde que se efectúe la solicitud". -/
def levantamientoATiempo (diasDesdeLaSolicitud : Nat) : Bool := decide (diasDesdeLaSolicitud ≤ 60)

/-! ## Art. 94: quién conduce -/

/-- Quién conduce un vehículo exento de uso particular. -/
inductive Conductor where
  /-- La persona con discapacidad beneficiaria. -/
  | beneficiario
  /-- Un pariente por consanguinidad del grado dado. -/
  | consanguineo (grado : Nat)
  /-- Un pariente por afinidad del grado dado. -/
  | afin (grado : Nat)
  /-- Una persona ajena al núcleo familiar que tiene a su cargo a la persona con
  discapacidad; el dato dice si esta va en el vehículo. -/
  | terceroACargo (personaABordo : Bool)
  /-- Otra persona en una emergencia; el dato dice si está justificada. -/
  | emergencia (justificada : Bool)
  deriving DecidableEq, Repr

/-- Art. 94: el vehículo "deberá ser conducidos por la persona con discapacidad
beneficiaria de la exoneración". Excepcionalmente, por miembros del núcleo
familiar "comprendidos hasta el segundo grado de consanguinidad y primero de
afinidad"; por un tercero "siempre que justifique que la persona con
discapacidad se encuentra bajo su protección, cuidado o relación de
dependencia y que la persona con discapacidad se encuentre en el vehículo"; o
en emergencias "debidamente justificadas y comprobables de ser el caso". -/
def conductorAutorizado : Conductor → Bool
  | .beneficiario => true
  | .consanguineo g => decide (1 ≤ g ∧ g ≤ 2)
  | .afin g => decide (g = 1)
  | .terceroACargo aBordo => aBordo
  | .emergencia justificada => justificada

/-- Un hermano (segundo grado) puede conducir; un primo (cuarto) no; un cuñado
(segundo de afinidad) tampoco. -/
example : conductorAutorizado (.consanguineo 2) = true ∧
    conductorAutorizado (.consanguineo 4) = false ∧
    conductorAutorizado (.afin 2) = false := by decide

/-- Un tercero a cargo solo conduce con la persona con discapacidad a bordo. -/
theorem tercero_solo_con_la_persona :
    conductorAutorizado (.terceroACargo false) = false := rfl

end LeyesEcuador.Discapacidades
