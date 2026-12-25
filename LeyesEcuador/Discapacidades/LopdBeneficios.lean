import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.AtencionPrioritaria
import LeyesEcuador.Discapacidades.LopdInclusionLaboral

/-!
# Tarifas preferenciales, exenciones y rebajas (Ley Orgánica de las Personas con Discapacidad, Arts. 41, 63, 69, 81 a 83, 85 a 87, 96 a 98)

Autor: Daniel Sánchez

La exoneración del impuesto a la renta, la devolución del IVA, la exención del
impuesto predial, las tarifas de espectáculos y transporte, las rebajas en los
servicios básicos, el descuento en formación continua, el crédito del BIESS y
las unidades de transporte accesibles.

La ley de 2012 graduaba varios de estos beneficios según el porcentaje de
discapacidad. La ley vigente da el mismo porcentaje a todas las personas que
tienen medidas de acción afirmativa, es decir desde el nivel moderado (Art. 13,
I-1601), sin graduarlo.

El Art. 47, numeral 3, de la Constitución garantiza rebajas en los servicios
públicos y en los servicios privados de transporte y espectáculos. La ley da
rebajas también en servicios privados que la Constitución no nombra:
internet, telefonía móvil y televisión pagada (Art. 97).

Quedan sin regla que se pueda calcular el Art. 84 (patente municipal: el
descuento lo fija cada gobierno autónomo) y el Art. 91 (reliquidación).

Las lecturas que el texto no fija son I-1612 a I-1616 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.Discapacidades

open Constitucion

/-! ## Art. 81: impuesto a la renta -/

/-- Art. 81: "Los ingresos de las personas con discapacidad están exonerados
hasta por un monto equivalente al doble de la fracción básica gravada con
tarifa cero de impuesto a la renta." La fracción básica es un dato de la
tabla del impuesto a la renta. -/
def ingresoExonerado (ingreso fraccionBasica : Centavos) : Centavos :=
  min ingreso (2 * fraccionBasica)

/-- Lo que queda gravado después de la exoneración. -/
def ingresoGravado (ingreso fraccionBasica : Centavos) : Centavos :=
  ingreso - ingresoExonerado ingreso fraccionBasica

/-- Lo exonerado más lo gravado es el ingreso. -/
theorem exonerado_mas_gravado (i f : Nat) :
    ingresoExonerado i f + ingresoGravado i f = i := by
  show min i (2 * f) + (i - min i (2 * f)) = i
  omega

/-- Art. 81: "La persona en calidad de sustituta, acreditada como tal, podrá
beneficiarse hasta por el mismo monto señalado en el párrafo anterior, siempre
y cuando la persona con discapacidad no ejerza el referido derecho." Recibe si
la persona con discapacidad ya ejerce la exoneración. -/
def exoneracionDeLaSustituta (ingreso fraccionBasica : Centavos)
    (personaConDiscapacidadLaEjerce : Bool) : Centavos :=
  if personaConDiscapacidadLaEjerce then 0 else ingresoExonerado ingreso fraccionBasica

/-- La exoneración no se usa dos veces por la misma persona con discapacidad. -/
theorem una_sola_exoneracion (i f : Nat) : exoneracionDeLaSustituta i f true = 0 := rfl

/-- Con una fracción básica de US$ 12.081, quedan exonerados hasta US$
24.162. -/
example : ingresoExonerado (usd 30000) (usd 12081) = usd 24162 := by decide

/-! ## Art. 82: devolución del IVA -/

/-- Art. 82: "La base imponible máxima de consumo mensual a la que se aplicará
el valor a devolver será de hasta dos salarios básicos unificados del
trabajador, vigentes al primero de enero del año en que se efectúo la
adquisición". -/
def baseMaximaDeDevolucion (salarioBasico : Centavos) : Centavos := 2 * salarioBasico

/-- Art. 82: "El impuesto al valor agregado pagado en adquisiciones locales,
para uso personal y exclusivo, de cualquiera de los bienes listados en los
números del 1 al 8 del artículo 96 de esta ley, no tendrá límite en cuanto al
monto de su reintegro." Recibe las compras del mes de primera necesidad y las
de bienes del Art. 96, la tarifa del IVA (dato de la Ley de Régimen
Tributario Interno) y el salario básico. -/
def ivaADevolver (comprasDePrimeraNecesidad comprasDeBienesDelArt96 : Centavos)
    (tarifaIva : Nat) (salarioBasico : Centavos) : Centavos :=
  porcentaje tarifaIva (min comprasDePrimeraNecesidad (baseMaximaDeDevolucion salarioBasico))
    + porcentaje tarifaIva comprasDeBienesDelArt96

/-- Con el salario básico de 2026 (US$ 482) y el IVA del 15 %, el tope mensual
de las compras de primera necesidad es US$ 964 y la devolución máxima por ellas,
US$ 144,60. -/
example : ivaADevolver (usd 2000) 0 15 (usd 482) = 14460 := by decide

/-- Las compras de primera necesidad tienen tope; las del Art. 96 no. -/
theorem tope_primera_necesidad (c t s : Nat) :
    ivaADevolver c 0 t s ≤ porcentaje t (2 * s) := by
  show (min c (2 * s)) * t / 100 + 0 * t / 100 ≤ (2 * s) * t / 100
  have : min c (2 * s) * t ≤ 2 * s * t := Nat.mul_le_mul_right t (Nat.min_le_right c (2 * s))
  have : min c (2 * s) * t / 100 ≤ 2 * s * t / 100 := Nat.div_le_div_right this
  simp only [Nat.zero_mul, Nat.zero_div, Nat.add_zero]
  exact this

/-- Art. 82: el reintegro se hará "en un tiempo no mayor a noventa días de
presentada su solicitud." Después de ese término se deben intereses. -/
def devolucionConIntereses (diasDesdeLaSolicitud : Nat) : Bool := 90 < diasDesdeLaSolicitud

/-- Art. 82: "En el caso en que esta devolución indebida se haya generado por
consumos de bienes o servicios distintos a los de primera necesidad o que
dichos bienes o servicios no sean para su uso y consumo personal, se cobrará
una multa del cien por ciento adicional sobre dichos valores". Lo que se
reintegra: el valor devuelto indebidamente y la multa. -/
def reintegroPorDevolucionIndebida (devueltoIndebidamente : Centavos)
    (porConsumosNoPermitidos : Bool) : Centavos :=
  devueltoIndebidamente + (if porConsumosNoPermitidos then devueltoIndebidamente else 0)

theorem reintegro_doble (v : Nat) : reintegroPorDevolucionIndebida v true = 2 * v := by
  show v + v = 2 * v
  omega

/-! ## Art. 96: importación de bienes -/

/-- Art. 96: "Las personas con discapacidad y las personas jurídicas
encargadas de su atención, podrán realizar importaciones de bienes para su uso
exclusivo, exentas del pago de tributos al comercio exterior". La lista tiene
diez números; el último es "Los demás que disponga el reglamento de esta Ley."
Recibe el número del bien en la lista. -/
def bienExentoDeImportacion (numero : Nat) : Bool := 1 ≤ numero && numero ≤ 10

/-- Art. 82: los bienes "listados en los números del 1 al 8 del artículo 96 de
esta ley" no tienen límite de reintegro del IVA. -/
def bienSinLimiteDeReintegro (numero : Nat) : Bool := 1 ≤ numero && numero ≤ 8

/-- Los bienes sin límite de reintegro son parte de los exentos del Art. 96;
los números 9 y 10 no. -/
theorem sin_limite_son_exentos (n : Nat) (h : bienSinLimiteDeReintegro n = true) :
    bienExentoDeImportacion n = true := by
  simp only [bienSinLimiteDeReintegro, bienExentoDeImportacion, Bool.and_eq_true,
    decide_eq_true_eq] at *
  omega

example : bienSinLimiteDeReintegro 9 = false ∧ bienExentoDeImportacion 9 = true := ⟨rfl, rfl⟩

/-! ## Art. 83: impuesto predial -/

/-- Art. 83: "tendrán la exención del cincuenta por ciento del pago neto del
título de predios urbanos." Y: "Esta exención se aplicará sobre un solo
inmueble con un avalúo máximo de quinientos salarios básicos unificados del
trabajador en general. En caso de superar este valor, se cancelará un
proporcional al excedente." Si el avalúo pasa del tope, la exención se aplica
a la parte del impuesto que corresponde a los quinientos salarios básicos y el
resto se paga entero (I-1612). -/
def parteExentaDelPredial (impuesto avaluo salarioBasico : Nat) : Nat :=
  if avaluo ≤ 500 * salarioBasico then impuesto else impuesto * (500 * salarioBasico) / avaluo

/-- Lo que se paga del impuesto predial: el impuesto menos la mitad de la
parte exenta. -/
def predialAPagar (impuesto avaluo salarioBasico : Nat) : Nat :=
  impuesto - parteExentaDelPredial impuesto avaluo salarioBasico * 50 / 100

/-- La parte exenta nunca pasa del impuesto. -/
theorem parte_exenta_le (i a s : Nat) : parteExentaDelPredial i a s ≤ i := by
  unfold parteExentaDelPredial
  split
  · exact Nat.le_refl i
  · rename_i h
    apply Nat.div_le_of_le_mul
    have : 500 * s ≤ a := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left i this) (Nat.le_of_eq (Nat.mul_comm i a))

/-- Nunca se paga menos de la mitad del impuesto ni más del impuesto. -/
theorem predial_entre_mitad_y_total (i a s : Nat) :
    i - i / 2 ≤ predialAPagar i a s ∧ predialAPagar i a s ≤ i := by
  have h := parte_exenta_le i a s
  unfold predialAPagar
  omega

/-- Avalúo de US$ 100.000 con el salario básico de 2026 (tope US$ 241.000):
un impuesto de US$ 300 se paga a medias. -/
example : predialAPagar (usd 300) (usd 100000) (usd 482) = usd 150 := by decide

/-- Avalúo de US$ 482.000, el doble del tope: la exención cubre la mitad del
impuesto, y se paga el 75 %. -/
example : predialAPagar (usd 400) (usd 482000) (usd 482) = usd 300 := by decide

/-! ## Arts. 85 a 87: tasas, espectáculos y transporte -/

/-- Art. 85: "Las personas con discapacidad se encuentran exentas del pago de
las tasas o tarifas por servicios notariales, consulares y de registro civil,
identificación y cedulación, así como por la obtención de su pasaporte." -/
def tasaAPagar (tasa : Centavos) (conDiscapacidad : Bool) : Centavos :=
  if conDiscapacidad then 0 else tasa

/-- Art. 86: "Las personas con discapacidad tendrán una exoneración del
cincuenta por ciento en las tarifas de los espectáculos culturales,
deportivos, artísticos, educativos, recreativos y de entretenimiento de
carácter público y privado." -/
def tarifaDeEspectaculo (tarifaRegular : Centavos) : Centavos :=
  tarifaRegular - porcentaje 50 tarifaRegular

/-- Art. 87: "Las personas con discapacidad pagarán una tarifa preferencial
del cincuenta por ciento de la tarifa regular en los servicios de transporte
terrestre público y comercial, urbano, parroquial o interprovincial; así como,
en los servicios de transporte aéreo nacional, fluvial, marítimo y
ferroviario." Si la mitad no es un centavo exacto, se redondea a favor de la
persona (I-1613). -/
def tarifaDeTransporte (tarifaRegular : Centavos) : Centavos := porcentaje 50 tarifaRegular

/-- El pasaje urbano de US$ 0,45 queda en 22 centavos. -/
example : tarifaDeTransporte 45 = 22 := by decide

/-- El transporte nacional cuesta, al centavo, a lo sumo la mitad. -/
theorem transporte_mitad (t : Nat) : 2 * tarifaDeTransporte t ≤ t := by
  show 2 * (t * 50 / 100) ≤ t
  omega

/-- El espectáculo cuesta a lo sumo la mitad más medio centavo (I-1613). -/
theorem espectaculo_mitad (t : Nat) : 2 * tarifaDeEspectaculo t ≤ t + 1 := by
  show 2 * (t - t * 50 / 100) ≤ t + 1
  omega

/-- Art. 87: "En el caso del transporte aéreo en rutas internacionales, la
tarifa aplicable será la prevista en la Ley, los acuerdos y los convenios
respectivos, la misma que no será menor al veinticinco por ciento de la tarifa
regular." Leída al pie de la letra, es un piso para la tarifa y no un
descuento mínimo (I-1614). -/
def tarifaInternacionalAdmisible (tarifa tarifaRegular : Centavos) : Bool :=
  alMenos 25 100 tarifa tarifaRegular

/-- Al pie de la letra, cobrar la tarifa regular completa cumple la regla de
este artículo: por sí solo no garantiza ningún descuento. -/
theorem tarifa_regular_admisible (t : Nat) : tarifaInternacionalAdmisible t t = true := by
  simp only [tarifaInternacionalAdmisible, alMenos, decide_eq_true_eq]
  omega

/-- Art. 87: la tarifa internacional que se cobra. "La prevista en la Ley" es hoy la de la
Ley Orgánica de Aviación Civil, Art. 127 (R.O.-6S. 382, 2-X-2026): cincuenta por
ciento de descuento en todas las tarifas aéreas (I-1623). Es la misma cuenta del
transporte nacional. -/
def tarifaInternacional (tarifaRegular : Centavos) : Centavos := tarifaDeTransporte tarifaRegular

/-- El descuento respeta el piso del veinticinco por ciento del Art. 87. El centavo
suelto queda fuera por el redondeo. -/
theorem descuento_respeta_el_piso (t : Nat) (h : 2 ≤ t) :
    tarifaInternacionalAdmisible (tarifaInternacional t) t = true := by
  simp only [tarifaInternacionalAdmisible, alMenos, decide_eq_true_eq]
  show t * 25 ≤ t * 50 / 100 * 100
  omega

/-- Un pasaje internacional de US$ 800 cuesta US$ 400. -/
example : tarifaInternacional (usd 800) = usd 400 := by decide

/-- Las tarifas de transporte y espectáculos son rebajas que la Constitución
exige también en los servicios privados (Art. 47, numeral 3). -/
theorem rebajas_exigidas_por_la_constitucion :
    tieneRebajaPorDiscapacidad .transportePrivado = true ∧
      tieneRebajaPorDiscapacidad .espectaculoPrivado = true := ⟨rfl, rfl⟩

/-! ## Arts. 97 y 98: servicios básicos -/

/-- Los servicios del Art. 97. -/
inductive ServicioBasico where
  | aguaYAlcantarillado
  | energiaElectrica
  | telefoniaFija
  | telefoniaMovil
  | internet
  | television
  deriving Repr, DecidableEq

/-- Art. 97, numerales 1, 2, 4, 5 y 6: rebaja "del cincuenta por ciento" en
agua y alcantarillado, energía eléctrica, telefonía móvil, internet y
televisión. Numeral 3: "El servicio de telefonía fija estará considerado
dentro de las tarifas populares y de conformidad con la regulación vigente."
Sin porcentaje fijo, la rebaja de la telefonía fija se recibe como dato. -/
def porcentajeDeRebaja (tarifaPopularFija : Nat) : ServicioBasico → Nat
  | .telefoniaFija => tarifaPopularFija
  | _ => 50

/-- Art. 97: "Los descuentos se aplicarán únicamente para el inmueble donde
fije su domicilio permanente la persona con discapacidad y exclusivamente a
una cuenta por servicio." Valor a pagar de una cuenta. -/
def pagoDelServicio (s : ServicioBasico) (consumo : Centavos) (enSuDomicilio
    primeraCuenta : Bool) (tarifaPopularFija : Nat) : Centavos :=
  if enSuDomicilio && primeraCuenta then
    consumo - porcentaje (porcentajeDeRebaja tarifaPopularFija s) consumo
  else consumo

example : pagoDelServicio .energiaElectrica (usd 40) true true 0 = usd 20 := by decide
example : pagoDelServicio .energiaElectrica (usd 40) true false 0 = usd 40 := by decide
example : pagoDelServicio .internet (usd 30) false true 0 = usd 30 := by decide

/-- Internet, telefonía móvil y televisión pagada que prestan empresas privadas
son servicios privados que no son de transporte ni espectáculos: la
Constitución no exige rebaja en ellos, y la ley la da. -/
example : tieneRebajaPorDiscapacidad .otroPrivado = false ∧
    porcentajeDeRebaja 0 .internet = 50 := ⟨rfl, rfl⟩

/-- Art. 98: las personas jurídicas sin fines de lucro acreditadas "tendrán
una exoneración del cincuenta por ciento del valor del consumo mensual de
energía eléctrica, agua potable y alcantarillado sanitario y telefonía fija."
Sin internet, telefonía móvil ni televisión. -/
def rebajaPersonaJuridica : ServicioBasico → Nat
  | .aguaYAlcantarillado => 50
  | .energiaElectrica => 50
  | .telefoniaFija => 50
  | _ => 0

/-- En agua y luz, la persona jurídica tiene la misma rebaja que la persona
con discapacidad. -/
theorem juridica_igual_en_agua_y_luz (f : Nat) :
    rebajaPersonaJuridica .aguaYAlcantarillado = porcentajeDeRebaja f .aguaYAlcantarillado ∧
      rebajaPersonaJuridica .energiaElectrica = porcentajeDeRebaja f .energiaElectrica :=
  ⟨rfl, rfl⟩

/-! ## Art. 41: formación continua -/

/-- Art. 41: "La persona con discapacidad tendrá un descuento del veinticinco
por ciento del valor total del curso de formación continua. Lo mismo aplicará
para certificaciones por competencias." -/
def valorDelCurso (valorTotal : Centavos) : Centavos := valorTotal - porcentaje 25 valorTotal

example : valorDelCurso (usd 400) = usd 300 := by decide

/-! ## Art. 63: crédito hipotecario del BIESS -/

/-- Art. 63: "El Banco del Instituto Ecuatoriano de Seguridad Social, otorgará
créditos hipotecarios con la reducción del cincuenta por ciento el tiempo de
las aportaciones necesarias para tener acceso a los mismos. En este caso, no
se exigirá como requisito que las aportaciones sean continuas." Con un número
impar, la mitad se redondea a favor de la persona (I-1615). -/
def aportacionesParaHipotecario (exigidasEnGeneral : Nat) : Nat := exigidasEnGeneral / 2

/-- Si el BIESS exige 36 aportaciones, a la persona con discapacidad le
bastan 18; si exige 37, también 18. -/
example : aportacionesParaHipotecario 36 = 18 := by decide
example : aportacionesParaHipotecario 37 = 18 := by decide

/-! ## Art. 69: unidades de transporte accesibles -/

/-- Art. 69: se exigirá "que al menos el cuatro por ciento de unidades por
cooperativa de transporte público urbano intracantonal, intercantonal,
interprovincial e internacional que circula en el territorio nacional y de
cooperativas de transporte particular que presten servicios de
transportación, cuenten con las adecuaciones y adaptaciones técnicas
necesarias para transportar a personas con discapacidad o con movilidad
reducida". Sin redondear (I-1616). -/
def cooperativaCumpleUnidadesAccesibles (unidades accesibles : Nat) : Bool :=
  alMenos 4 100 accesibles unidades

/-- Es el mismo cuatro por ciento del cupo laboral del Art. 52: una
cooperativa necesita tantas unidades accesibles como personas con
discapacidad necesita un empleador obligado con el mismo número de
trabajadores. -/
theorem mismo_cuatro_por_ciento (u a : Nat) :
    cooperativaCumpleUnidadesAccesibles u a = decide (minimoDelCupo u ≤ a) :=
  alMenos_cuatro_iff a u

/-- Una cooperativa de 30 unidades necesita dos accesibles. -/
example : cooperativaCumpleUnidadesAccesibles 30 1 = false := by decide
example : cooperativaCumpleUnidadesAccesibles 30 2 = true := by decide

end LeyesEcuador.Discapacidades
