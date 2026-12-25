import LeyesEcuador.Basico

/-!
# Campaña, gasto electoral y aportes (Código de la Democracia, Arts. 202, 202.1, 209, 210, 221 a 223.1, 229, 230, 233, 234, 236, 358, 367 y 368)

Autor: Daniel Sánchez

Cuánto puede gastar cada candidatura, cuánto pone el Estado para la promoción
electoral, cuánto puede aportar cada persona, y en qué plazos se rinden
cuentas.

Los montos van en centavos. Los valores por elector del Art. 209 se escriben
en milésimas de dólar: "cero coma cuarenta centavos de dólar" es US$ 0,40 y se
escribe 400 (I-1011). Las multiplicaciones se redondean hacia abajo al
centavo (I-01).
-/

namespace LeyesEcuador.CodigoDemocracia

/-! ## Art. 202: duración de la campaña y promoción electoral -/

/-- Art. 202: la campaña electoral "no podrá exceder de cuarenta y cinco días".
-/
def campaniaValida (dias : Nat) : Bool := dias ≤ 45

/-- Dignidades con un tope distinto de promoción electoral. -/
inductive Dignidad where
  | presidenciaPrimeraVuelta
  | presidenciaSegundaVuelta
  | parlamentoAndino
  | asambleistaNacionalOProvincial
  | asambleistaExterior
  | gobernadorRegional
  | prefectura
  | alcaldia
  | consejeroRegional
  | concejal
  | juntaParroquial
  deriving Repr, DecidableEq

/-- Art. 202: "El presupuesto asignado para la promoción electoral no podrá
superar el quince por ciento (15%) del máximo de gasto electoral establecido
para la correspondiente dignidad, con excepción del presupuesto para la
promoción electoral de los binomios presidenciales que no excederá el doce por
ciento (12%) del máximo de gasto electoral calculado para la primera vuelta y
el cuarenta por ciento (40%) del máximo de gasto electoral calculado para la
segunda vuelta". Y para los asambleístas del exterior, "el cual no superará el
cuarenta y cinco por ciento (45%) del máximo de gasto electoral calculado para
esa dignidad". Porcentaje del gasto máximo. -/
def topePromocion : Dignidad → Nat
  | .presidenciaPrimeraVuelta => 12
  | .presidenciaSegundaVuelta => 40
  | .asambleistaExterior => 45
  | _ => 15

/-- Tope de la promoción electoral pagada por el Estado. -/
def promocionMaxima (d : Dignidad) (gastoMaximo : Centavos) : Centavos :=
  porcentaje (topePromocion d) gastoMaximo

/-- Art. 202: las alianzas "recibirán un veinte por ciento (20%) adicional al
monto asignado para promoción electoral, por cada organización política
participante de la alianza". Se lee como un 20 % por cada organización (I-1012).
Art. 202: "Este incentivo corresponderá solo cuando las mencionadas alianzas sean entre
organizaciones políticas del mismo nivel territorial/electoral". -/
def promocionAlianza (asignado : Centavos) (organizaciones : Nat) (mismoNivel : Bool) : Centavos :=
  if mismoNivel then asignado + porcentaje (20 * organizaciones) asignado else asignado

/-- Ninguna promoción pasa del 45 % del gasto máximo. -/
theorem promocion_le_45 (d : Dignidad) (g : Centavos) : promocionMaxima d g ≤ g * 45 / 100 := by
  unfold promocionMaxima porcentaje
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  cases d <;> decide

/-- Una alianza de tres recibe un 60 % más. -/
example : promocionAlianza (usd 1000) 3 true = usd 1600 := by decide
example : promocionAlianza (usd 1000) 2 false = usd 1000 := by decide

/-! ## Art. 209: gasto máximo

Art. 209: "Ningún sujeto político que intervenga en el proceso electoral, podrá exceder en otros
gastos diferentes a los de publicidad, los siguientes límites máximos". La publicidad no entra en
estos límites. -/

/-- Monto por elector en milésimas de dólar, multiplicado por los electores, en
centavos. -/
def porElector (milesimas electores : Nat) : Centavos := milesimas * electores / 10

/-- Art. 209, numeral 1: para el binomio presidencial, "la cantidad que resulte
de multiplicar el valor de cero coma cuarenta centavos de dólar de los Estados
Unidos de América por el número de ciudadanos que consten en el registro
nacional". "En caso de existir segunda vuelta, el monto máximo de gasto
permitido para cada binomio, será el cuarenta por ciento del fijado para la
primera vuelta." -/
def gastoPresidencial (registroNacional : Nat) (segundaVuelta : Bool) : Centavos :=
  let primera := porElector 400 registroNacional
  if segundaVuelta then porcentaje 40 primera else primera

/-- Art. 209, numeral 2: para el Parlamento Andino, "la cantidad que resulte de
multiplicar el valor de cero coma cero diez centavos de dólar de los Estados
Unidos de América por el número de ciudadanos que consten en el registro
electoral". -/
def gastoParlamentoAndino (registro : Nat) : Centavos := porElector 10 registro

/-- Art. 209, numeral 3: para asambleístas nacionales y provinciales,
gobernadores y prefectura, "cero coma treinta centavos de dólar" por elector, y
"En ningún caso el límite del gasto será inferior a treinta mil dólares de los
Estados Unidos de América." -/
def gastoAsambleaPrefectura (registro : Nat) : Centavos := max (usd 30000) (porElector 300 registro)

/-- Art. 209, numeral 4: para asambleístas del exterior, "cero coma sesenta
centavos de dólar" por elector. -/
def gastoAsambleaExterior (registro : Nat) : Centavos := porElector 600 registro

/-- Art. 209, numeral 5: para alcaldías, "cero coma cuarenta centavos de dólar"
por elector. "En los cantones que tengan menos de treinta y cinco mil
empadronados, el límite de gasto no será inferior a veinte mil dólares de los
Estados Unidos de América, y en los que tengan menos de quince mil
empadronados, el límite de gasto no será inferior a cinco mil dólares de los
Estados Unidos de América." -/
def gastoAlcaldia (empadronados : Nat) : Centavos :=
  let base := porElector 400 empadronados
  if empadronados < 15000 then max (usd 5000) base
  else if empadronados < 35000 then max (usd 20000) base
  else base

/-- Art. 209, numeral 7: para concejales, "el monto máximo será el sesenta por
ciento del valor fijado para el respectivo alcalde municipal". Numeral 6: los
consejeros regionales, el sesenta por ciento del gobernador. -/
def gastoConcejal (empadronados : Nat) : Centavos := porcentaje 60 (gastoAlcaldia empadronados)

def gastoConsejeroRegional (registro : Nat) : Centavos :=
  porcentaje 60 (gastoAsambleaPrefectura registro)

/-- Art. 209, numeral 8: para juntas parroquiales, "cero coma sesenta centavos
de dólar" por elector, y "En ningún caso el límite del gasto será inferior a
cuatro mil dólares de los Estados Unidos de América." -/
def gastoJuntaParroquial (registro : Nat) : Centavos := max (usd 4000) (porElector 600 registro)

/-- Art. 209, numeral 9: en la Región Amazónica y Galápagos "el monto máximo de
gasto electoral por dignidad se incrementará en un treinta por ciento". -/
def conIncrementoAmazonico (amazoniaOGalapagos : Bool) (gasto : Centavos) : Centavos :=
  if amazoniaOGalapagos then gasto + porcentaje 30 gasto else gasto

/-- Con un registro de 13 millones (cifra de ejemplo), el binomio presidencial
puede gastar US$ 5,2 millones en la primera vuelta y US$ 2,08 millones en la
segunda. -/
example : gastoPresidencial 13000000 false = usd 5200000 := by decide
example : gastoPresidencial 13000000 true = usd 2080000 := by decide

/-- El límite de la alcaldía no crece siempre con el padrón: un cantón de
34.999 empadronados tiene un tope de US$ 20.000, y uno de 35.000, de US$
14.000. Pasa lo mismo al cruzar los 15.000: el tope salta de US$ 5.999,60 a
US$ 20.000. -/
theorem alcaldia_no_monotona :
    gastoAlcaldia 34999 = usd 20000 ∧ gastoAlcaldia 35000 = usd 14000 ∧
      gastoAlcaldia 14999 = 599960 ∧ gastoAlcaldia 15000 = usd 20000 := by decide

/-- Hasta los 35.000 empadronados el piso de US$ 20.000 siempre manda: la
fórmula por elector nunca llega ahí antes de los 50.000. -/
theorem piso_de_20000 (n : Nat) (h1 : 15000 ≤ n) (h2 : n < 35000) :
    gastoAlcaldia n = usd 20000 := by
  have hb : porElector 400 n ≤ usd 20000 := by
    show 400 * n / 10 ≤ 20000 * 100
    omega
  unfold gastoAlcaldia
  have : ¬ n < 15000 := by omega
  simp only [this, h2, ite_false, ite_true]
  exact Nat.max_eq_left hb

/-- La segunda vuelta presidencial nunca permite gastar más que la primera. -/
theorem segunda_vuelta_le_primera (r : Nat) : gastoPresidencial r true ≤ gastoPresidencial r false := by
  simp only [gastoPresidencial, porcentaje, ite_true]
  exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by decide : 40 ≤ 100)))
    (Nat.le_of_eq (Nat.mul_div_cancel _ (by decide)))

/-- Art. 209: "El pago por concepto del impuesto al valor agregado, por su
naturaleza, no será considerado para determinar el monto máximo del gasto
electoral." El gasto que se compara con el límite no incluye el IVA ni la publicidad. -/
def dentroDelLimite (gastoSinPublicidadNiIVA limite : Centavos) : Bool :=
  gastoSinPublicidadNiIVA ≤ limite

/-! ## Art. 210: democracia directa -/

/-- Art. 210: el gasto para una enmienda, consulta o revocatoria "no podrá ser
mayor al límite establecido para la elección de la máxima autoridad de la
jurisdicción en la cual se realiza la campaña electoral". Para una consulta
nacional, el de la primera vuelta presidencial. -/
def gastoConsultaNacional (registroNacional : Nat) : Centavos :=
  gastoPresidencial registroNacional false

/-! ## Arts. 221 a 223.1: aportes, rentas y créditos -/

/-- Art. 221: "La aportación de las personas naturales no podrá exceder del
cinco por ciento del límite máximo de gasto electoral autorizado para cada
dignidad y jurisdicción u opción. El aporte de los candidatos no podrá exceder
del diez por ciento del límite máximo del gasto electoral. Las donaciones o
aportes que realicen las personas naturales no podrán superar el treinta por
ciento de sus ingresos declarados el año anterior." -/
def aportePersonaValido (aporte limite ingresosAnioAnterior : Centavos) : Bool :=
  aporte * 100 ≤ limite * 5 && aporte * 100 ≤ ingresosAnioAnterior * 30

/-- Art. 221: el candidato es también una persona natural, así que su aporte tiene además el
tope del treinta por ciento de sus ingresos (I-1022). -/
def aporteCandidatoValido (aporte limite ingresosAnioAnterior : Centavos) : Bool :=
  aporte * 100 ≤ limite * 10 && aporte * 100 ≤ ingresosAnioAnterior * 30

/-- El tope de un candidato según el límite de gasto es el doble del de otra persona (10 %
contra 5 %); el 30 % de los ingresos rige para los dos. -/
theorem candidato_aporta_el_doble (a l i : Centavos) (h : aportePersonaValido a l i = true)
    (hi : 2 * a * 100 ≤ i * 30) : aporteCandidatoValido (2 * a) l i = true := by
  simp only [aportePersonaValido, aporteCandidatoValido, Bool.and_eq_true, decide_eq_true_eq,
    Centavos] at *
  omega

/-- Art. 222: las rentas y actividades promocionales "no podrán superar el 50%
del monto máximo de gastos electorales autorizado". Art. 223: "En ningún caso
el monto total por concepto de créditos podrá exceder del 20% del límite máximo
del gasto señalado por esta ley para los diferentes cargos." -/
def rentasValidas (rentas limite : Centavos) : Bool := rentas * 100 ≤ limite * 50

def creditosValidos (creditos limite : Centavos) : Bool := creditos * 100 ≤ limite * 20

/-- Con un tope de US$ 100.000, una persona aporta hasta US$ 5.000 y los
créditos llegan a US$ 20.000. -/
example : aportePersonaValido (usd 5000) (usd 100000) (usd 50000) = true := by decide
example : aportePersonaValido (usd 5001) (usd 100000) (usd 50000) = false := by decide
example : creditosValidos (usd 20000) (usd 100000) = true := by decide

/-- Art. 223.1: deben "reintegrar el cincuenta por ciento (50%) de los valores y
montos entregados por el Estado luego de la segunda elección cuando el mismo
candidato no obtenga al menos un cuatro por ciento de los votos válidos en la
respectiva dignidad, binomio o lista". "El reintegro deberá efectuarse dentro
de los noventa días". `segundaEleccion` dice si es la segunda elección del
mismo candidato (I-1013). -/
def reintegroPromocion (recibido : Centavos) (votos validos : Nat) (segundaEleccion : Bool) :
    Centavos :=
  if segundaEleccion && votos * 100 < validos * 4 then porcentaje 50 recibido else 0

example : reintegroPromocion (usd 10000) 3 100 true = usd 5000 := by decide
example : reintegroPromocion (usd 10000) 4 100 true = 0 := by decide
example : reintegroPromocion (usd 10000) 3 100 false = 0 := by decide

/-- Nunca se reintegra más de la mitad de lo recibido. -/
theorem reintegro_le_mitad (r v t : Nat) (s : Bool) :
    reintegroPromocion r v t s ≤ r * 50 / 100 := by
  unfold reintegroPromocion porcentaje
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-! ## Arts. 229, 230, 233, 234, 236, 367 y 368: rendición de cuentas -/

/-- Art. 230: "En el plazo de noventa días después de cumplido el acto de
sufragio" se liquidan las cuentas. Art. 233: luego el Consejo pide la
información "en un plazo máximo de quince días, contados desde la fecha de
notificación". Art. 234: después conmina a presentarla "dentro del plazo de
quince días". Días, contados desde la elección, hasta que vence la última
oportunidad, si cada notificación se hace el día en que vence el plazo
anterior. -/
def diasLiquidacion : Nat := 90

def diasHastaLaUltimaOportunidad : Nat := diasLiquidacion + 15 + 15

theorem ciento_veinte_dias : diasHastaLaUltimaOportunidad = 120 := rfl

/-- Art. 236: el Consejo resuelve "en un término de treinta días"; si hay
observaciones, "que las cuentas se subsanen en un término de quince días
contados desde la notificación"; las auditorías especiales "deberán estar
realizadas en un plazo de treinta días"; el recurso ante el Tribunal va "en el
término de tres días contados a partir de la notificación". -/
def terminoResolucionCuentas : Nat := 30

def terminoSubsanacion : Nat := 15

def terminoRecursoCuentas : Nat := 3

/-- Art. 229: los registros "se conservarán por cinco años después de su
juzgamiento". Art. 367: "Concluido un proceso electoral las organizaciones
políticas, dentro de noventa días, presentarán un informe económico financiero
al Consejo Nacional Electoral". Art. 368: el informe anual, "En el plazo de noventa días contados a
partir del cierre de cada ejercicio anual". -/
def aniosConservacionRegistros : Nat := 5

def diasInformeCampania : Nat := 90

def diasInformeAnual : Nat := 90

/-- El informe económico de campaña (Art. 367) y la liquidación de cuentas
(Art. 230) vencen el mismo día. -/
theorem informe_y_liquidacion_mismo_plazo : diasInformeCampania = diasLiquidacion := rfl

/-! ## Arts. 202.1 y 358: revocatoria y alianzas -/

/-- Art. 202.1: "La campaña para la revocatoria del mandato no tendrá
financiamiento público." Art. 358: "Las alianzas entre dos o más
organizaciones políticas acumularán el espacio que les hubiese correspondido a
cada partido o movimiento por separado." -/
def financiamientoPublicoRevocatoria : Centavos := 0

def espacioAlianza (espacios : List Nat) : Nat := espacios.sum

example : espacioAlianza [30, 20, 10] = 60 := by decide

end LeyesEcuador.CodigoDemocracia
