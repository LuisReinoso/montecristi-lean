import LeyesEcuador.CodigoCivil.Sucesiones
import LeyesEcuador.CodigoCivil.Prescripcion

/-!
# Legítimas efectivas, reforma, aceptación de la herencia y albaceas (Código Civil, Arts. 1214 a 1338)

Autor: Daniel Sánchez

> Art. 1270: "El beneficio de inventario consiste en no hacer a los herederos
> que aceptan, responsables de las obligaciones hereditarias y testamentarias,
> sino hasta el valor total de los bienes que han heredado."

Los montos están en centavos y cada división se redondea hacia abajo (I-01).
Los plazos de días no cuentan el día inicial (I-1503) y los de años se cuentan
en meses completos (I-1505).

Lean prueba, entre otras cosas, que la legítima efectiva nunca es menor que la
rigorosa (Art. 1214), que con beneficio de inventario el heredero nunca paga
más que lo que hereda (Art. 1270), que la remuneración del albacea no pasa de
la cuarta de libre disposición (Art. 1323) y que los encargos secretos caben
en ella (Art. 1334).
-/

namespace LeyesEcuador.CodigoCivil.Herencia

open LeyesEcuador.CodigoCivil

/-! ## Arts. 1214, 1216, 1217 y 1219: legítimas efectivas e imputación -/

/-- Art. 1214: "Acrece a las legítimas rigorosas la porción de los bienes de
que el testador ha podido disponer a título de mejoras, o con absoluta
libertad, y no ha dispuesto". "Aumentadas así las legítimas rigorosas, se
llaman legítimas efectivas." "Este acrecimiento no aprovecha al cónyuge
sobreviviente." -/
def legitimaEfectiva (acervo cabezasOEstirpes noDispuesto : Nat) : Nat :=
  (mitadLegitimaria acervo + noDispuesto) / cabezasOEstirpes

theorem efectiva_no_menor (a n d : Nat) : legitimaRigorosa a n ≤ legitimaEfectiva a n d := by
  unfold legitimaRigorosa legitimaEfectiva
  exact Nat.div_le_div_right (Nat.le_add_right _ _)

/-- Art. 1216: "Si lo que se ha dado o se da en razón de legítimas excediere a
la mitad del acervo imaginario, el exceso se imputará a la cuarta de mejoras".
Art. 1217: si las mejoras, con ese exceso, "no cupieren en la cuarta parte del
acervo imaginario, este exceso se imputará a la cuarta parte restante".
Devuelve lo imputado a la mitad legitimaria, a la cuarta de mejoras y a la
cuarta de libre disposición. -/
def imputacion (dadoPorLegitimas dadoPorMejoras acervo : Nat) : Nat × Nat × Nat :=
  let aLegitimas := min dadoPorLegitimas (acervo / 2)
  let aMejoras := dadoPorMejoras + (dadoPorLegitimas - aLegitimas)
  (aLegitimas, min aMejoras (acervo / 4), aMejoras - min aMejoras (acervo / 4))

/-- Nada se pierde al imputar. -/
theorem imputacion_conserva (l m a : Nat) :
    (imputacion l m a).1 + (imputacion l m a).2.1 + (imputacion l m a).2.2 = l + m := by
  simp only [imputacion]
  omega

example : imputacion 600 100 1000 = (500, 200, 0) ∧ imputacion 600 300 1000 = (500, 250, 150) := by
  decide

/-- Art. 1219: "Si no hubiere como completar las legítimas y mejoras,
calculadas en conformidad a los artículos precedentes, se rebajarán unas y
otras a prorrata." -/
def rebajaAProrrata (asignado totalAsignado disponible : Nat) : Nat :=
  if totalAsignado ≤ disponible then asignado else asignado * disponible / totalAsignado

theorem rebaja_no_aumenta (a t d : Nat) : rebajaAProrrata a t d ≤ a := by
  unfold rebajaAProrrata
  split
  · exact Nat.le_refl a
  · rename_i hd
    have : a * d ≤ a * t := Nat.mul_le_mul_left a (by omega)
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm t a]; exact this)

/-! ## Arts. 1232 y 1239: plazos del desheredado y del legitimario -/

/-- Art. 1232: no se necesita probar la causa de desheredamiento "cuando el
desheredado no reclamare su legítima dentro de los cuatro años subsiguientes a
la apertura de la sucesión, o dentro de los cuatro años contados desde el día
en que haya cesado su incapacidad de administrar". Meses desde el hecho que
corresponda. -/
def desheredamientoSinPrueba (mesesSinReclamar : Nat) : Bool := decide (48 ≤ mesesSinReclamar)

/-- Art. 1239: la acción de reforma se intenta "dentro de cuatro años,
contados desde el día en que tuvieron conocimiento del testamento y de su
calidad de legitimarios", y para quien no administraba sus bienes, "antes de la
expiración de cuatro años, contados desde el día en que tomare esa
administración." Para este último cuenta el plazo que venza más tarde. -/
def reformaATiempo (mesesDesdeElConocimiento : Nat) (mesesDesdeLaAdministracion : Option Nat) :
    Bool :=
  match mesesDesdeLaAdministracion with
  | some m => decide (mesesDesdeElConocimiento < 48) || decide (m < 48)
  | none => decide (mesesDesdeElConocimiento < 48)

example : reformaATiempo 5 (some 50) = true := by decide
example : reformaATiempo 50 (some 50) = false := by decide

/-- El plazo de la reforma es el mismo que libera de probar el desheredamiento. -/
theorem cuatro_anios_en_ambos (m : Nat) : reformaATiempo m none = !desheredamientoSinPrueba m := by
  simp only [reformaATiempo, desheredamientoSinPrueba]
  by_cases h : m < 48 <;> simp [h] <;> omega

/-! ## Arts. 1254 a 1263: aceptación y repudiación -/

/-- Art. 1254: el legatario que sustrajo objetos de la sucesión y no tiene su
dominio "está obligado a restituir el duplo." -/
def restitucionDelLegatarioQueSustrae (valor : Nat) : Nat := 2 * valor

/-- Art. 1255: el asignatario declara si acepta o repudia "dentro de los
cuarenta días subsiguientes al de la demanda"; el juez puede prorrogar el
plazo, "pero nunca por más de un año." Art. 1256: "El asignatario constituido
en mora de declarar si acepta o repudia, se entenderá que repudia." Días de la
prórroga y días que tiene el año que corre (Art. 33). -/
def seEntiendeQueRepudia (diasDesdeLaDemanda prorroga diasDelAnio : Nat) (declaro : Bool) : Bool :=
  !declaro && decide (40 + min prorroga diasDelAnio < diasDesdeLaDemanda)

/-- Art. 1257: "Se entiende por lesión grave la que disminuye el valor total de
la asignación en más de la mitad." -/
def lesionGrave (valorAntes valorDespues : Nat) : Bool := decide (valorAntes < 2 * (valorAntes - valorDespues))

example : lesionGrave 1000 499 = true ∧ lesionGrave 1000 500 = false := by decide

/-- Art. 1259: quienes no tienen la libre administración "no pueden repudiar
una asignación a título universal, ni una asignación de bienes raíces, o de
bienes muebles que valgan más de ochocientos dólares de los Estados Unidos de
América, sin autorización judicial". Valor en centavos. -/
def repudioNecesitaAutorizacion (aTituloUniversal raices : Bool) (valorDeLosMuebles : Nat) : Bool :=
  aTituloUniversal || raices || decide (80000 < valorDeLosMuebles)

/-- Art. 1261: aceptando los acreedores por el deudor que repudió, "la
repudiación no se rescinde sino en favor de los acreedores y hasta el valor de
sus créditos; y en el sobrante subsiste." Lo que se lleva cada parte. -/
def aceptadoPorLosAcreedores (asignacion creditos : Nat) : Nat := min asignacion creditos

def sobranteRepudiado (asignacion creditos : Nat) : Nat := asignacion - creditos

theorem acreedores_y_sobrante (a c : Nat) :
    aceptadoPorLosAcreedores a c + sobranteRepudiado a c = a := by
  simp only [aceptadoPorLosAcreedores, sobranteRepudiado]
  omega

/-- Art. 1263: "Si dentro de quince días de abrirse la sucesión no se hubiere
aceptado la herencia o una cuota de ella, ni hubiere albacea a quien el
testador haya conferido la tenencia de los bienes y que haya aceptado su
encargo, el juez" declarará yacente la herencia. -/
def puedeDeclararseYacente (diasDesdeLaApertura : Nat) (aceptada albaceaTenedor : Bool) : Bool :=
  decide (15 < diasDesdeLaApertura) && !aceptada && !albaceaTenedor

/-! ## Arts. 1268 a 1279: beneficio de inventario -/

/-- Art. 1268: el que hace acto de heredero sin inventario solemne "sucede en
todas las obligaciones transmisibles del difunto, a prorrata de su cuota
hereditaria, aunque le impongan un gravamen que exceda al valor de los bienes
que hereda." Art. 1270: con beneficio, responde "hasta el valor total de los
bienes que han heredado." Cuota en centésimas. -/
def respondePorDeudas (deudas centesimasDeCuota bienesHeredados : Nat) (beneficio : Bool) : Nat :=
  let parte := deudas * centesimasDeCuota / 100
  if beneficio then min parte bienesHeredados else parte

theorem beneficio_limita (d c b : Nat) : respondePorDeudas d c b true ≤ b := Nat.min_le_right _ _

/-- Art. 1271: "Si de muchos coherederos unos quieren aceptar con beneficio de
inventario y otros no, todos estarán obligados a aceptar con beneficio de
inventario." Art. 1279: quien omite de mala fe bienes en el inventario "no
gozará del beneficio de inventario." -/
def gozaDelBeneficio (algunCoherederoLoPide omitioDeMalaFe : Bool) : Bool :=
  algunCoherederoLoPide && !omitioDeMalaFe

/-! ## Arts. 1290 y 1292: petición de herencia -/

/-- Art. 1290: quien ocupó de buena fe la herencia no responde de las
enajenaciones o deterioros "sino en cuanto le hayan hecho más rico; pero
habiéndola ocupado de mala fe, lo será de todo el importe de las
enajenaciones y deterioros." -/
def respondeElOcupante (importe enriquecimiento : Nat) (buenaFe : Bool) : Nat :=
  if buenaFe then min importe enriquecimiento else importe

/-- Art. 1292: "El derecho de petición de herencia expira en quince años. Pero
el heredero putativo, en el caso del inciso final del Art. 719, podrá oponer a
esta acción la prescripción de cinco años". -/
def peticionDeHerenciaExpirada (meses : Nat) (herederoPutativoConDecreto : Bool) : Bool :=
  if herederoPutativoConDecreto then decide (60 ≤ meses) else decide (180 ≤ meses)

/-- La petición de herencia expira cuando otro gana la herencia por la
prescripción de quince años del Art. 2412. -/
theorem quince_anios_como_la_herencia (m : Nat) :
    peticionDeHerenciaExpirada m false = prescripcionGanada .herencia m 0 0 := by
  simp [peticionDeHerenciaExpirada, prescripcionGanada, mesesNecesarios, mesesComputados,
    admiteSuspension]

/-! ## Arts. 1295, 1323, 1325, 1326, 1334 y 1336: albaceas -/

/-- Art. 1295: "No puede ser albacea el menor." -/
def puedeSerAlbacea (edad : Nat) (inhabilPorArts518y519 : Bool) : Bool :=
  esMayorDeEdad edad && !inhabilPorArts518y519

/-- Art. 1323: "La remuneración del albacea, si el testador no hubiere señalado
ninguna, será el cuatro por ciento de los bienes que administre; y si fueren
dos o más, la remuneración se dividirá entre ellos en partes iguales. En
ningún caso, tales derechos excederán de la cuarta de libre disposición".
Remuneración total. -/
def remuneracionDeLosAlbaceas (bienesAdministrados acervo : Nat) (hayDescendientes : Bool) : Nat :=
  min (bienesAdministrados * 4 / 100) (libreDisposicion acervo hayDescendientes)

/-- Lo que toca a cada albacea. -/
def remuneracionDeCadaAlbacea (bienes acervo : Nat) (d : Bool) (albaceas : Nat) : Nat :=
  remuneracionDeLosAlbaceas bienes acervo d / albaceas

theorem remuneracion_tope (b a : Nat) (d : Bool) :
    remuneracionDeLosAlbaceas b a d ≤ libreDisposicion a d := Nat.min_le_right _ _

/-- Art. 1325: sin plazo del testador, el albaceazgo "durará un año contado
desde el día en que el albacea haya comenzado a ejercer el cargo." Art. 1326:
"El juez, con conocimiento de causa, podrá prorrogar el plazo por un año
más." Meses que dura. -/
def mesesDelAlbaceazgo (plazoDelTestador : Option Nat) (prorrogado : Bool) : Nat :=
  plazoDelTestador.getD 12 + if prorrogado then 12 else 0

theorem albaceazgo_legal_tope (p : Bool) : mesesDelAlbaceazgo none p ≤ 24 := by
  cases p <;> decide

/-- Art. 1334: "No se podrá destinar a dichos encargos secretos, más que la
mitad de la porción de bienes de que el testador haya podido disponer a su
arbitrio." -/
def encargoSecretoValido (destinado acervo : Nat) (hayDescendientes : Bool) : Bool :=
  decide (2 * destinado ≤ libreDisposicion acervo hayDescendientes)

/-- Un encargo secreto válido cabe en la cuarta de libre disposición. -/
theorem encargo_secreto_cabe (d a : Nat) (h : Bool) (hv : encargoSecretoValido d a h = true) :
    d ≤ libreDisposicion a h := by
  simp only [encargoSecretoValido, decide_eq_true_eq] at hv
  omega

/-- Art. 1336: el albacea fiduciario puede ser obligado a "dejar en depósito o
afianzar la cuarta parte de lo que por razón del encargo se le entregue";
"Expirados los cuatro años subsiguientes a la apertura de la sucesión, se
devolverá al albacea fiduciario la parte que reste". -/
def depositoDelFiduciario (entregado : Nat) : Nat := entregado / 4

def depositoDevuelto (mesesDesdeLaApertura : Nat) : Bool := decide (48 ≤ mesesDesdeLaApertura)

/-! ## Art. 1338: pacto de indivisión -/

/-- Art. 1338: "No puede estipularse proindivisión por más de cinco años; pero
cumplido este término podrá renovarse el pacto." Meses de indivisión que
obligan. -/
def indivisionPactada (mesesEstipulados : Nat) : Nat := min mesesEstipulados 60

end LeyesEcuador.CodigoCivil.Herencia
