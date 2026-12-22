import LeyesEcuador.CodigoCivil.CivilParticion
import LeyesEcuador.CodigoCivil.CivilCuradurias

/-!
# Sociedad (Código Civil, Arts. 1957 a 2019)

Autor: Daniel Sánchez

> A falta de estipulación expresa, se entenderá que la división de los
> beneficios debe ser a prorrata de los valores que cada socio ha puesto en el
> fondo social, y la división de las pérdidas a prorrata de la división de los
> beneficios.

Los montos del Art. 1972 y siguientes están en centavos y se redondean hacia abajo (I-01). La mayoría
numérica del Art. 1958 sigue la I-1524.

Lean prueba que la deuda social que se reparte con la cuota del insolvente (Art.
1999) usa la misma regla que el saneamiento de la partición (Art. 1363), que el
aviso por carteles del Art. 2018 es el del Art. 468 y que la mayoría del Art.
1958 es la `mayoriaAbsoluta` de la Asamblea.
-/

namespace LeyesEcuador.CodigoCivil.Sociedad

open LeyesEcuador.CodigoCivil

/-! ## Art. 1958: deliberaciones -/

/-- Art. 1958: "decidirá la mayoría de votos, computadas según el contrato; y si
en éste nada se hubiere estatuido sobre ello, decidirá la mayoría numérica de
los socios." Más de la mitad de los socios con voto (I-1524). "La unanimidad es
necesaria para toda modificación sustancial del contrato, salvo en cuanto el
mismo contrato estatuya otra cosa." -/
def acuerdoDeLosSocios (aFavor sociosConVoto : Nat) (modificacionSustancial : Bool) : Bool :=
  if modificacionSustancial then aFavor == sociosConVoto
  else Constitucion.mayoriaAbsoluta aFavor sociosConVoto

example : acuerdoDeLosSocios 3 5 false = true ∧ acuerdoDeLosSocios 4 5 true = false := by decide

/-! ## Arts. 1971, 1972 y 1990: beneficios y pérdidas -/

/-- Art. 1971: no se admitirá reclamación contra el arbitraje de la división "si
han transcurrido tres meses desde que fue conocido del reclamante, o si ha
empezado a ponerse en ejecución por él." -/
def puedeReclamarElArbitrio (mesesDesdeQueLoConocio : Nat) (loEjecuto : Bool) : Bool :=
  decide (mesesDesdeQueLoConocio < 3) && !loEjecuto

/-- Art. 1972: parte de un socio en los beneficios o en las pérdidas, a prorrata
de su aporte. -/
def parteDelSocio (resultado aporte totalDeAportes : Nat) : Nat := resultado * aporte / totalDeAportes

theorem perdidas_como_beneficios (r a t : Nat) : parteDelSocio r a t = r * a / t := rfl

/-- Aportes de 6.000 y 4.000, beneficio de 2.000: 1.200 y 800. -/
example : parteDelSocio (usd 2000) (usd 6000) (usd 10000) = usd 1200 := by decide

/-- Art. 1990: "Si por el acto constitutivo de la sociedad se asegura a una
persona que ofrece su industria una cantidad fija que deba pagársele
íntegramente aún cuando la sociedad se halle en pérdida, se mirará esta
cantidad como el precio de su industria, y el que la ejerce no será considerado
como socio." -/
def esSocio (cantidadFijaAunConPerdida : Bool) : Bool := !cantidadFijaAunConPerdida

/-! ## Arts. 1984 y 1996: administración -/

/-- Art. 1984: cuenta "en los períodos designados al efecto por el acto que le ha
conferido la administración; y a falta de esta designación, anualmente." Meses
entre cuentas. -/
def mesesEntreCuentas (periodoDesignado : Option Nat) : Nat := periodoDesignado.getD 12

/-- Art. 1996: si el socio administrador es acreedor de un deudor de la
sociedad, "las cantidades que reciba en pago se imputarán a los dos créditos, a
prorrata". Parte que va al socio. -/
def imputadoAlSocio (recibido creditoDelSocio creditoDeLaSociedad : Nat) : Nat :=
  recibido * creditoDelSocio / (creditoDelSocio + creditoDeLaSociedad)

example : imputadoAlSocio (usd 300) (usd 100) (usd 200) = usd 100 := by decide

/-! ## Arts. 1993 y 1999: reparto entre los socios -/

/-- Art. 1999: "Si la sociedad colectiva está obligada respecto de terceros, la
totalidad de la deuda se dividirá entre los socios, a prorrata de su interés
social, y la cuota del socio insolvente gravará a los otros." Art. 1993: "Cada
uno de los socios estará obligado a esta indemnización, a prorrata de su interés
social; y la parte de los insolventes se dividirá de la misma manera entre
todos." Lo que paga un socio solvente, dado su
interés y la suma de los intereses de los solventes. -/
def cuotaDeLaDeudaSocial (deuda interes interesesSolventes : Nat) : Nat :=
  deuda * interes / interesesSolventes

theorem como_el_saneamiento (d i s : Nat) :
    cuotaDeLaDeudaSocial d i s = Particion.parteDelSaneamiento d i s := rfl

/-! ## Art. 2018: disolución frente a terceros -/

/-- Art. 2018, numeral 2: "Cuando se ha dado aviso de la disolución en un
periódico del cantón, o por carteles fijados en tres parajes de los más
frecuentados del mismo". -/
def avisoSuficiente (enPeriodico : Bool) (parajes : Nat) : Bool :=
  enPeriodico || Curadurias.cartelesSuficientes parajes

/-- Art. 2018: la disolución se opone a terceros si llegó el día cierto (numeral
1), si hubo aviso (numeral 2) o si el tercero tuvo noticia (numeral 3). -/
def oponibleATerceros (diaCiertoCumplido : Bool) (enPeriodico : Bool) (parajes : Nat)
    (terceroSupo : Bool) : Bool :=
  diaCiertoCumplido || avisoSuficiente enPeriodico parajes || terceroSupo

example : oponibleATerceros false false 2 false = false := by decide
example : oponibleATerceros false false 3 false = true := by decide

end LeyesEcuador.CodigoCivil.Sociedad
