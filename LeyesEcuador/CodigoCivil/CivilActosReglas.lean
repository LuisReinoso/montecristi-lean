import LeyesEcuador.CodigoCivil.Nulidad
import LeyesEcuador.CodigoCivil.Mutuo

/-!
# Estipulación por otro, nulidad relativa, ratificación, lesión y mutuo (Código Civil, Arts. 1465, 1700 a 1714, 1834 y 2101 a 2114)

Autor: Daniel Sánchez

> Art. 1712: "La ratificación tácita es la ejecución voluntaria de la obligación
> contratada."

Los montos están en centavos. Las tasas y el plazo del mutuo son los de `Mutuo.lean`; las
clases de nulidad, las de `Nulidad.lean`.

Lean prueba que ninguna ratificación sanea una nulidad absoluta (Arts. 1699 y 1700), que el
juez no declara de oficio la relativa, que el incapaz nunca devuelve más de lo que lo
enriqueció (Art. 1705) y que el mutuario de buena fe de cosa ajena nunca paga más interés
que el de mala fe (Art. 2105).
-/

namespace LeyesEcuador.CodigoCivil.ActosReglas

open LeyesEcuador.CodigoCivil

/-! ## Art. 1465: estipulación a favor de tercero -/

/-- Art. 1465: "sólo esta tercera persona podrá demandar lo estipulado; y mientras no
intervenga su aceptación expresa o tácita, es revocable el contrato por la sola voluntad de
las partes que concurrieron a él." -/
def revocableSinElTercero (aceptoExpresa aceptoTacitamente : Bool) : Bool :=
  !(aceptoExpresa || aceptoTacitamente)

/-! ## Arts. 1700, 1701 y 1707: quién alega la nulidad relativa -/

/-- Quien pide que se declare la nulidad relativa. -/
inductive Alegante where
  | beneficiadoPorLaLey
  | herederoDelBeneficiado
  | cesionarioDelBeneficiado
  /-- El cónyuge cuyo consentimiento faltó, o el dueño de los bienes. -/
  | conyugeAfectado
  | laOtraParte
  | juezDeOficio
  deriving DecidableEq, Repr

/-- Art. 1700: la nulidad relativa la alegan "aquellos en cuyo beneficio la han establecido
las leyes, por sus herederos o cesionarios." En los actos sobre bienes sociales sin el
consentimiento necesario la alega "el cónyuge cuyo consentimiento era necesario y
faltó". -/
def puedeAlegarLaRelativa : Alegante → Bool
  | .laOtraParte | .juezDeOficio => false
  | _ => true

/-- Art. 1701: "Si de parte del incapaz ha habido dolo para inducir al acto o contrato, ni él
ni sus herederos o cesionarios podrán alegar nulidad. Sin embargo, la aserción de mayor
edad, o de no existir la interdicción u otra causa de incapacidad, no inhabilitará al
incapaz". -/
def incapazPuedeAlegar (huboDolo soloAfirmoSerCapaz : Bool) : Bool :=
  !huboDolo || soloAfirmoSerCapaz

/-- Art. 1707: "Cuando dos o más personas han contratado con un tercero, la nulidad declarada
a favor de una de ellas no aprovechará a las otras." Contratantes numerados: ¿queda libre
`c` si la nulidad se declaró a favor de los de la lista? -/
def quedaLibre (declaradaAFavorDe : List Nat) (c : Nat) : Bool := declaradaAFavorDe.contains c

example : quedaLibre [1] 1 = true ∧ quedaLibre [1] 2 = false := by decide

/-! ## Art. 1705: restitución del incapaz -/

/-- Art. 1705: quien contrató con el incapaz no puede pedir reembolso "sino en cuanto probare
haberse hecho más rica con ello la persona incapaz." La enriquecen las cosas que "le
hubieren sido necesarias" y las que "subsistan y se quisiere retenerlas." -/
def reembolsoDelIncapaz (pagado enCosasNecesarias subsistenteQueRetiene : Nat) : Nat :=
  min pagado (enCosasNecesarias + subsistenteQueRetiene)

theorem no_mas_que_el_provecho (p n s : Nat) : reembolsoDelIncapaz p n s ≤ n + s :=
  Nat.min_le_right _ _

/-- De US$ 1.000, el incapaz gastó US$ 300 en lo necesario, conserva un bien de US$ 200 y
perdió el resto: devuelve US$ 500. -/
example : reembolsoDelIncapaz (usd 1000) (usd 300) (usd 200) = usd 500 := by decide

/-! ## Arts. 1710 a 1714: ratificación -/

/-- Art. 1710: la ratificación "puede ser expresa o tácita." -/
inductive Ratificacion where
  /-- Art. 1711: la expresa "deberá hacerse con las solemnidades a que por la ley está sujeto
  el acto o contrato que se ratifica." -/
  | expresa (conLasSolemnidades : Bool)
  /-- Art. 1712: "La ratificación tácita es la ejecución voluntaria de la obligación
  contratada." -/
  | tacita (ejecucionVoluntaria : Bool)
  deriving DecidableEq, Repr

/-- Art. 1713: ninguna ratificación vale "si no emanan de la parte o partes que tienen derecho
de alegar la nulidad." Art. 1714: "No vale la ratificación expresa o tácita del que no es
capaz de contratar." -/
def ratificacionValida (r : Ratificacion) (quien : Alegante) (esCapaz : Bool) : Bool :=
  (match r with | .expresa f => f | .tacita f => f) && puedeAlegarLaRelativa quien && esCapaz

/-- Art. 1700: la nulidad relativa "Podrá sanearse por el transcurso del tiempo o por la
ratificación de las partes." La absoluta no (Art. 1699). ¿Queda firme el acto con este
vicio? -/
def saneadoPorRatificacion (v : Vicio) (r : Ratificacion) (quien : Alegante) (esCapaz : Bool) :
    Bool :=
  nulidad v == some .relativa && ratificacionValida r quien esCapaz

theorem la_absoluta_no_se_ratifica (v : Vicio) (r : Ratificacion) (q : Alegante) (c : Bool)
    (h : nulidad v = some .absoluta) : saneadoPorRatificacion v r q c = false := by
  simp [saneadoPorRatificacion, h]

/-- El adolescente que contrató no puede ratificar mientras siga siendo incapaz. -/
example : saneadoPorRatificacion (.incapacidad .relativamenteIncapaz) (.expresa true)
    .beneficiadoPorLaLey false = false := by decide

example : saneadoPorRatificacion .dolo (.tacita true) .beneficiadoPorLaLey true = true := by decide

/-! ## Art. 1834: deterioros en la rescisión por lesión -/

/-- Art. 1834: "El vendedor no podrá pedir cosa alguna en razón de los deterioros que haya
sufrido la cosa; excepto en cuanto el comprador se hubiere aprovechado de ellos." -/
def deterioroReclamable (deterioro provechoDelComprador : Nat) : Nat :=
  min deterioro provechoDelComprador

/-! ## Arts. 2101, 2102, 2105, 2112 y 2114: mutuo -/

/-- Art. 2101: se restituye "igual cantidad de cosas del mismo género y calidad, sea que el
precio de ellas haya bajado o subido en el intervalo." Si no es posible, el mutuario paga "lo
que valgan en el tiempo y lugar en que ha debido hacerse el pago." Valor de lo debido con el
precio de ese día; el del día de la entrega no entra. -/
def valorDeLoPrestado (cantidad precioAlPagar : Nat) : Nat := cantidad * precioAlPagar

/-- Art. 2102: "Si se ha prestado dinero, sólo se debe la suma numérica enunciada en el
contrato." La variación de precios en el intervalo no la cambia. -/
def dineroDebido (sumaDelContrato _inflacion : Nat) : Nat := sumaDelContrato

/-- Art. 2105: prestada cosa ajena cuya identidad desapareció, el que la recibió de mala fe
paga de inmediato "con el máximo de los intereses que la ley permite estipular." "Pero el
mutuario de buena fe sólo estará obligado al pago con los intereses estipulados y después del
término concedido en el Art. 2103." Tasa y si ya es exigible. -/
def mutuoDeCosaAjena (malaFe : Bool) (e : Estipulacion) (legal maximo diasDesdeLaEntrega : Nat) :
    Nat × Bool :=
  if malaFe then (maximo, true)
  else (tasaDebida e legal maximo, pagoExigibleSinTermino diasDesdeLaEntrega)

theorem la_buena_fe_no_paga_mas (e : Estipulacion) (l m d : Nat) :
    (mutuoDeCosaAjena false e l m d).1 ≤ (mutuoDeCosaAjena true e l m d).1 := by
  simpa [mutuoDeCosaAjena] using tasa_debida_tope e l m

/-- Art. 2112: "Si se han estipulado intereses, y el mutuante ha dado carta de pago por el
capital, sin reservar expresamente los intereses, se presumirán pagados." -/
def interesesSePresumenPagados (cartaDePagoPorElCapital reservoLosIntereses : Bool) : Bool :=
  cartaDePagoPorElCapital && !reservoLosIntereses

/-- Art. 2114: prometido el pago en especies u otra cantidad fijada de antemano, la mora no da
más derecho "que exigir la cantidad prestada con los intereses respectivos, de cuya
proporción no podrá exceder su acción, ni bajo el concepto de cláusula penal." -/
def exigiblePorMora (pactado prestado tasa anios : Nat) : Nat :=
  min pactado (prestado + interesSimple prestado tasa anios)

/-- Prestó US$ 1.000 al 10 % y pactó US$ 1.500 si no se le pagaba en especies: al año solo
puede exigir US$ 1.100. -/
example : exigiblePorMora (usd 1500) (usd 1000) 1000 1 = usd 1100 := by decide

end LeyesEcuador.CodigoCivil.ActosReglas
