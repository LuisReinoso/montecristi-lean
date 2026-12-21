import LeyesEcuador.CodigoCivil.Sucesiones

/-!
# Indignidad, representación, concurso de testamento y ley, y cálculo de legítimas (Código Civil, Arts. 1015 a 1041 y 1197 a 1213)

Autor: Daniel Sánchez

> Art. 1026: "Solamente hay lugar a la representación en la descendencia del
> difunto o de sus hermanos."

Los montos están en centavos y cada división se redondea hacia abajo (I-01).

Lean prueba que quien sucede a la vez por testamento y por ley recibe la mayor de
las dos porciones (Art. 1034), que la restitución de donaciones cubre el exceso hasta
donde alcanzan las donaciones (Art. 1210) y que la legítima que alguien deja vacante
nunca disminuye la de los otros (Art. 1213).
-/

namespace LeyesEcuador.CodigoCivil.SucesionReglas

open LeyesEcuador.CodigoCivil

/-! ## Arts. 1015, 1016 y 1018: indignidad -/

/-- Art. 1015: las indignidades "no podrán alegarse contra disposiciones
testamentarias posteriores a los hechos que las producen, aún cuando se ofreciere
probar que el difunto no tuvo conocimiento de esos hechos". Días del hecho y del
testamento. -/
def indignidadAlegable (diaDelHecho diaDelTestamento : Nat) : Bool :=
  decide (diaDelTestamento ≤ diaDelHecho)

example : indignidadAlegable 10 11 = false ∧ indignidadAlegable 11 10 = true := by decide

/-- Art. 1016: "La indignidad no surte efecto alguno, si no es declarada en juicio".
Art. 1018: "La acción de indignidad no tiene cabida contra terceros de buena fe." -/
def debeRestituir (declaradaEnJuicio esTerceroDeBuenaFe : Bool) : Bool :=
  declaradaEnJuicio && !esTerceroDeBuenaFe

/-! ## Arts. 1024, 1026 y 1027: representación -/

/-- Parentesco con el difunto de la persona cuyo lugar se quiere ocupar. -/
inductive Representado where
  | descendiente
  | hermanoODescendienteDeHermano
  | ascendiente
  | conyuge
  | otro
  deriving DecidableEq, Repr

/-- Por qué esa persona no sucede. -/
inductive MotivoDeNoSuceder where
  | premuerto
  | incapaz
  | indigno
  | desheredado
  | repudio
  /-- Sí sucede: no hay lugar vacío. -/
  | sucede
  deriving DecidableEq, Repr

/-- Art. 1024: la representación da el lugar del padre o madre "si éste o ésta no
quisiese o no pudiese suceder." Art. 1026: "Solamente hay lugar a la representación en
la descendencia del difunto o de sus hermanos." Art. 1027: "Se puede asimismo
representar al incapaz, al indigno, al desheredado, y al que repudió la herencia del
difunto." -/
def hayRepresentacion (r : Representado) (m : MotivoDeNoSuceder) : Bool :=
  (r == .descendiente || r == .hermanoODescendienteDeHermano) && m != .sucede

/-- Dentro de la línea del Art. 1026 el motivo no importa: el hijo del que repudió
representa igual que el del premuerto. -/
theorem el_motivo_no_importa (r : Representado) {m m' : MotivoDeNoSuceder}
    (h : m ≠ .sucede) (h' : m' ≠ .sucede) : hayRepresentacion r m = hayRepresentacion r m' := by
  cases r <;> cases m <;> cases m' <;> first | rfl | exact absurd rfl h | exact absurd rfl h'

example : hayRepresentacion .ascendiente .premuerto = false := by decide

/-! ## Arts. 1034 y 1041: testamento -/

/-- Art. 1034: los que suceden a un tiempo por testamento y abintestato "imputarán a la
porción que les corresponda abintestato lo que recibieren por testamento, sin perjuicio
de retener toda la porción testamentaria, si excediere a la otra." Lo que se añade por
ley a la porción testamentaria. -/
def complementoAbintestato (porTestamento porLey : Nat) : Nat := porLey - porTestamento

def totalDelSucesor (porTestamento porLey : Nat) : Nat :=
  porTestamento + complementoAbintestato porTestamento porLey

/-- El sucesor recibe la mayor de las dos porciones, nunca las dos. -/
theorem recibe_la_mayor (t l : Nat) : totalDelSucesor t l = max t l := by
  simp only [totalDelSucesor, complementoAbintestato]
  omega

example : totalDelSucesor (usd 300) (usd 1000) = usd 1000 := by decide

/-- Art. 1041: "El testamento es un acto de una sola persona. Serán nulas todas las
disposiciones contenidas en el testamento otorgado por dos o más personas a un
tiempo". -/
def testamentoIndividual (otorgantes : Nat) : Bool := decide (otorgantes = 1)

/-! ## Arts. 1197, 1198, 1202 y 1203: porción conyugal -/

/-- Art. 1197: el derecho a la porción conyugal "se entenderá existir al tiempo del
fallecimiento del otro cónyuge, y no caducará" por adquirir bienes después. Art. 1198:
quien no lo tuvo al fallecer el otro "no la adquirirá después por el hecho de caer en
pobreza." Solo cuenta si carecía de lo necesario ese día. -/
def tieneDerechoAPorcion (careciaAlFallecer _careceDespues : Bool) : Bool := careciaAlFallecer

theorem la_fortuna_posterior_no_cuenta (a d d' : Bool) :
    tieneDerechoAPorcion a d = tieneDerechoAPorcion a d' := rfl

/-- Art. 1202: si el cónyuge percibe en la sucesión "más de lo que le corresponde a título
de porción conyugal, el sobrante se imputará a la parte de los bienes de que el difunto
pudo disponer a su arbitrio." -/
def sobranteALaLibreDisposicion (percibe bienesDelDifunto : Nat) : Nat :=
  percibe - bienesDelDifunto / 4

/-- Si hay sobrante, ya no queda porción conyugal que completar (Art. 1199). -/
theorem con_sobrante_sin_complemento (b p : Nat) (h : 0 < sobranteALaLibreDisposicion p b) :
    porcionConyugal b 0 p true = 0 := by
  simp only [sobranteALaLibreDisposicion, porcionConyugal] at *
  simp
  omega

/-- Art. 1203: el cónyuge a quien por su porción cupo una parte a título universal "será
responsable a prorrata de esa parte, como los herederos en sus respectivas cuotas." -/
def deudaDelConyuge (deudas parte acervo : Nat) : Nat := deudas * parte / acervo

example : deudaDelConyuge (usd 1000) 1 4 = usd 250 := by decide

/-! ## Arts. 1208, 1210, 1211 y 1213: acervo imaginario y donaciones -/

/-- Art. 1211: "No se tendrá por donación sino lo que quede, deducido el gravamen
pecuniario a que la asignación estuviere afecta. Ni se tomarán en cuenta los regalos
moderados". Valor que se computa. -/
def donacionComputable (valor gravamen : Nat) (regaloModeradoOManual : Bool) : Nat :=
  if regaloModeradoOManual then 0 else valor - gravamen

/-- Art. 1208: "se acumularán imaginariamente al acervo líquido todas las donaciones
revocables o irrevocables, hechas en razón de legítimas o de mejoras, según el valor que
hayan tenido las cosas donadas al tiempo de la entrega", y las deducciones de la porción
conyugal del Art. 1199. "Las cuartas antedichas se refieren a este acervo imaginario." -/
def acervoImaginario (acervoLiquido donaciones deduccionesDeLaPorcion : Nat) : Nat :=
  acervoLiquido + donaciones + deduccionesDeLaPorcion

/-- Acumular nunca reduce la legítima rigorosa. -/
theorem acumular_no_reduce (l d p n : Nat) :
    legitimaRigorosa l n ≤ legitimaRigorosa (acervoImaginario l d p) n := by
  simp only [legitimaRigorosa, mitadLegitimaria, acervoImaginario]
  exact Nat.div_le_div_right (Nat.div_le_div_right (by omega))

/-- Art. 1210: los legitimarios reclaman lo excesivamente donado "procediendo contra los
donatarios, en orden inverso al de las fechas de las donaciones, esto es, principiando por
las más recientes. La insolvencia de un donatario no gravará a los otros." La lista va de
la donación más reciente a la más antigua; el resultado es lo que se pide a cada
donatario, sea o no solvente. -/
def restitucionDeDonaciones : Nat → List Nat → List Nat
  | _, [] => []
  | exceso, d :: ds => min exceso d :: restitucionDeDonaciones (exceso - d) ds

/-- Se cubre el exceso hasta donde alcanzan las donaciones. -/
theorem restitucion_total (e : Nat) (ds : List Nat) :
    (restitucionDeDonaciones e ds).sum = min e ds.sum := by
  induction ds generalizing e with
  | nil => simp [restitucionDeDonaciones]
  | cons d ds ih =>
    simp only [restitucionDeDonaciones, List.sum_cons, ih]
    omega

/-- El primer donatario perseguido no devuelve más de lo que recibió, y el siguiente solo
responde cuando la donación más reciente no alcanzó. -/
example : restitucionDeDonaciones 500 [300, 400, 1000] = [300, 200, 0] := by decide

/-- Art. 1213: si un legitimario no lleva su legítima y no tiene descendencia que lo
represente, "dicho todo o parte se agregará a la mitad legitimaria, y contribuirá a formar
las legítimas rigorosas de los otros y la porción conyugal." -/
def legitimaConVacantes (acervo cabezas vacantes : Nat) : Nat :=
  legitimaRigorosa acervo (cabezas - vacantes)

theorem la_vacante_no_perjudica (a c v : Nat) (h : v < c) :
    legitimaRigorosa a c ≤ legitimaConVacantes a c v := by
  simp only [legitimaRigorosa, legitimaConVacantes]
  exact Nat.div_le_div_left (by omega) (by omega)

example : legitimaConVacantes (usd 400000) 4 0 = usd 50000 ∧
    legitimaConVacantes (usd 400000) 4 2 = usd 100000 := by decide

end LeyesEcuador.CodigoCivil.SucesionReglas
