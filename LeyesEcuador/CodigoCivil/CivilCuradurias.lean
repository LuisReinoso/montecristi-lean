import LeyesEcuador.CodigoCivil.Guardas
import LeyesEcuador.CodigoCivil.CivilAlimentos
import LeyesEcuador.Constitucion.Asamblea

/-!
# Curadurías, remuneración, remoción y personas jurídicas (Código Civil, Arts. 463 a 582)

Autor: Daniel Sánchez

> Se conferirá la curaduría de la persona con trastorno mental "persona con
> demencia"

Los montos están en centavos y se redondean hacia abajo (I-01). Los plazos de
años del Art. 505 se cuentan en meses completos (I-1505).

Lean prueba que la curaduría de bienes del ausente sigue el mismo orden que la
del Art. 484 (Art. 496), que la edad dudosa del guardador se juzga con la edad
media del Art. 342 (Art. 521), que el tutor testamentario nunca recibe menos que
la décima (Art. 548). La sala de una corporación (Art. 569) usa la
`mayoriaAbsoluta` del módulo de la Asamblea, sin redefinirla.
-/

namespace LeyesEcuador.CodigoCivil.Curadurias

open LeyesEcuador.CodigoCivil

/-! ## Arts. 464 y 468: interdicción del disipador -/

/-- Art. 464: "El juicio de interdicción podrá ser provocado por el cónyuge del
supuesto disipador, por cualquiera de sus consanguíneos hasta el cuarto grado,
por sus padres, hijos y hermanos." Los padres, hijos y hermanos están dentro del
cuarto grado. -/
def puedeProvocarInterdiccion (esConyuge : Bool) (gradoDeConsanguinidad : Option Nat) : Bool :=
  esConyuge ||
    match gradoDeConsanguinidad with
    | none => false
    | some g => decide (1 ≤ g ∧ g ≤ 4)

example : puedeProvocarInterdiccion false (some 4) = true := by decide
example : puedeProvocarInterdiccion false (some 5) = false := by decide

/-- Art. 468: los decretos se notifican "por carteles que se fijarán en tres, a lo
menos, de los parajes más frecuentados del cantón." -/
def cartelesSuficientes (parajes : Nat) : Bool := decide (3 ≤ parajes)

/-! ## Art. 469: curaduría del disipador -/

/-- Llamados a la curaduría del disipador (Art. 469). -/
inductive LlamadoDisipador where
  /-- Art. 469, numeral 1: "Al cónyuge;" -/
  | conyuge
  /-- Art. 469, numeral 2: "A los padres y más ascendientes." -/
  | ascendiente
  /-- Art. 469, numeral 3: "A los colaterales, hasta el cuarto grado." -/
  | colateral (grado : Nat)
  deriving DecidableEq, Repr

/-- Art. 469: numeral en que está cada llamado; los colaterales de más del cuarto
grado no son llamados. "A falta de las personas antedichas, tendrá lugar la
curaduría dativa." -/
def LlamadoDisipador.numeral : LlamadoDisipador → Option Nat
  | .conyuge => some 1
  | .ascendiente => some 2
  | .colateral g => if g ≤ 4 then some 3 else none

example : (LlamadoDisipador.colateral 5).numeral = none := by decide

/-! ## Arts. 484, 485, 496 y 499: curaduría de la persona con demencia y del ausente -/

/-- Llamados a la curaduría del Art. 484. -/
inductive Llamado where
  /-- Art. 484, numeral 1: "Al cónyuge si no hubiere separación conyugal." -/
  | conyuge (separado : Bool)
  /-- Art. 484, numeral 2: "A sus descendientes;" -/
  | descendiente
  /-- Art. 484, numeral 3: "A sus ascendientes; y," -/
  | ascendiente
  /-- Art. 484, numeral 4: "A sus colaterales, hasta el cuarto grado, o a sus
  hermanos." -/
  | colateral (grado : Nat)
  deriving DecidableEq, Repr

/-- Art. 484: numeral en que está cada llamado, o ninguno. -/
def Llamado.numeral : Llamado → Option Nat
  | .conyuge separado => if separado then none else some 1
  | .descendiente => some 2
  | .ascendiente => some 3
  | .colateral g => if g ≤ 4 then some 4 else none

/-- Art. 484: el llamado de numeral anterior va primero. -/
def prefiereEnDemencia (a b : Llamado) : Bool :=
  match a.numeral, b.numeral with
  | some x, some y => decide (x < y)
  | some _, none => true
  | none, _ => false

/-- Art. 496: "Pueden ser nombradas para la curaduría de bienes del ausente las
mismas personas que para la curaduría de la persona con trastorno mental
"persona con demencia", en conformidad con el Art. 484, y se observará el mismo
orden de preferencia entre ellas." -/
def prefiereEnAusencia (a b : Llamado) : Bool := prefiereEnDemencia a b

theorem mismo_orden (a b : Llamado) : prefiereEnAusencia a b = prefiereEnDemencia a b := rfl

/-- Art. 499: "El cónyuge que obtuvo separación conyugal judicialmente autorizada
no podrá ejercer esta curaduría con respecto de los bienes del otro cónyuge." -/
theorem separado_no_es_llamado (b : Llamado) : prefiereEnAusencia (.conyuge true) b = false := by
  rfl

example : prefiereEnDemencia (.conyuge false) .descendiente = true := by decide
example : prefiereEnDemencia (.colateral 4) (.colateral 5) = true := by decide

/-- Art. 485: "El cuidado inmediato de la persona con trastorno mental "persona
con demencia" no se encomendará a persona alguna que sea llamada a heredarle, a
no ser su padre o madre, o su cónyuge." -/
def puedeTenerElCuidado (llamadoAHeredar padreMadreOConyuge : Bool) : Bool :=
  !llamadoAHeredar || padreMadreOConyuge

/-! ## Art. 505: venta de la herencia yacente -/

/-- Art. 505: "Después de transcurridos cuatro años desde el fallecimiento de la
persona cuya herencia está en curaduría, el juez, a petición del curador y con
conocimiento de causa, podrá ordenar que se vendan todos los bienes
hereditarios existentes". -/
def puedeVenderseLaHerenciaYacente (mesesDesdeElFallecimiento : Nat) : Bool :=
  decide (48 ≤ mesesDesdeElFallecimiento)

/-! ## Art. 521: edad dudosa del guardador -/

/-- Art. 521: "Cuando no hubiere certidumbre acerca de la edad, se juzgará de ella
según el Art. 342". Se juzga con la edad media entre la menor y la mayor
compatibles, y con ella se aplica el Art. 520. -/
def puedeSerGuardadorDeEdadDudosa (menor mayor : Nat) : Bool :=
  puedeSerGuardador (Alimentos.edadMedia menor mayor)

/-- Si la edad aparente va de 16 a 20 años, la edad media es 18 y puede serlo. -/
example : puedeSerGuardadorDeEdadDudosa 16 20 = true := by decide
example : puedeSerGuardadorDeEdadDudosa 15 20 = false := by decide

/-! ## Arts. 548 y 549: asignación al guardador testamentario -/

/-- Art. 548: la asignación "se imputará a lo que de la décima de los frutos
hubiere de caber a dicho tutor o curador. Si valiere menos, tendrá derecho a que
se le complete su remuneración; pero si valiere más, no estará obligado a pagar
el exceso, mientras éste quepa en la cuota de bienes de que el testador pudo
disponer a su arbitrio." Lo que conserva, dada la décima y la cuota de libre
disposición que el exceso puede ocupar. -/
def remuneracionTestamentaria (asignacion decima libreDisposicion : Nat) : Nat :=
  if asignacion ≤ decima then decima else decima + min (asignacion - decima) libreDisposicion

theorem nunca_menos_que_la_decima (a d l : Nat) : d ≤ remuneracionTestamentaria a d l := by
  unfold remuneracionTestamentaria
  split <;> omega

theorem nunca_mas_que_lo_asignado_si_excede (a d l : Nat) (h : d < a) :
    remuneracionTestamentaria a d l ≤ a := by
  unfold remuneracionTestamentaria
  split <;> omega

/-- Art. 549: "Las excusas aceptadas privan al tutor o curador testamentario de la
asignación que se le haya hecho en remuneración de su trabajo. Pero las excusas
supervenientes le privarán solamente de una parte proporcional." La parte que
conserva es la del tiempo servido, en meses. -/
def asignacionConExcusa (asignacion mesesServidos mesesPrevistos : Nat) (superveniente : Bool) :
    Nat :=
  if superveniente then asignacion * min mesesServidos mesesPrevistos / mesesPrevistos else 0

example : asignacionConExcusa (usd 1200) 6 12 true = usd 600 := by decide
example : asignacionConExcusa (usd 1200) 6 12 false = 0 := by decide

/-! ## Art. 557: curadores sin décima -/

/-- Clases de guardador para el Art. 557. -/
inductive Clase where
  | tutorOCuradorGeneral
  | curadorDeBienesDeAusente
  | curadorDeDerechosDePostumo
  | curadorDeHerenciaYacente
  | curadorEspecial
  deriving DecidableEq, Repr

/-- Art. 557: "Los curadores de bienes de ausentes, los curadores de los derechos
eventuales de un póstumo, los curadores de una herencia yacente y los curadores
especiales, no tienen derecho a la décima." -/
def tieneDecima : Clase → Bool
  | .tutorOCuradorGeneral => true
  | _ => false

/-! ## Arts. 558 y 562: remoción -/

/-- Art. 558: causas de remoción, del numeral 1 al 5. "Por la cuarta de las
causas anteriores no podrá ser removido el tutor o curador que fuere ascendiente
o descendiente, o cónyuge del pupilo; pero se le asociará otro tutor o curador en
la administración." -/
def esRemovido (numeral : Nat) (ascendienteDescendienteOConyuge : Bool) : Bool :=
  decide (1 ≤ numeral ∧ numeral ≤ 5) && !(numeral == 4 && ascendienteDescendienteOConyuge)

example : esRemovido 4 true = false ∧ esRemovido 4 false = true ∧ esRemovido 2 true = true := by
  decide

/-- Art. 562: "El interino excluirá al propietario que no fuere ascendiente,
descendiente o cónyuge; y será agregado al que lo fuere." -/
def interinoExcluyeAlPropietario (ascendienteDescendienteOConyuge : Bool) : Bool :=
  !ascendienteDescendienteOConyuge

/-! ## Art. 569: la sala de la corporación -/

/-- Art. 569: "La mayoría de los miembros de una corporación, que tengan, según
sus estatutos, voto deliberativo, será considerada como una sala, o reunión legal
de la corporación entera." Es la mayoría absoluta de la Constitución. -/
def haySala (presentes miembrosConVoto : Nat) : Bool :=
  Constitucion.mayoriaAbsoluta presentes miembrosConVoto

/-- Art. 569: "La voluntad de la mayoría de la sala es la voluntad de la
corporación." Los estatutos pueden disponer otra cosa (dato). -/
def acuerdoDeLaCorporacion (votosAFavor presentes miembrosConVoto : Nat) : Bool :=
  haySala presentes miembrosConVoto && Constitucion.mayoriaAbsoluta votosAFavor presentes

/-- Con 20 miembros, 11 hacen sala y 6 de ellos forman la voluntad de la
corporación. -/
example : acuerdoDeLaCorporacion 6 11 20 = true := by decide
example : haySala 10 20 = false := by decide

end LeyesEcuador.CodigoCivil.Curadurias
