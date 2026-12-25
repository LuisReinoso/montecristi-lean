import LeyesEcuador.CodigoCivil.Plazos

/-!
# Efectos de la ley en el tiempo, derogación, domicilio y existencia de las personas (Código Civil, Arts. 5 a 80)

Autor: Daniel Sánchez

> La ley entrará en vigencia a partir de su promulgación en el Registro Oficial
> y por ende será obligatoria y se entenderá conocida de todos desde entonces.

Los días y los meses son números que crecen con el tiempo. Los lugares también
son números: solo importa si son el mismo.

Lean prueba que ninguna ley obliga antes de promulgarse (Arts. 5 y 6), que una
condición nunca se alarga por la ley nueva (Art. 7, regla 11), que el
prescribiente no pierde con poder elegir la ley que acorta el plazo (Art. 7,
regla 21) y que entre quienes mueren sin saberse el orden ninguno sobrevive al
otro (Art. 65).
-/

namespace LeyesEcuador.CodigoCivil.Preliminar

/-! ## Arts. 5 y 6: promulgación y vigencia -/

/-- Art. 6: "Podrá sin embargo, en la misma ley, designarse un plazo especial para
su vigencia a partir de su promulgación." Día en que empieza a regir. El plazo corre
completo hasta la media noche de su último día (Arts. 33 y 34) y no cuenta el día de
la promulgación (I-1503): la ley rige desde el día siguiente. -/
def vigenteDesde (promulgacion : Nat) (plazoEspecial : Option Nat) : Nat :=
  match plazoEspecial with
  | none => promulgacion
  | some n => promulgacion + n + 1

/-- Art. 5: "La ley no obliga sino en virtud de su promulgación por el Presidente
de la República." La fecha de promulgación es la del Registro Oficial; si no hay
publicación, no hay día desde el que obligue. -/
def obliga (promulgacion plazoEspecial : Option Nat) (hoy : Nat) : Bool :=
  match promulgacion with
  | none => false
  | some p => decide (vigenteDesde p plazoEspecial ≤ hoy)

theorem no_obliga_antes_de_promulgarse {p hoy : Nat} (e : Option Nat) (h : hoy < p) :
    obliga (some p) e hoy = false := by
  have h1 : p ≤ vigenteDesde p e := by
    cases e <;> simp only [vigenteDesde] <;> omega
  have h2 : ¬ vigenteDesde p e ≤ hoy := by omega
  simp [obliga, h2]

example : obliga (some 100) none 100 = true ∧ obliga (some 100) (some 30) 130 = false ∧
    obliga (some 100) (some 30) 131 = true := by decide

/-! ## Art. 7: conflicto entre leyes sucesivas -/

/-- Art. 7, regla 11: los derechos bajo condición "subsistirán por el tiempo que
hubiere señalado la ley precedente, a menos que excediere del plazo fijado por la
posterior, contado desde la fecha en que ésta principie a regir". Último día para
que se cumpla la condición. -/
def finDeLaCondicion (finLeyAnterior inicioLeyNueva plazoLeyNueva : Nat) : Nat :=
  min finLeyAnterior (inicioLeyNueva + plazoLeyNueva)

theorem la_ley_nueva_no_alarga (f i p : Nat) : finDeLaCondicion f i p ≤ f := Nat.min_le_left _ _

/-- Art. 7, regla 21: la prescripción empezada que una ley nueva acorta "podrá ser
regida por la primera o segunda, a voluntad del prescribiente; pero no podrá
acogerse a la segunda sino después de dos años de su promulgación." Se cuenta todo
el tiempo desde que empezó la prescripción, también para la segunda ley (I-1525).
Meses. -/
def prescribeConLeyNueva (corridos desdeLaLeyNueva plazoAnterior plazoNuevo : Nat) : Bool :=
  decide (plazoAnterior ≤ corridos) || (decide (plazoNuevo ≤ corridos) && decide (24 ≤ desdeLaLeyNueva))

/-- Quien ya cumplió el plazo de la ley anterior prescribió, diga lo que diga la
nueva. -/
theorem elegir_no_perjudica {c a : Nat} (d n : Nat) (h : a ≤ c) :
    prescribeConLeyNueva c d a n = true := by simp [prescribeConLeyNueva, h]

/-- La ley baja de quince a cinco años una prescripción que ya corrió diez: hay que
esperar dos años desde la promulgación. -/
example : prescribeConLeyNueva 143 23 180 60 = false ∧ prescribeConLeyNueva 144 24 180 60 = true := by
  decide

/-- Lo que se discute cuando la ley cambió. -/
inductive Cuestion where
  | formaDelTestamento
  | contenidoDelTestamento
  | representacionIntestada
  | particionDeLaHerencia
  | efectosDelContrato
  | penaPorInfringirElContrato
  | medioDePrueba
  | formaDeRendirLaPrueba
  deriving DecidableEq, Repr

/-- Hecho cuya fecha dice qué ley se aplica. -/
inductive Momento where
  | otorgamiento
  | muerte
  | infraccion
  | rendicionDeLaPrueba
  deriving DecidableEq, Repr

/-- Art. 7, regla 14: "Las solemnidades externas de los testamentos se sujetarán a
la ley que regía al tiempo de su otorgamiento". Regla 17: en la partición "se
observarán las reglas que regían al tiempo de la muerte de la persona a quien se
suceda". Regla 18: "En todo contrato se entenderán incorporadas las leyes vigentes
al tiempo de su celebración." La pena por infringirlo sigue "la ley bajo la cual se
hubiere cometido". Regla 19: "la forma en que debe rendirse la prueba estará sujeta
a la ley vigente al tiempo en que se rindiere". `otorgamiento` incluye la
celebración del contrato. -/
def momentoDeLaLey : Cuestion → Momento
  | .formaDelTestamento | .efectosDelContrato | .medioDePrueba => .otorgamiento
  | .contenidoDelTestamento | .representacionIntestada | .particionDeLaHerencia => .muerte
  | .penaPorInfringirElContrato => .infraccion
  | .formaDeRendirLaPrueba => .rendicionDeLaPrueba

/-- Un testamento puede quedar regido por dos leyes a la vez. -/
theorem testamento_con_dos_leyes :
    momentoDeLaLey .formaDelTestamento ≠ momentoDeLaLey .contenidoDelTestamento := by decide

/-! ## Arts. 9, 11 y 14: nulidad, renuncia y ecuatorianos en el exterior -/

/-- Art. 9: "Los actos que prohíbe la ley son nulos y de ningún valor; salvo en
cuanto designe expresamente otro efecto que el de nulidad para el caso de
contravención." -/
def nuloPorProhibido (prohibido designaOtroEfecto : Bool) : Bool := prohibido && !designaOtroEfecto

/-- Art. 11: los derechos se renuncian "con tal que sólo miren al interés individual
del renunciante, y que no esté prohibida su renuncia." -/
def derechoRenunciable (soloInteresIndividual renunciaProhibida : Bool) : Bool :=
  soloInteresIndividual && !renunciaProhibida

/-- Materias en que la ley sigue al ecuatoriano que reside fuera. -/
inductive Materia where
  /-- Numeral 1; dice si el acto debe verificarse en el Ecuador. -/
  | estadoYCapacidad (actoEnElEcuador : Bool)
  /-- Numeral 2; dice si el cónyuge o pariente es ecuatoriano. -/
  | familia (parienteEcuatoriano : Bool)
  | otra
  deriving DecidableEq, Repr

/-- Art. 14: los ecuatorianos en lugar extraño siguen sujetos a la ley ecuatoriana en
su estado y capacidad "con tal que éstos deban verificarse en el Ecuador", y en las
relaciones de familia "pero sólo respecto de su cónyuge y parientes ecuatorianos." -/
def leSigueLaLeyEcuatoriana : Materia → Bool
  | .estadoYCapacidad e => e
  | .familia p => p
  | .otra => false

/-! ## Art. 20: palabras que designan a un solo sexo -/

/-- Art. 20: palabras como "hombre" o "persona" comprenden "ambos sexos en las
disposiciones de las leyes, a menos que, por la naturaleza de la disposición o el
contexto, se limiten manifiestamente a uno solo." Las que designan el sexo femenino
"no se aplicarán al otro sexo, a menos que la ley las extienda a él expresamente."
`salvedad` es la limitación en el primer caso y la extensión en el segundo. -/
def comprendeAmbosSexos (designaSoloAlFemenino salvedad : Bool) : Bool :=
  if designaSoloAlFemenino then salvedad else !salvedad

/-! ## Arts. 24 y 25: filiación -/

/-- Art. 24: "Se establece la filiación, y las correspondientes paternidad y
maternidad" por uno de estos tres medios. -/
inductive Filiacion where
  /-- Literal a). -/
  | matrimonioOUnionDeHecho
  /-- Literal b). -/
  | reconocimiento
  /-- Literal c); dice si el padre o madre confesó serlo o se allanó. -/
  | declaracionJudicial (confesoOSeAllano : Bool)
  deriving DecidableEq, Repr

/-- Art. 25: en la declaración judicial "los padres tendrán todas las obligaciones de
tales, pero no podrán exigir ningún derecho, ni siquiera el de herencia, frente a los
hijos a quienes no reconocieron voluntariamente." Hay reconocimiento voluntario
también "cuando el padre o madre confiesan serlo, o se allanan a la demanda del
hijo". -/
def padreTieneDerechos : Filiacion → Bool
  | .declaracionJudicial voluntario => voluntario
  | _ => true

theorem solo_el_forzado_pierde (f : Filiacion) :
    padreTieneDerechos f = false ↔ f = .declaracionJudicial false := by
  cases f <;> simp [padreTieneDerechos]

/-! ## Art. 32: presunciones -/

/-- Art. 32: "Se permitirá probar la no existencia del hecho que legalmente se
presume", "a menos que la ley misma rechace expresamente esta prueba"; y si se
presume de derecho "se entiende que es inadmisible la prueba contraria". -/
def admitePruebaContraria (presumeDeDerecho leyRechazaLaPrueba : Bool) : Bool :=
  !presumeDeDerecho && !leyRechazaLaPrueba

/-! ## Arts. 37, 38 y 39: derogación -/

/-- Art. 37: la derogación es expresa o es tácita "cuando la nueva ley contiene
disposiciones que no pueden conciliarse con las de la ley anterior." Art. 39: "La ley
especial anterior no se deroga por la general posterior, si no se expresa." -/
def deroga (expresa inconciliable anteriorEspecial nuevaGeneral : Bool) : Bool :=
  expresa || (inconciliable && !(anteriorEspecial && nuevaGeneral))

example : deroga false true true true = false ∧ deroga true false true true = true ∧
    deroga false true true false = true := by decide

/-- Art. 38: "La derogación tácita deja vigente en las leyes anteriores, aunque versen
sobre la misma materia, todo aquello que no pugna con las disposiciones de la nueva
ley." Artículos de la ley anterior que siguen vigentes. -/
def vigentesTrasLaTacita (articulos : List Nat) (pugna : Nat → Bool) : List Nat :=
  articulos.filter fun a => !pugna a

theorem sigue_vigente_lo_que_no_pugna (l : List Nat) (p : Nat → Bool) (a : Nat) :
    a ∈ vigentesTrasLaTacita l p ↔ a ∈ l ∧ p a = false := by
  simp [vigentesTrasLaTacita]

/-! ## Arts. 52, 53, 54, 58 y 59: domicilio civil -/

/-- Lo que decide el domicilio de una persona. Los lugares son números. -/
inductive Situacion where
  | fuerzaPublicaEnServicio (lugarDondeSirve : Nat)
  | bajoPatriaPotestad (domicilioDeQuienLaEjerce : Nat)
  | bajoGuarda (domicilioDelGuardador : Nat)
  | empleadoEnLaMismaCasa (domicilioDelEmpleador : Nat)
  /-- Lugares con circunstancias constitutivas de domicilio, y dónde reside. -/
  | general (asientos : List Nat) (residencia : Nat)
  deriving DecidableEq, Repr

/-- Art. 53: el domicilio de la Fuerza Pública "en servicio activo, será el lugar en
que se hallaren sirviendo." Art. 58: "El que vive bajo patria potestad sigue el
domicilio de quien la ejerce, y el que se halla bajo tutela o curaduría, el de su
tutor o curador." Art. 59: el de una persona es también el de sus dependientes "que
residan en la misma casa que ella". Art. 54: "La mera residencia hará las veces de
domicilio civil respecto de las personas que no lo tuvieren en otra parte." Art. 52:
si varias secciones concurren, "se entenderá que en todas ellas lo tiene." -/
def domicilios : Situacion → List Nat
  | .fuerzaPublicaEnServicio l | .bajoPatriaPotestad l | .bajoGuarda l
  | .empleadoEnLaMismaCasa l => [l]
  | .general [] r => [r]
  | .general as _ => as

/-- Nadie queda sin domicilio civil. -/
theorem todos_tienen_domicilio (s : Situacion) : domicilios s ≠ [] := by
  unfold domicilios
  split <;> simp_all

/-- Art. 52: para las cosas "que dicen relación especial a una de dichas secciones
exclusivamente, sólo ésta será, para tales casos, el domicilio civil del
individuo." -/
def domiciliosParaElAsunto (s : Situacion) (seccionEspecial : Option Nat) : List Nat :=
  match seccionEspecial with
  | some l => if (domicilios s).contains l then [l] else domicilios s
  | none => domicilios s

example : domiciliosParaElAsunto (.general [1, 2] 3) none = [1, 2] ∧
    domiciliosParaElAsunto (.general [1, 2] 3) (some 2) = [2] ∧
    domicilios (.general [] 3) = [3] := by decide

/-! ## Arts. 60, 63 y 65: principio y fin de la existencia -/

/-- Art. 60: la existencia legal empieza "desde que es separada completamente de su
madre." La criatura que perece antes "se reputará no haber existido jamás." "Se presume
que la criatura nace con vida": solo la prueba de lo contrario la excluye. -/
def existioLegalmente (separadaCompletamente probadoQueNacioSinVida : Bool) : Bool :=
  separadaCompletamente && !probadoQueNacioSinVida

/-- A quién van los derechos suspensos del que está por nacer. -/
inductive Destino where
  | reciennacido
  | otrasPersonas
  deriving DecidableEq, Repr

/-- Art. 63: si el nacimiento constituye un principio de existencia, el recién nacido
goza de los derechos "como si hubiese existido al tiempo en que le correspondieron."
Si no, "pasarán estos derechos a otras personas, como si la criatura no hubiese jamás
existido." -/
def destinoDeLosDerechos (separada sinVida : Bool) : Destino :=
  if existioLegalmente separada sinVida then .reciennacido else .otrasPersonas

/-- Art. 65: si no puede saberse el orden de los fallecimientos se procede "como si
dichas personas hubiesen perecido en un mismo momento, y ninguna de ellas hubiese
sobrevivido a las otras." ¿`a` sobrevivió a `b`? El orden desconocido es `none`; si se
conoce, son los momentos de cada muerte. -/
def sobrevivio (orden : Option (Nat × Nat)) : Bool :=
  match orden with
  | none => false
  | some (a, b) => decide (b < a)

example : sobrevivio none = false ∧ sobrevivio (some (5, 3)) = true := by decide

theorem no_se_sobreviven_mutuamente (a b : Nat) :
    (sobrevivio (some (a, b)) && sobrevivio (some (b, a))) = false := by
  simp only [sobrevivio, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-! ## Arts. 74, 78 y 80: bienes del desaparecido -/

/-- Art. 74: los poseedores provisionales venden muebles "si el juez lo creyere
conveniente"; los bienes raíces no se enajenan antes de la posesión definitiva "sino
por causa necesaria o de utilidad evidente declarada por el juez." "La venta de
cualquier parte de los bienes del desaparecido se hará en pública subasta." El juez
declara la conveniencia o la causa según el bien. -/
def ventaDelProvisionalVale (declaradaPorElJuez enPublicaSubasta : Bool) : Bool :=
  declaradaPorElJuez && enPublicaSubasta

/-- Art. 78: quien reclama un derecho que supone la muerte en la fecha presunta "no
estará obligado a probar que éste ha muerto verdaderamente en esa fecha"; quien
necesita que haya muerto "antes o después de esa fecha, estará obligado a probarlo".
Días. -/
def debeProbarLaFechaDeMuerte (fechaPresunta fechaQueAlega : Nat) : Bool :=
  fechaPresunta != fechaQueAlega

/-- Art. 80: el desaparecido pide la revocatoria "en cualquier tiempo que se
presente"; las demás personas "no podrán pedirla sino dentro de los respectivos plazos
de prescripción, contados desde la fecha de la verdadera muerte". Meses. -/
def puedePedirRevocatoria (esElDesaparecido : Bool) (mesesDesdeLaMuerte plazo : Nat) : Bool :=
  esElDesaparecido || decide (mesesDesdeLaMuerte < plazo)

theorem el_desaparecido_siempre_puede (m p : Nat) : puedePedirRevocatoria true m p = true := rfl

end LeyesEcuador.CodigoCivil.Preliminar
