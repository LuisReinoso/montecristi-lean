import LeyesEcuador.CodigoCivil.Sucesiones

/-!
# Póstumo, patria potestad, emancipación y adopción (Código Civil, Arts. 243 a 326)

Autor: Daniel Sánchez

> Que sea mayor de treinta años, y tenga, por los menos, catorce años más que
> el menor adoptado.

Los montos están en centavos y cada división se redondea hacia abajo (I-01).
Los plazos de días no cuentan el día inicial (I-1503). Las edades son años
cumplidos; en la adopción, el "mayor de treinta años" del Art. 316 y el "más
de diez y ocho años" del Art. 321 se leen como años cumplidos (I-1520).

Lean prueba, entre otras cosas, que la emancipación legal por edad coincide
con la mayoría de edad del Art. 21 y que el adoptante siempre es mayor de edad
(Art. 316).
-/

namespace LeyesEcuador.CodigoCivil.Familia

open LeyesEcuador.CodigoCivil

/-! ## Art. 243: denuncia del embarazo -/

/-- Art. 243: la denuncia del embarazo de la viuda "deberá hacerse dentro de
los treinta días subsiguientes al día en que tuvo conocimiento de la muerte del
marido." -/
def denunciaATiempo (diasDesdeElConocimiento : Nat) : Bool := decide (diasDesdeElConocimiento ≤ 30)

/-! ## Arts. 285, 286 y 288: usufructo legal y peculio -/

/-- Origen de un bien del hijo de familia. -/
inductive Origen where
  /-- Art. 285, numeral 1: "Los bienes adquiridos por el hijo, en el ejercicio
  de todo empleo, de toda profesión liberal, de toda industria, de todo oficio
  mecánico;" -/
  | trabajo
  /-- Art. 285, numeral 2: donación, herencia o legado con usufructo dejado al
  hijo. -/
  | gratuitoConUsufructoDelHijo
  /-- Art. 285, numeral 3: herencias por incapacidad, indignidad o
  desheredamiento del padre. -/
  | porIndignidadDelPadre
  | otro
  deriving Repr, DecidableEq

/-- Art. 285: los padres gozan "del usufructo de todos los bienes del hijo de
familia", salvo los tres numerales. Art. 286: "no gozarán del usufructo legal
sino hasta la emancipación del hijo." -/
def usufructoLegal (o : Origen) (emancipado : Bool) : Bool :=
  !emancipado && o == .otro

/-- Art. 288: "El hijo de familia será considerado como mayor de edad para la
administración y goce de su peculio profesional o industrial." -/
def administraComoMayor (o : Origen) : Bool := o == .trabajo

theorem peculio_profesional_sin_usufructo (e : Bool) :
    usufructoLegal .trabajo e = false ∧ administraComoMayor .trabajo = true := by
  cases e <;> decide

/-! ## Arts. 295 y 296: actos del hijo de familia -/

/-- Art. 295: si el hijo toma dinero a interés o compra al fiado fuera del giro
ordinario de su peculio sin autorización escrita, "no quedará obligado por
estos contratos, sino hasta el monto del beneficio que haya reportado de
ellos." Art. 296: lo que el padre autoriza obliga "subsidiariamente al hijo,
hasta el monto del beneficio que éste hubiere reportado". Lo que debe el hijo. -/
def debeElHijo (deuda beneficio : Nat) (limitado : Bool) : Nat :=
  if limitado then min deuda beneficio else deuda

/-! ## Arts. 310 y 311: emancipación -/

/-- Art. 310: la emancipación legal se efectúa "1. Por la muerte del padre,
cuando no existe la madre;" "3. Por la sentencia que da la posesión de los
bienes del padre o madre ausente; y," numeral 4, por la edad. -/
def emancipacionLegal (edad : Nat) (muerteSinElOtroPadre posesionDeBienesDelAusente : Bool) :
    Bool :=
  decide (18 ≤ edad) || muerteSinElOtroPadre || posesionDeBienesDelAusente

/-- Por edad, se emancipa quien es mayor de edad (Art. 21). -/
theorem emancipacion_por_edad (e : Nat) : emancipacionLegal e false false = esMayorDeEdad e := by
  simp [emancipacionLegal, esMayorDeEdad]

/-- Art. 311, numeral 4: hay emancipación judicial por sentencia que declare a
ambos padres "culpados de un delito a que se aplique la pena de cuatro años de
reclusión, u otra de igual o mayor gravedad." Meses de la pena. -/
def emancipacionPorPena (mesesDePenaDeAmbos : Nat) : Bool := decide (48 ≤ mesesDePenaDeAmbos)

/-! ## Arts. 314, 316, 318, 319 y 321: adopción

Estas reglas y la del Art. 326 son las del texto del Código Civil. Las que se aplican son las del
Código de la Niñez y Adolescencia (R.O. 737, 3-I-2003, reformado en el R.O.-8S. 347, 14-VIII-2026),
que es la ley especial (Art. 4; I-1542). Van al final de cada tema, con el nombre `aplicable`. -/

/-- Art. 314: "Sólo para los efectos de la adopción se tendrá como menor de
edad al que no cumple 21 años." -/
def adoptable (edad : Nat) : Bool := decide (edad < 21)

/-- Art. 316: el adoptante debe ser capaz, tener recursos, "que sea mayor de
treinta años, y tenga, por los menos, catorce años más que el menor
adoptado." Art. 318: los célibes, viudos o divorciados solo adoptan a personas
de su mismo sexo, salvo que tengan "una diferencia de edad de cuarenta años,
como mínimo". Art. 319: en las personas casadas "se tomará en cuenta la edad
del marido". `edadDelAdoptante` es la que el artículo manda considerar. -/
structure Adopcion where
  edadDelAdoptante : Nat
  edadDelAdoptado : Nat
  capazYConRecursos : Bool := true
  casado : Bool := false
  mismoSexo : Bool := true
  informeFavorable : Bool := false
  deriving Repr

/-- Arts. 314, 316 y 318: requisitos de edad y de sexo. -/
def requisitosDeAdopcion (a : Adopcion) : Bool :=
  adoptable a.edadDelAdoptado && a.capazYConRecursos && decide (30 ≤ a.edadDelAdoptante) &&
    decide (a.edadDelAdoptado + 14 ≤ a.edadDelAdoptante) &&
    (a.casado || a.mismoSexo ||
      (a.informeFavorable && decide (a.edadDelAdoptado + 40 ≤ a.edadDelAdoptante)))

/-- El adoptante siempre es mayor de edad. -/
theorem adoptante_mayor (a : Adopcion) (h : requisitosDeAdopcion a = true) :
    esMayorDeEdad a.edadDelAdoptante = true := by
  simp only [requisitosDeAdopcion, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [esMayorDeEdad, decide_eq_true_eq]
  omega

example : requisitosDeAdopcion ⟨35, 10, true, false, true, false⟩ = true ∧
    requisitosDeAdopcion ⟨35, 22, true, false, true, false⟩ = false ∧
    requisitosDeAdopcion ⟨45, 10, true, false, false, true⟩ = false ∧
    requisitosDeAdopcion ⟨50, 10, true, false, false, true⟩ = true := by decide

/-- Una adopción según el Código de la Niñez y Adolescencia. En una pareja, `edadDelAdoptante` es la
de la persona más joven. -/
structure AdopcionAplicable where
  edadDelAdoptante : Nat
  edadDelAdoptado : Nat
  /-- La persona adulta está en una de las cuatro excepciones: pariente hasta el quinto grado,
  acogimiento previo, crianza en el hogar o hijo de la pareja. -/
  excepcionDeAdulto : Bool := false
  esHijoDeLaPareja : Bool := false
  sonParientes : Bool := false
  /-- Meses de unión, si adopta una pareja. -/
  mesesDeUnion : Option Nat := none
  parejaDeDistintoSexo : Bool := true
  /-- Domicilio, capacidad, salud, recursos, antecedentes e idoneidad: los juzga la autoridad. -/
  cumpleLosDemasRequisitos : Bool := true
  deriving Repr

/-- Edad de la persona adoptada (Código de la Niñez, Art. 157): menos de 18 años; con una excepción,
menos de 21. -/
def adoptableAplicable (a : AdopcionAplicable) : Bool :=
  decide (a.edadDelAdoptado < 18) || (a.excepcionDeAdulto && adoptable a.edadDelAdoptado)

/-- Diferencia de edad (Código de la Niñez, Art. 159, numeral 5): de 14 a 45 años; desde 10 con el
hijo de la pareja; sin límites entre parientes. -/
def diferenciaDeEdadAplicable (a : AdopcionAplicable) : Bool :=
  a.sonParientes ||
    (decide (a.edadDelAdoptado + (if a.esHijoDeLaPareja then 10 else 14) ≤ a.edadDelAdoptante) &&
      decide (a.edadDelAdoptante ≤ a.edadDelAdoptado + 45))

/-- Requisitos que se aplican (Código de la Niñez, Arts. 157 y 159; I-1542): adoptante mayor de 25
años y, si es una pareja, de distinto sexo y con más de tres años de unión. La edad se lee en años
cumplidos (I-1520). -/
def requisitosAplicables (a : AdopcionAplicable) : Bool :=
  adoptableAplicable a && decide (25 ≤ a.edadDelAdoptante) && diferenciaDeEdadAplicable a &&
    a.cumpleLosDemasRequisitos &&
    match a.mesesDeUnion with
    | none => true
    | some m => a.parejaDeDistintoSexo && decide (36 < m)

/-- Las dos leyes coinciden en un límite: nadie se adopta desde los 21 años. -/
theorem nadie_se_adopta_desde_los_21 (a : AdopcionAplicable) (h : requisitosAplicables a = true) :
    a.edadDelAdoptado < 21 := by
  simp only [requisitosAplicables, adoptableAplicable, adoptable, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h
  omega

/-- A los 26 años ya se puede adoptar, aunque el Art. 316 pida treinta. A los 60 no se adopta a un
niño de 10 que no es pariente, aunque el Código Civil no ponga tope. -/
example : requisitosAplicables { edadDelAdoptante := 26, edadDelAdoptado := 5 } = true ∧
    requisitosDeAdopcion ⟨26, 5, true, false, true, false⟩ = false ∧
    requisitosAplicables { edadDelAdoptante := 60, edadDelAdoptado := 10 } = false ∧
    requisitosDeAdopcion ⟨60, 10, true, false, true, false⟩ = true := by decide

/-- Una persona de 19 años solo se adopta con una excepción, y una pareja necesita más de tres años. -/
example : requisitosAplicables { edadDelAdoptante := 40, edadDelAdoptado := 19 } = false ∧
    requisitosAplicables
      { edadDelAdoptante := 40, edadDelAdoptado := 19, excepcionDeAdulto := true } = true ∧
    requisitosAplicables
      { edadDelAdoptante := 40, edadDelAdoptado := 5, mesesDeUnion := some 36 } = false := by decide

/-- Art. 321: "Si el menor fuere adulto, se requerirá su expreso
consentimiento." "Si el menor tuviere más de diez y ocho años, no será
necesaria la autorización de sus padres naturales, siendo suficiente su
consentimiento manifestado por escrito." El menor adulto es el que dejó de
ser impúber (I-1502). -/
def consientenLosPadres (edadDelAdoptado : Nat) : Bool := decide (edadDelAdoptado < 18)

def consienteElAdoptado (edadDelAdoptado : Nat) : Bool := !esImpuber edadDelAdoptado

/-- Quien ya no necesita a sus padres consiente por sí mismo. -/
theorem sin_padres_consiente_el (e : Nat) (h : consientenLosPadres e = false) :
    consienteElAdoptado e = true := by
  simp only [consientenLosPadres, decide_eq_false_iff_not] at h
  simp only [consienteElAdoptado, esImpuber]
  simp
  omega

/-- Consentimiento que se aplica (Código de la Niñez, Art. 161): el de la persona adolescente, desde
los 12 años sin distinguir el sexo. A los niños se les escucha. -/
def consienteElAdoptadoAplicable (edadDelAdoptado : Nat) : Bool := decide (12 ≤ edadDelAdoptado)

/-! ## Art. 326: herencia de los padres del adoptante -/

/-- Art. 326: concurriendo los padres del adoptante "con uno o más menores
adoptados, exclusivamente, la herencia se dividirá en dos partes iguales, una
para dicho padre o padres, y otra para él o los adoptados." Lo que toca a los
padres y a cada adoptado. -/
def repartoConAdoptados (herencia adoptados : Nat) : Nat × Nat :=
  (herencia / 2, herencia / 2 / adoptados)

/-- El reparto que se aplica (I-1542): la persona adoptada se asimila en todo a un hijo consanguíneo
(Código de la Niñez, Art. 152; Constitución, Art. 69, numeral 6), y los hijos excluyen a los padres
del causante. -/
def repartoAplicable (herencia adoptados : Nat) : Nat × Nat := (0, herencia / adoptados)

/-- Con una herencia de US$ 1.000 y dos adoptados, cada uno recibe 500 y no 250. -/
example : repartoAplicable (usd 1000) 2 = (0, usd 500) ∧
    repartoConAdoptados (usd 1000) 2 = (usd 500, usd 250) := by decide

end LeyesEcuador.CodigoCivil.Familia
