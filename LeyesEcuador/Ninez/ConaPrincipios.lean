import LeyesEcuador.CodigoCivil.Personas
import LeyesEcuador.COIP.MedidasCautelares
import LeyesEcuador.COIP.Responsabilidad

/-!
# Edades, interés superior y supervivencia (Código de la Niñez y Adolescencia, Arts. 2 a 36)

Autor: Daniel Sánchez

A quién protege el Código (Arts. 2, 4 y 5), qué exige el interés superior (Arts. 11 y 12),
el plazo para denunciar (Art. 17), la mujer embarazada privada de libertad (Art. 23), las
prohibiciones de venta y la atención de salud (Arts. 25, 27 y 30) y los apellidos de la
inscripción (Arts. 35 y 36).

Lean prueba que las edades son las del Art. 21 del Código Civil, que la duda sobre la edad
protege igual que en el COIP y que los noventa días del Art. 23 son los del Art. 537 del COIP.

La edad son los años cumplidos. "Mayor de quince años" y otras fórmulas parecidas se leen como
quince años cumplidos (I-1901).
-/

namespace LeyesEcuador.Ninez

/-! ## Arts. 2, 4 y 5: a quién protege el Código -/

/-- Las clases de edad del Art. 4 y la mayoría de edad. -/
inductive ClaseDeEdad where
  | nino
  | adolescente
  | adulto
  deriving Repr, DecidableEq

/-- Art. 4: "Niño o niña es la persona que no ha cumplido doce años de edad." -/
def esNino (edad : Nat) : Bool := decide (edad < 12)

/-- Art. 4: "Adolescente es la persona de ambos sexos entre doce y dieciocho años de edad." Al
cumplir dieciocho se deja de serlo (Art. 2). -/
def esAdolescente (edad : Nat) : Bool := decide (12 ≤ edad) && decide (edad < 18)

/-- Clase que corresponde a una edad conocida. -/
def claseDeEdad (edad : Nat) : ClaseDeEdad :=
  if esNino edad then .nino else if esAdolescente edad then .adolescente else .adulto

/-- Las dos leyes coinciden: niño es el impúber del Código Civil. -/
theorem nino_es_impuber (e : Nat) : esNino e = CodigoCivil.esImpuber e := rfl

/-- Las dos leyes coinciden en quién es adolescente (Código Civil, Art. 21). -/
theorem adolescente_como_codigo_civil (e : Nat) :
    esAdolescente e = CodigoCivil.esAdolescente e := by
  unfold esAdolescente CodigoCivil.esAdolescente CodigoCivil.esImpuber
  by_cases h : e < 12
  · have : ¬ 12 ≤ e := by omega
    simp [h, this]
  · have : 12 ≤ e := by omega
    simp [h, this]

example : claseDeEdad 11 = .nino ∧ claseDeEdad 12 = .adolescente ∧
    claseDeEdad 17 = .adolescente ∧ claseDeEdad 18 = .adulto := by decide

/-- Art. 2: las normas "son aplicables a todo ser humano, desde su concepción hasta que cumpla
dieciocho años de edad." Y: "Por excepción, protege a personas que han cumplido dicha edad, en los
casos expresamente contemplados en este Código." `edad` es `none` antes de nacer. -/
def protegidaPorElCodigo (edad : Option Nat) (casoExpreso : Bool) : Bool :=
  match edad with
  | none => true
  | some e => decide (e < 18) || casoExpreso

example : protegidaPorElCodigo none false = true ∧ protegidaPorElCodigo (some 18) false = false ∧
    protegidaPorElCodigo (some 20) true = true := by decide

/-- Art. 5: "Cuando exista duda sobre la edad de una persona, se presumirá que es niño o niña antes
que adolescente; y que es adolescente, antes que mayor de dieciocho años." Si la edad está entre
`minima` y `minima + rango`, se presume la clase de la menor edad posible. -/
def clasePresumida (minima _rango : Nat) : ClaseDeEdad := claseDeEdad minima

/-- Mientras quepa que la persona tenga menos de dieciocho años, no se la presume adulta. -/
theorem duda_nunca_presume_adulto {m : Nat} (r : Nat) (h : m < 18) :
    clasePresumida m r ≠ .adulto := by
  simp only [clasePresumida, claseDeEdad, esNino, esAdolescente]
  by_cases h1 : m < 12
  · simp [h1]
  · have : 12 ≤ m := by omega
    simp [h1, this, h]

/-- La duda tampoco lleva al COIP: mientras no se acredite la edad, nadie queda sometido a él. -/
theorem duda_no_lleva_al_coip : COIP.sometidaAlCOIP none = false := rfl

/-- Con la edad acreditada, el COIP deja fuera a todo niño, niña y adolescente del Art. 4. -/
theorem fuera_del_coip (e : Nat) :
    COIP.sometidaAlCOIP (some e) = decide (claseDeEdad e = .adulto) := by
  simp only [COIP.sometidaAlCOIP, claseDeEdad, esNino, esAdolescente]
  by_cases h1 : e < 12
  · have : ¬ 18 ≤ e := by omega
    simp [h1, this]
  · by_cases h2 : e < 18
    · have h3 : ¬ 18 ≤ e := by omega
      have h4 : 12 ≤ e := by omega
      simp [h1, h2, h3, h4]
    · have h3 : 18 ≤ e := by omega
      simp [h1, h2, h3]

/-! ## Plazos que piden "más de" cierto tiempo -/

/-- Un tiempo de `meses` cumplidos y `dias` sueltos pasa de `limite` meses. Seis meses justos no son
"más de seis meses"; seis meses y un día, sí. Lo usan los Arts. 112, 113 y 159. -/
def masDeMeses (limite meses dias : Nat) : Bool :=
  decide (limite < meses) || (decide (meses = limite) && decide (0 < dias))

example : masDeMeses 6 6 0 = false ∧ masDeMeses 6 6 1 = true ∧ masDeMeses 6 7 0 = true ∧
    masDeMeses 6 5 30 = false := by decide

/-! ## Arts. 11 y 12: interés superior y prioridad -/

/-- Art. 11: "Nadie podrá invocarlo contra norma expresa y sin escuchar previamente la opinión del
niño, niña o adolescente involucrado, que esté en condiciones de expresarla." Cada una de las dos
cosas impide invocar el interés superior (I-1902). -/
def interesSuperiorInvocable (contraNormaExpresa opinionEscuchada enCondicionesDeExpresarla :
    Bool) : Bool :=
  !contraNormaExpresa && (opinionEscuchada || !enCondicionesDeExpresarla)

/-- Sin oír a quien puede expresarse, no cabe invocarlo aunque no haya norma en contra. -/
theorem sin_escuchar_no_se_invoca (c : Bool) : interesSuperiorInvocable c false true = false := by
  cases c <;> rfl

/-- Art. 12: "Se dará prioridad especial a la atención de niños y niñas menores de seis años." -/
def prioridadEspecial (edad : Nat) : Bool := decide (edad < 6)

/-- Art. 12: "En caso de conflicto, los derechos de los niños, niñas y adolescentes prevalecen sobre
los derechos de los demás." Quién prevalece, según si cada parte es menor de edad: `some true` es la
primera. Entre dos menores de edad, o entre dos adultos, esta regla no decide. -/
def prevalece (edadA edadB : Nat) : Option Bool :=
  match decide (edadA < 18), decide (edadB < 18) with
  | true, false => some true
  | false, true => some false
  | _, _ => none

example : prevalece 10 40 = some true ∧ prevalece 40 10 = some false ∧ prevalece 5 16 = none := by
  decide

/-! ## Art. 17: denuncia -/

/-- Art. 17: quien conozca la violación de un derecho "está obligada a denunciarla ante la autoridad
competente, en un plazo máximo de cuarenta y ocho horas." -/
def denunciaATiempo (horasDesdeElConocimiento : Nat) : Bool :=
  decide (horasDesdeElConocimiento ≤ 48)

example : denunciaATiempo 48 = true ∧ denunciaATiempo 49 = false := by decide

/-! ## Art. 23: mujer embarazada -/

/-- Art. 23: "Se sustituirá la aplicación de penas y medidas privativas de libertad a la mujer
embarazada hasta noventa días después del parto, debiendo el Juez disponer las medidas cautelares
que sean del caso." Y: "El Juez podrá ampliar este plazo en el caso de madres de hijos con
discapacidad grave y calificada por el organismo pertinente, por todo el tiempo que sea menester".

`diasDesdeElParto` es `none` durante el embarazo. `diasAmpliados` es lo que decide el juez. -/
def privacionDeLibertadSustituida (diasDesdeElParto : Option Nat)
    (hijoConDiscapacidadGraveCalificada : Bool) (diasAmpliados : Nat) : Bool :=
  match diasDesdeElParto with
  | none => true
  | some d => decide (d ≤ 90 + if hijoConDiscapacidadGraveCalificada then diasAmpliados else 0)

/-- Sin ampliación, el Art. 23 y el Art. 537, numeral 1, del COIP dan el mismo plazo. -/
theorem noventa_dias_como_coip (d : Option Nat) (a : Nat) :
    privacionDeLibertadSustituida d false a = COIP.casoEspecialPorMaternidad d false := by
  cases d <;> simp [privacionDeLibertadSustituida, COIP.casoEspecialPorMaternidad]

/-- Una ampliación que no viene de una discapacidad grave calificada no vale. -/
theorem ampliacion_solo_por_discapacidad {d : Nat} (a : Nat) (h : 90 < d) :
    privacionDeLibertadSustituida (some d) false a = false := by
  simp [privacionDeLibertadSustituida]
  omega

/-- La ampliación del Art. 23 no tiene tope: puede pasar de los 180 días del COIP. -/
example : privacionDeLibertadSustituida (some 200) true 365 = true ∧
    COIP.casoEspecialPorMaternidad (some 200) true = false := by decide

/-! ## Arts. 25, 27 y 30: salud -/

/-- Art. 25: la atención especial del parto alcanza a "madres adolescentes y de niños o niñas con
peso inferior a dos mil quinientos gramos." -/
def atencionEspecialDelParto (edadDeLaMadre pesoEnGramos : Nat) : Bool :=
  esAdolescente edadDeLaMadre || decide (pesoEnGramos < 2500)

example : atencionEspecialDelParto 25 2500 = false ∧ atencionEspecialDelParto 25 2499 = true ∧
    atencionEspecialDelParto 17 3200 = true := by decide

/-- Lo que el último inciso del Art. 27 prohíbe vender, y lo demás. -/
inductive Producto where
  | estupefacientes
  | psicotropicosOAdictivos
  | bebidasAlcoholicas
  | pegamentosIndustriales
  | tabaco
  | armasDeFuego
  | explosivos
  | otro
  deriving Repr, DecidableEq

/-- Art. 27: "Se prohíbe la venta de estupefacientes, substancias psicotrópicas y otras que puedan
producir adicción, bebidas alcohólicas, pegamentos industriales, tabaco, armas de fuego y explosivos
de cualquier clase, a niños, niñas y adolescentes." -/
def ventaProhibida (p : Producto) (edadDelComprador : Nat) : Bool :=
  decide (p ≠ .otro) && decide (edadDelComprador < 18)

/-- La prohibición del Art. 27 termina a los dieciocho años; otras leyes pueden prohibir la venta a
cualquier edad. -/
theorem adulto_fuera_del_art27 (p : Producto) {e : Nat} (h : 18 ≤ e) :
    ventaProhibida p e = false := by
  have : ¬ e < 18 := by omega
  simp [ventaProhibida, this]

/-- Los pretextos que el Art. 30 rechaza para negar la atención de emergencia. -/
inductive Pretexto where
  | faltaElRepresentante
  | sinRecursos
  | sinCupo
  | origenDeLaEmergencia
  | circunstanciaSimilar
  deriving Repr, DecidableEq

/-- Art. 30, numeral 1: deben atender las emergencias "sin exigir pagos anticipados ni garantías de
ninguna naturaleza." Y: "No se podrá negar esta atención a pretexto de la ausencia del representante
legal, la carencia de recursos económicos, la falta de cupo, la causa u origen de la emergencia u
otra circunstancia similar". Ningún pretexto justifica la negativa. -/
def puedeNegarseLaEmergencia (_pretextos : List Pretexto) : Bool := false

/-- Art. 30, numeral 9: la lactancia materna se incentiva "por lo menos hasta el primer año de
vida". En meses. -/
def lactanciaIncentivada (mesesDeEdad : Nat) : Bool := decide (mesesDeEdad ≤ 12)

/-! ## Arts. 35 y 36: apellidos de la inscripción -/

/-- Apellidos con los que se inscribe al nacer. -/
inductive Apellidos where
  | paternoYMaterno
  | losDeQuienInscribe
  /-- "con dos nombres y dos apellidos de uso común en el país", por orden judicial o
  administrativa. -/
  | deUsoComunPorOrden
  deriving Repr, DecidableEq

/-- Art. 35: inscripción "con los apellidos paterno y materno que les correspondan." Art. 36:
"Cuando se desconozca la identidad de uno de los progenitores, el niño, niña o adolescente llevará
los apellidos del progenitor que lo inscribe". Y: "Si se desconoce la identidad o domicilio de ambos
progenitores, el niño, niña o adolescente se inscribirá por orden judicial o administrativa, con dos
nombres y dos apellidos de uso común en el país." -/
def apellidosDeInscripcion (padreConocido madreConocida : Bool) : Apellidos :=
  match padreConocido, madreConocida with
  | true, true => .paternoYMaterno
  | false, false => .deUsoComunPorOrden
  | _, _ => .losDeQuienInscribe

/-- La regla trata igual al padre y a la madre. -/
theorem apellidos_sin_preferencia (p m : Bool) :
    apellidosDeInscripcion p m = apellidosDeInscripcion m p := by
  cases p <;> cases m <;> rfl

/-- Solo si faltan los dos progenitores hace falta una orden. -/
theorem orden_solo_sin_progenitores (p m : Bool) :
    apellidosDeInscripcion p m = .deUsoComunPorOrden ↔ p = false ∧ m = false := by
  cases p <;> cases m <;> decide

end LeyesEcuador.Ninez
