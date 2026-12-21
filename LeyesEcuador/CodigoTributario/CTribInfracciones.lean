import LeyesEcuador.CodigoTributario.PlazosTributarios

/-!
# Pago indebido e infracciones (Código Tributario, Arts. 306, 307, 311, 321 y los innumerados 2, 5 y 7 tras el 329)

Autor: Daniel Sánchez

Por qué vía se reclama un pago indebido según el momento en que se pagó (Arts.
306 y 307); cuándo una norma punitiva posterior se aplica hacia atrás (Art.
311); quién más responde por la sanción pecuniaria (Art. 321); y las reglas de
la suspensión de actividades, de la rehabilitación de inscripciones y patentes
después de un año (I-420) y de la destitución (innumerados tras el Art. 329).

Los Arts. 306 y 307 remiten a los Arts. 229 y 221, ya derogados; la vía
judicial es hoy la del COGEP.
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Arts. 306 y 307: vía para el pago indebido -/

/-- Momento en que se hizo el pago. -/
inductive MomentoDelPago where
  /-- Conforme a un acto del que no se presentó reclamo. -/
  | sinReclamoPrevio
  /-- De una obligación inexistente, por cuenta propia o ajena. -/
  | obligacionInexistente
  /-- Después de la resolución administrativa del reclamo. -/
  | trasResolucionDelReclamo
  /-- Después de presentada la demanda de impugnación. -/
  | trasLaDemanda
  deriving Repr, DecidableEq

/-- Vía para recuperar lo pagado. -/
inductive ViaDelPagoIndebido where
  | reclamoAdministrativo
  | accionDirecta
  | enElMismoJuicio
  deriving Repr, DecidableEq

/-- Art. 306, numeral 1: "Cuando se ha realizado el pago conforme a un erróneo
acto de determinación o de acuerdo a una acta de fiscalización u otro acto, del
que no se hubiere presentado reclamo alguno".

Art. 306, numeral 2: "Cuando se ha pagado una obligación tributaria inexistente,
en todo o en parte, por cuenta propia o ajena."

Art. 307: "cuando el pago se lo ha verificado después de dictada la resolución
administrativa en el reclamo que se hubiere presentado".

Art. 307: "Si el interesado pagó la obligación tributaria después de presentada
su demanda de impugnación, se estará a lo dispuesto en el inciso final del
artículo 221." Ese artículo está derogado; el modelo deja el pago dentro del
juicio ya iniciado. -/
def viaDelPagoIndebido : MomentoDelPago → ViaDelPagoIndebido
  | .sinReclamoPrevio | .obligacionInexistente => .reclamoAdministrativo
  | .trasResolucionDelReclamo => .accionDirecta
  | .trasLaDemanda => .enElMismoJuicio

example : viaDelPagoIndebido .trasResolucionDelReclamo = .accionDirecta := by decide

/-! ## Art. 311: retroactividad favorable -/

/-- Cómo trata una ley a una conducta. -/
structure TratoPunitivo where
  /-- Sanción en centavos; `none` si la conducta no es infracción. -/
  sancion : Option Nat
  /-- Años de prescripción. -/
  aniosDePrescripcion : Nat
  deriving Repr, DecidableEq

/-- Art. 311: "Las normas tributarias punitivas, sólo regirán para el futuro. Sin
embargo, tendrán efecto retroactivo las que supriman infracciones o establezcan
sanciones más benignas o términos de prescripción más breves".

Trato aplicable a una infracción cometida bajo la ley `anterior`, si después
rige `posterior` y la condena no está cumplida del todo. -/
def tratoAplicable (anterior posterior : TratoPunitivo) : TratoPunitivo :=
  { sancion :=
      match anterior.sancion, posterior.sancion with
      | some a, some p => some (min a p)
      | _, _ => none
    aniosDePrescripcion := min anterior.aniosDePrescripcion posterior.aniosDePrescripcion }

/-- Una ley que suprime la infracción se aplica hacia atrás. -/
theorem supresion_retroactiva (a : TratoPunitivo) (n : Nat) :
    (tratoAplicable a ⟨none, n⟩).sancion = none := by
  cases a with | mk s _ => cases s <;> rfl

/-- Una ley que crea la infracción no alcanza a lo ya hecho. -/
theorem infraccion_nueva_no_retroactiva (p : TratoPunitivo) (n : Nat) :
    (tratoAplicable ⟨none, n⟩ p).sancion = none := rfl

/-- La sanción más grave no se aplica hacia atrás; la más leve, sí. -/
example : tratoAplicable ⟨some 10000, 3⟩ ⟨some 50000, 5⟩ = ⟨some 10000, 3⟩ ∧
    tratoAplicable ⟨some 50000, 5⟩ ⟨some 10000, 3⟩ = ⟨some 10000, 3⟩ := by decide

/-- Art. 311: "se aplicarán aun cuando hubiere sentencia condenatoria no
ejecutada ni cumplida en su totalidad". Lo que queda por pagar de una multa si
la sanción posterior es menor. -/
def multaPendiente (pagado : Nat) (t : TratoPunitivo) : Nat := t.sancion.getD 0 - pagado

/-- Con US$ 100 pagados de una multa de US$ 500 que baja a US$ 300, se deben
US$ 200. -/
example : multaPendiente 100 (tratoAplicable ⟨some 500, 3⟩ ⟨some 300, 3⟩) = 200 := by decide

/-! ## Art. 321: quién responde por la sanción pecuniaria -/

/-- Quién cometió la infracción. -/
inductive AutorDeLaInfraccion where
  | representanteOAdministrador
  | dependiente
  | tercero
  deriving Repr, DecidableEq

/-- Art. 321: "responderán solidariamente con sus representantes, directivos,
gerentes, administradores o mandatarios, por las sanciones pecuniarias que
correspondan a infracciones cometidas por éstos, en ejercicio de su cargo o a su
nombre."

Art. 321: "por las sanciones pecuniarias que correspondan a infracciones
tributarias de sus dependientes o empleados, en igual caso." -/
def empresaResponde (autor : AutorDeLaInfraccion) (enEjercicioDelCargo sancionPecuniaria : Bool) :
    Bool :=
  enEjercicioDelCargo && sancionPecuniaria &&
    match autor with
    | .representanteOAdministrador | .dependiente => true
    | .tercero => false

/-- La empresa no responde por sanciones que no son pecuniarias. -/
theorem solo_lo_pecuniario (a : AutorDeLaInfraccion) (c : Bool) :
    empresaResponde a c false = false := by cases c <;> rfl

/-! ## Innumerados tras el Art. 329 -/

/-- Sanción sobre la actividad del infractor. -/
inductive SancionSobreLaActividad where
  | clausura
  | suspensionDeActividades
  deriving Repr, DecidableEq

/-- Innumerado tras el Art. 329 (`innumerado-tras-329-2`): "por la naturaleza de
las actividades económicas de los infractores, no pueda aplicarse la sanción de
clausura, la administración tributaria dispondrá la suspensión de las
actividades económicas del infractor." -/
def sancionSobreLaActividad (admiteClausura : Bool) : SancionSobreLaActividad :=
  if admiteClausura then .clausura else .suspensionDeActividades

example : sancionSobreLaActividad false = .suspensionDeActividades := by decide

/-- Innumerado tras el Art. 329 (`innumerado-tras-329-5`): "podrá rehabilitarlas,
si hubiere transcurrido un año desde la ejecutoria de la resolución
administrativa o sentencia que impuso la pena, siempre que el sancionado dentro
de ese lapso no hubiere sido condenado por nueva infracción tributaria."

`condenas` son las fechas de las condenas posteriores; solo cuentan las que caen
dentro del año (I-420). -/
def puedeRehabilitar (ejecutoria : Fecha) (condenas : List Fecha) (hoy : Fecha) : Bool :=
  let fin := sumarAnios ejecutoria 1
  fin.noDespues hoy && !(condenas.any fun c => ejecutoria.noDespues c && c.noDespues fin)

/-- Ejecutoriada la pena el 10 de marzo de 2026, se rehabilita desde el 10 de
marzo de 2027. -/
example : puedeRehabilitar ⟨2026, 3, 10⟩ [] ⟨2027, 3, 9⟩ = false ∧
    puedeRehabilitar ⟨2026, 3, 10⟩ [] ⟨2027, 3, 10⟩ = true := by decide

/-- Una nueva condena dentro del año lo impide. -/
example : puedeRehabilitar ⟨2026, 3, 10⟩ [⟨2026, 9, 1⟩] ⟨2027, 6, 1⟩ = false := by decide

/-- Innumerado tras el Art. 329 (`innumerado-tras-329-7`): "se impondrá al
funcionario o empleado que fuere responsable como autor, cómplice o encubridor
de un delito, o en el caso de reincidencia en las contravenciones." -/
def procedeDestitucion (responsableDeDelito : Bool) (contravenciones : Nat) : Bool :=
  responsableDeDelito || decide (2 ≤ contravenciones)

example : procedeDestitucion false 1 = false := by decide

example : procedeDestitucion false 2 = true := by decide

end LeyesEcuador.CodigoTributario
