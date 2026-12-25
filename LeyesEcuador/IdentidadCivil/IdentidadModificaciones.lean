import LeyesEcuador.IdentidadCivil.IdentidadNacimiento

/-!
# Rectificación y nulidad de las inscripciones (LOGIDC, Arts. 17, 76, 77, 80, 82, 83 y 84)

Autor: Daniel Sánchez

Qué se corrige en el Registro Civil y qué necesita un juez, y cuál de dos inscripciones vale
cuando se repiten.

El Art. 17 da la prevalencia al último registro, pero el Art. 83 anula las inscripciones
posteriores del mismo hecho: en un duplicado vale la primera. Lean prueba las dos cosas sobre
una lista de inscripciones.

La sentencia 806-24-JP/26 aclaró que el Art. 80 no impide rectificar una inscripción para que
conste la filiación por voluntad procreacional; se aplica a ese caso y a los análogos.
-/

namespace LeyesEcuador.IdentidadCivil

/-! ## Arts. 76 y 80: rectificación -/

/-- Lo que se quiere rectificar. -/
structure Rectificacion where
  /-- Error que se ve con la simple lectura del registro. -/
  errorManifiesto : Bool := false
  datoInexacto : Bool := false
  pruebaRegistral : Bool := false
  /-- Cambio esencial en el sexo o en la filiación. -/
  cambioEsencial : Bool := false
  deriving Repr, DecidableEq

/-- Art. 80: cabe el acto administrativo "En caso de error manifiesto que se desprenda de la simple lectura
del registro o inscripción del hecho o acto civil o se refieran a datos inexactos", y "se aportará
debidamente la prueba registral que sustente la inexactitud del dato y la procedencia de la
rectificación." -/
def cabeCorreccionAdministrativa (r : Rectificacion) : Bool :=
  (r.errorManifiesto || r.datoInexacto) && r.pruebaRegistral && !r.cambioEsencial

/-- Art. 76: la rectificación es judicial "cuando no exista la prueba necesaria para resolver en la vía
administrativa o cuando se refiera a cambios esenciales en el sexo y filiación de las personas."
Cambiar la mención de sexo o género en la cédula es otra cosa: el Art. 94 solo pide una
declaración (I-3225). -/
def exigeJuez (r : Rectificacion) : Bool := !r.pruebaRegistral || r.cambioEsencial

/-- Si hay un error que corregir, siempre hay una vía y solo una. -/
theorem una_sola_via (r : Rectificacion) (h : (r.errorManifiesto || r.datoInexacto) = true) :
    exigeJuez r = !cabeCorreccionAdministrativa r := by
  simp [exigeJuez, cabeCorreccionAdministrativa, h, Bool.not_and]

/-- Ni la prueba más completa lleva al Registro Civil un cambio esencial de filiación. -/
example : exigeJuez { errorManifiesto := true, pruebaRegistral := true, cambioEsencial := true } = true ∧
    cabeCorreccionAdministrativa { datoInexacto := true, pruebaRegistral := true } = true := by
  decide

/-! ## Arts. 77 y 84: omisiones -/

/-- Qué le falta a un acta. -/
structure Omisiones where
  datosEsenciales : Nat := 0
  firmaDeLaAutoridad : Bool := false
  deriving Repr, DecidableEq

/-- Art. 84: es nula "la omisión de uno o más de los datos esenciales constantes en el acta de una
inscripción, a excepción de la falta de firma de la autoridad competente, que podrá
convalidarse." -/
def nulaPorOmision (o : Omisiones) : Bool := decide (1 ≤ o.datosEsenciales)

/-- Art. 77: si falta la firma de la autoridad, "de oficio se ordenará que suscriba el servidor público que
está a cargo de las inscripciones." -/
def seConvalida (o : Omisiones) : Bool := o.firmaDeLaAutoridad && !nulaPorOmision o

/-- La falta de firma sola nunca anula; con otro dato esencial omitido, firmar después no salva el
acta. -/
theorem firma_sola_no_anula :
    nulaPorOmision { firmaDeLaAutoridad := true } = false ∧
      seConvalida { firmaDeLaAutoridad := true } = true ∧
      (∀ n f, 1 ≤ n → seConvalida ⟨n, f⟩ = false) := by
  refine ⟨by decide, by decide, fun n f h => ?_⟩
  simp [seConvalida, nulaPorOmision, h]

/-- Art. 77: la omisión de la firma "será considerada como falta grave". No firmar no perjudica a la persona
inscrita, sino al funcionario. -/
def faltaGraveDelFuncionario (o : Omisiones) : Bool := o.firmaDeLaAutoridad

/-! ## Arts. 17, 82 y 83: cuál inscripción vale -/

/-- Una inscripción, con su fecha en días desde un mismo origen. -/
structure Inscripcion where
  dia : Nat
  /-- Identifica el hecho o acto inscrito. -/
  hecho : Nat
  deriving Repr, DecidableEq

/-- Art. 83: en la "doble o múltiple inscripción de un mismo acto o hecho del estado civil de las personas",
aunque los datos sean distintos, "las inscripciones posteriores serán nulas y así se lo declarará". -/
def anuladaPorRepetida (otras : List Inscripcion) (i : Inscripcion) : Bool :=
  otras.any (fun j => j.hecho == i.hecho && decide (j.dia < i.dia))

/-- Lo que consta en una inscripción repetida que se anula. -/
inductive ContenidoDeLaRepetida where
  | datosPersonales
  | filiacion
  /-- Afectación, reconocimiento o registro modificatorio anotado en ella. -/
  | anotacionPosterior
  deriving Repr, DecidableEq

/-- Art. 83: de la nulidad "se exceptúa lo referente a la filiación paterna o materna", y las afectaciones,
reconocimientos o registros modificatorios "se trasladarán al Registro Personal Único que queda
válido." La excepción se lee como que la inscripción se anula y su filiación no se pierde
(I-3227). -/
def sobreviveALaNulidad : ContenidoDeLaRepetida → Bool
  | .datosPersonales => false
  | .filiacion | .anotacionPosterior => true

/-- Art. 17: "El último registro de los hechos y actos relativos al estado civil de las personas, su
identidad e identificación prevalece sobre los anteriores". Rige entre hechos distintos: un matrimonio
posterior prevalece sobre la soltería. -/
def prevaleceSobre (i j : Inscripcion) : Bool := i.hecho != j.hecho && decide (j.dia < i.dia)

/-- Para un mismo hecho se invierte: la más antigua no se anula y toda otra de fecha posterior sí. -/
theorem del_mismo_hecho_vale_la_primera (l : List Inscripcion) (p i : Inscripcion) (hp : p ∈ l)
    (hh : p.hecho = i.hecho) (hd : p.dia < i.dia) :
    anuladaPorRepetida l i = true ∧ prevaleceSobre i p = false := by
  constructor
  · simp only [anuladaPorRepetida, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨p, hp, hh, hd⟩
  · simp [prevaleceSobre, hh]

/-- La primera inscripción de un hecho no se anula por repetida. -/
theorem la_primera_no_se_anula (l : List Inscripcion) (p : Inscripcion)
    (h : ∀ j ∈ l, j.hecho = p.hecho → p.dia ≤ j.dia) : anuladaPorRepetida l p = false := by
  simp only [anuladaPorRepetida, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    not_and]
  intro j hj hh
  have := h j hj hh
  omega

/-- Por qué se pide la nulidad. -/
inductive CausaDeNulidadRegistral where
  /-- Art. 82: la inscripción contraviene la ley. -/
  | contraLaLey
  /-- Art. 83: inscripción repetida. -/
  | repetida (difiereLaFiliacion esLaMismaPersona : Bool)
  /-- Art. 84: falta un dato esencial. -/
  | omisionDeDatoEsencial
  deriving Repr, DecidableEq

/-- Art. 82: la nulidad por contravenir la ley es un "trámite se ventilará en sede judicial."

Art. 83: la de las repetidas es administrativa, pero "En los casos en que difiera la filiación, si no se
refiere a la misma persona, el trámite se impulsará en sede judicial."

Art. 84: la omisión de datos "Es causa de nulidad administrativa". -/
def viaDeNulidad : CausaDeNulidadRegistral → Via
  | .contraLaLey => .judicial
  | .repetida difiere misma => if difiere && !misma then .judicial else .administrativa
  | .omisionDeDatoEsencial => .administrativa

/-- Entre las repetidas, solo una combinación llega al juez. -/
theorem repetida_judicial_iff (d m : Bool) :
    viaDeNulidad (.repetida d m) = .judicial ↔ d = true ∧ m = false := by
  cases d <;> cases m <;> decide

end LeyesEcuador.IdentidadCivil
