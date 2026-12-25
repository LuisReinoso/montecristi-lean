import LeyesEcuador.Basico

/-!
# Especies de compañías, socios y capital (Ley de Compañías, Arts. 1, 2, 36, 43, 59, 92, 95, 102, 143, 147, 171, 175 y 301)

Autor: Daniel Sánchez

Cuántos socios o accionistas admite cada especie de compañía y qué parte del
capital suscrito hay que pagar al constituirla. También las cotas de las
acciones preferidas, el aumento de capital en la anónima, el aporte de los
comanditados en la comandita por acciones y el valor nominal de las acciones
de la sociedad por acciones simplificada (SAS).

El dinero va en centavos y las fracciones se comparan sin redondeo
(`suscrito * num ≤ pagado * den`). El capital mínimo de la limitada y de la
anónima lo fija el Superintendente (Art. 102): el modelo lo recibe como dato.
-/

namespace LeyesEcuador.LeyCompanias

/-! ## Arts. 1 y 2: especies de compañías -/

/-- Art. 2: "hay seis especies de sociedades mercantiles, a saber: La compañía
en nombre colectivo; La compañía en comandita simple y dividida por acciones;
La compañía de responsabilidad limitada; La compañía anónima; La compañía de
economía mixta; y, La sociedad por acciones simplificada." La comandita simple
y la comandita por acciones son una sola especie en el Art. 2, pero tienen
reglas propias (Arts. 59 a 77 y 301 a 307); aquí van por separado. -/
inductive Especie where
  | nombreColectivo
  | comanditaSimple
  | comanditaPorAcciones
  | responsabilidadLimitada
  | anonima
  | economiaMixta
  | accionesSimplificada
  deriving Repr, DecidableEq

/-- La especie del Art. 2 a la que pertenece cada forma: las dos comanditas
cuentan como una. -/
def especieDelArt2 : Especie → Nat
  | .nombreColectivo => 1
  | .comanditaSimple => 2
  | .comanditaPorAcciones => 2
  | .responsabilidadLimitada => 3
  | .anonima => 4
  | .economiaMixta => 5
  | .accionesSimplificada => 6

def todasLasEspecies : List Especie :=
  [.nombreColectivo, .comanditaSimple, .comanditaPorAcciones, .responsabilidadLimitada,
    .anonima, .economiaMixta, .accionesSimplificada]

/-- Art. 2: "Estas seis especies de sociedades mercantiles constituyen personas
jurídicas." Las siete formas del modelo caen en seis especies. -/
theorem seis_especies :
    (todasLasEspecies.map especieDelArt2).eraseDups.length = 6 := by decide

/-! ## Número mínimo y máximo de socios -/

/-- Mínimo de socios o accionistas para constituir cada especie.

* Art. 1: las compañías se constituyen "por contrato, entre dos o más
  personas naturales o jurídicas" o "por acto unilateral, por una sola persona
  natural o jurídica".
* Art. 36: "La compañía en nombre colectivo se constituye por una persona
  natural o entre dos o más personas naturales que hacen el comercio bajo una
  razón social."
* Art. 92: "La compañía de responsabilidad limitada se puede constituir
  mediante contrato o acto unilateral."
* Art. 143: "La compañía anónima se podrá constituir a través de contrato o
  mediante acto unilateral."
* La SAS también admite un solo accionista (ver abajo).
* Art. 59: la comandita simple "se contrae entre uno o varios socios solidaria
  e ilimitadamente responsables y otro u otros, simples suministradores de
  fondos": hacen falta al menos dos (I-1201). La comandita por acciones tiene
  también las dos clases de socios (Art. 301; I-1201).
* La economía mixta reúne capital público y privado (Art. 308): al menos dos
  (I-1202). -/
def minimoDeSocios : Especie → Nat
  | .comanditaSimple => 2
  | .comanditaPorAcciones => 2
  | .economiaMixta => 2
  | _ => 1

/- `innumerado-tras-317-5`: "La sociedad por acciones simplificada se creará
mediante contrato o acto unilateral que conste en documento privado". -/

/-- Art. 95: "La compañía de responsabilidad limitada no podrá funcionar como
tal si sus socios exceden del número de quince; si excediere de este máximo,
deberá transformarse en otra clase de compañía o disolverse." Las demás
especies no tienen máximo en la ley. -/
def maximoDeSocios : Especie → Option Nat
  | .responsabilidadLimitada => some 15
  | _ => none

/-- Si un número de socios es admisible para la especie. -/
def sociosAdmisibles (e : Especie) (socios : Nat) : Bool :=
  decide (minimoDeSocios e ≤ socios) &&
    match maximoDeSocios e with
    | some m => decide (socios ≤ m)
    | none => true

/-- Una sola persona puede constituir una limitada, una anónima o una SAS. -/
example : sociosAdmisibles .responsabilidadLimitada 1 = true := by decide
example : sociosAdmisibles .anonima 1 = true := by decide
example : sociosAdmisibles .accionesSimplificada 1 = true := by decide

/-- Con dieciséis socios la limitada ya no puede funcionar como tal. -/
example : sociosAdmisibles .responsabilidadLimitada 15 = true := by decide
example : sociosAdmisibles .responsabilidadLimitada 16 = false := by decide

/-- La comandita simple no admite un solo socio (I-1201). -/
example : sociosAdmisibles .comanditaSimple 1 = false := by decide

/-- Ninguna especie admite una compañía sin socios. -/
theorem sin_socios_no_hay_compania (e : Especie) : sociosAdmisibles e 0 = false := by
  cases e <;> decide

/-- La limitada es la única especie con un tope de socios. -/
theorem solo_la_limitada_tiene_tope (e : Especie) (h : e ≠ .responsabilidadLimitada) :
    maximoDeSocios e = none := by
  cases e <;> simp_all [maximoDeSocios]

/-- Fuera de la limitada, sumar socios nunca vuelve inadmisible a una compañía. -/
theorem mas_socios_sigue_admisible (e : Especie) (h : e ≠ .responsabilidadLimitada)
    {a b : Nat} (hab : a ≤ b) (ha : sociosAdmisibles e a = true) :
    sociosAdmisibles e b = true := by
  have hm := solo_la_limitada_tiene_tope e h
  simp only [sociosAdmisibles, hm, Bool.and_true, decide_eq_true_eq] at *
  omega

/-! ## Capital pagado al constituir -/

/-- Fracción mínima del capital suscrito que debe estar pagada al constituir la
compañía, como `(num, den)`.

* Art. 43: "Para la constitución de la compañía será necesario el pago de no
  menos del cincuenta por ciento del capital suscrito."
* Art. 102: "Al constituirse la compañía, el capital estará íntegramente
  suscrito, y pagado por lo menos en el cincuenta por ciento de cada
  participación."
* Art. 147: "Ninguna compañía anónima podrá constituirse sin que se halle
  suscrito totalmente su capital, el cual deberá ser pagado en una cuarta
  parte, por lo menos, una vez inscrita la compañía en el Registro Mercantil."
* La comandita por acciones y la economía mixta siguen a la anónima en lo no
  previsto (Arts. 307 y 311; I-1203).
* La SAS no tiene mínimo al constituir (ver abajo; I-1204).
* La comandita simple se constituye "en la misma forma y con las mismas
  solemnidades" que la colectiva (Art. 61); el modelo no le aplica el
  cincuenta por ciento del Art. 43, que está en la sección del capital
  (I-1203). -/
def pagoMinimoAlConstituir : Especie → Option (Nat × Nat)
  | .nombreColectivo => some (1, 2)
  | .responsabilidadLimitada => some (1, 2)
  | .anonima => some (1, 4)
  | .comanditaPorAcciones => some (1, 4)
  | .economiaMixta => some (1, 4)
  | .accionesSimplificada => some (0, 1)
  | .comanditaSimple => none

/- `innumerado-tras-317-13`: en la SAS "La suscripción y el pago del capital en
numerario podrán hacerse en condiciones, proporciones y plazos distintos a los
requeridos para las sociedades anónimas". -/

/-- Si lo pagado cubre el mínimo de la especie. En la limitada el Art. 102 pide
el cincuenta por ciento "de cada participación": se comprueba participación
por participación con `participacionesPagadas`. -/
def pagoAlConstituirSuficiente (e : Especie) (suscrito pagado : Nat) : Bool :=
  decide (pagado ≤ suscrito) &&
    match pagoMinimoAlConstituir e with
    | some (n, d) => decide (suscrito * n ≤ pagado * d)
    | none => true

/-- Art. 102: cada participación, como `(suscrito, pagado)`, pagada al menos
en la mitad. -/
def participacionesPagadas (participaciones : List (Nat × Nat)) : Bool :=
  participaciones.all fun (s, p) => decide (p ≤ s) && decide (s ≤ p * 2)

/-- Una anónima de US$ 800 se constituye con US$ 200 pagados; una limitada de
US$ 400 necesita US$ 200. -/
example : pagoAlConstituirSuficiente .anonima (usd 800) (usd 200) = true := by decide
example : pagoAlConstituirSuficiente .anonima (usd 800) (usd 199) = false := by decide
example : pagoAlConstituirSuficiente .responsabilidadLimitada (usd 400) (usd 200) = true := by
  decide
example : pagoAlConstituirSuficiente .responsabilidadLimitada (usd 400) (usd 199) = false := by
  decide

/-- Pagar la mitad del total no basta si una participación queda por debajo de
la mitad. -/
example : participacionesPagadas [(usd 100, usd 100), (usd 100, usd 0)] = false := by decide
example : participacionesPagadas [(usd 100, usd 50), (usd 100, usd 50)] = true := by decide

/-- Lo que basta para una limitada o una colectiva basta para una anónima. -/
theorem limitada_basta_para_anonima (s p : Nat)
    (h : pagoAlConstituirSuficiente .responsabilidadLimitada s p = true) :
    pagoAlConstituirSuficiente .anonima s p = true := by
  simp only [pagoAlConstituirSuficiente, pagoMinimoAlConstituir, Bool.and_eq_true,
    decide_eq_true_eq] at *
  exact ⟨h.1, by omega⟩

/-- Capital pagado por completo es siempre suficiente. -/
theorem pago_total_basta (e : Especie) (s : Nat) :
    pagoAlConstituirSuficiente e s s = true := by
  cases e <;> simp only [pagoAlConstituirSuficiente, pagoMinimoAlConstituir, Bool.and_eq_true,
    decide_eq_true_eq, Bool.and_true] <;> (repeat' constructor) <;> omega

/-- Art. 102: "El saldo del capital deberá integrarse en un plazo no mayor de
doce meses, a contarse desde la fecha de constitución de la compañía." Meses
desde la constitución (I-1205). El mes empezado cuenta como mes entero (I-1227). -/
def saldoDeLimitadaATiempo (mesesDesdeLaConstitucion : Nat) : Bool :=
  decide (mesesDesdeLaConstitucion ≤ 12)

/-- `innumerado-tras-317-13`: "No obstante, en ningún caso el plazo para el
pago de las acciones excederá de 24 meses." El mes empezado cuenta como mes
entero (I-1227). -/
def pagoDeSASATiempo (mesesDesdeLaSuscripcion : Nat) : Bool :=
  decide (mesesDesdeLaSuscripcion ≤ 24)

/-- La SAS tiene el doble de plazo que la limitada. -/
theorem plazo_sas_doble (m : Nat) (h : saldoDeLimitadaATiempo m = true) :
    pagoDeSASATiempo (2 * m) = true := by
  simp only [saldoDeLimitadaATiempo, pagoDeSASATiempo, decide_eq_true_eq] at *
  omega

/-! ## Acciones preferidas y aumento de capital (Arts. 171 y 175) -/

/-- Art. 171: "El monto de las acciones preferidas no podrá exceder del
cincuenta por ciento del capital suscrito de la compañía." -/
def preferidasDentroDelTope (preferidas suscrito : Nat) : Bool :=
  decide (preferidas * 2 ≤ suscrito)

example : preferidasDentroDelTope (usd 500) (usd 1000) = true := by decide
example : preferidasDentroDelTope (usd 501) (usd 1000) = false := by decide

/-- Si las preferidas caben, las ordinarias son al menos tanto como ellas. -/
theorem ordinarias_al_menos_preferidas {pref s : Nat}
    (h : preferidasDentroDelTope pref s = true) : pref ≤ s - pref := by
  simp only [preferidasDentroDelTope, decide_eq_true_eq] at h
  omega

/-- Art. 175: "Siempre que se haya pagado el cincuenta por ciento, por lo menos,
del capital inicial o del aumento anterior, la compañía podrá acordar un
aumento del capital social." Se compara lo pagado con lo suscrito del capital
inicial o del aumento anterior. -/
def puedeAcordarAumento (suscritoAnterior pagadoAnterior : Nat) : Bool :=
  decide (suscritoAnterior ≤ pagadoAnterior * 2)

example : puedeAcordarAumento (usd 800) (usd 400) = true := by decide
example : puedeAcordarAumento (usd 800) (usd 399) = false := by decide

/-- Art. 175: "Los accionistas que estuvieren en mora del pago de la suscripción
anterior no podrán ejercer el derecho preferente previsto en el Art. 181,
mientras no hayan pagado lo que estuvieren adeudando por tal concepto." -/
def puedeEjercerPreferencia (adeudadoDeLaSuscripcionAnterior : Nat) : Bool :=
  adeudadoDeLaSuscripcionAnterior == 0

/-- Una anónima recién constituida con el mínimo del Art. 147 (una cuarta parte)
todavía no puede aumentar su capital. -/
example : puedeAcordarAumento (usd 800) (usd 200) = false := by decide

/-! ## Comandita por acciones (Art. 301) -/

/-- Art. 301: "La décima parte del capital social, por lo menos, debe ser
aportada por los socios solidariamente responsables (comanditados)". Y
"solamente las personas naturales podrán ser socios comanditados". -/
def comanditaPorAccionesValida (aporteDeComanditados capital : Nat)
    (comanditadosSonPersonasNaturales : Bool) : Bool :=
  decide (capital ≤ aporteDeComanditados * 10) && comanditadosSonPersonasNaturales

example : comanditaPorAccionesValida (usd 100) (usd 1000) true = true := by decide
example : comanditaPorAccionesValida (usd 99) (usd 1000) true = false := by decide
example : comanditaPorAccionesValida (usd 500) (usd 1000) false = false := by decide

/-! ## Sociedad por acciones simplificada (`innumerado-tras-317-15`) -/

/-- `innumerado-tras-317-15`: "Las acciones de una sociedad por acciones
simplificada tendrán el valor nominal de un dólar o múltiplos de un dólar de
los Estados Unidos de América." -/
def valorNominalSASValido (valorNominal : Nat) : Bool :=
  decide (0 < valorNominal) && valorNominal % 100 == 0

/-- `innumerado-tras-317-15`: "La sociedad por acciones simplificada no tendrá
un requerimiento de capital mínimo." Cualquier capital, incluso de un dólar,
cumple. -/
def capitalMinimoSAS : Nat := 0

example : valorNominalSASValido (usd 1) = true := by decide
example : valorNominalSASValido (usd 5) = true := by decide
example : valorNominalSASValido 150 = false := by decide

/-- Toda acción de la SAS vale al menos un dólar. -/
theorem nominal_sas_al_menos_un_dolar {v : Nat} (h : valorNominalSASValido v = true) :
    usd 1 ≤ v := by
  simp only [valorNominalSASValido, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  show 1 * 100 ≤ v
  omega

end LeyesEcuador.LeyCompanias
