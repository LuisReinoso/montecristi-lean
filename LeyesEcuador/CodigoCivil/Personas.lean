import LeyesEcuador.CodigoCivil.Plazos
import LeyesEcuador.CodigoTrabajo.Capacidad
import LeyesEcuador.Constitucion.DerechosPoliticos

/-!
# Edades, capacidad, concepción y muerte presunta (Código Civil, Arts. 21, 62, 67, 68, 69, 1462 y 1463)

Autor: Daniel Sánchez

> Llámese infante, niña o niño hasta los siete años; impúber, a la niña o
> niño hasta los doce años; adolescente, el que ha dejado de ser impúber hasta
> los dieciocho años; mayor de edad, o simplemente mayor, el que ha cumplido
> dieciocho años; y menor de edad, o simplemente menor, el que no ha llegado
> a cumplirlos.

La edad son los años cumplidos. "Hasta los siete años" se lee como antes de
cumplirlos, así que todo infante es también impúber (I-1501). El Art. 21 se
reformó en 2024 y cambió "menor adulto" por "adolescente"; el Art. 1463 sigue
diciendo "menores adultos", que el modelo lee como adolescentes (I-1502).

Lean prueba que la mayoría de edad del Art. 21 es la que usan el Art. 35 del
Código del Trabajo (capacidad civil para contratar) y el Art. 62 de la
Constitución (voto obligatorio).

Los plazos de la muerte presunta se cuentan en meses completos (I-1505). El
Art. 65 (muerte en un mismo acontecimiento) y los Arts. 70 a 80 (efectos de la
posesión de los bienes) no tienen una cifra que calcular.
-/

namespace LeyesEcuador.CodigoCivil

open Constitucion CodigoTrabajo

/-! ## Art. 21: edades -/

/-- Art. 21: "Llámese infante, niña o niño hasta los siete años". -/
def esInfante (edad : Nat) : Bool := decide (edad < 7)

/-- Art. 21: "impúber, a la niña o niño hasta los doce años" (I-1501). -/
def esImpuber (edad : Nat) : Bool := decide (edad < 12)

/-- Art. 21: "adolescente, el que ha dejado de ser impúber hasta los dieciocho
años". -/
def esAdolescente (edad : Nat) : Bool := !esImpuber edad && decide (edad < 18)

/-- Art. 21: "mayor de edad, o simplemente mayor, el que ha cumplido dieciocho
años". -/
def esMayorDeEdad (edad : Nat) : Bool := decide (18 ≤ edad)

/-- Art. 21: "y menor de edad, o simplemente menor, el que no ha llegado a
cumplirlos." -/
def esMenorDeEdad (edad : Nat) : Bool := !esMayorDeEdad edad

/-- Todo infante es impúber. -/
theorem infante_es_impuber {e : Nat} (h : esInfante e = true) : esImpuber e = true := by
  simp only [esInfante, esImpuber, decide_eq_true_eq] at h ⊢
  omega

/-- Un menor de edad es impúber o adolescente, nunca las dos cosas. -/
theorem menor_iff (e : Nat) : esMenorDeEdad e = (esImpuber e || esAdolescente e) := by
  unfold esMenorDeEdad esMayorDeEdad esAdolescente esImpuber
  by_cases h1 : e < 12 <;> by_cases h2 : e < 18 <;> simp [h1, h2] <;> omega

theorem impuber_no_adolescente (e : Nat) : !(esImpuber e && esAdolescente e) = true := by
  unfold esAdolescente
  cases esImpuber e <;> simp

/-- Se es adolescente de los doce a los diecisiete años cumplidos. -/
theorem adolescente_iff (e : Nat) : esAdolescente e = true ↔ 12 ≤ e ∧ e < 18 := by
  simp only [esAdolescente, esImpuber, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  omega

example : esInfante 6 = true ∧ esInfante 7 = false := by decide
example : esImpuber 11 = true ∧ esAdolescente 12 = true := by decide
example : esAdolescente 17 = true ∧ esMayorDeEdad 18 = true := by decide

/-! ## Arts. 1462 y 1463: capacidad -/

/-- Las tres clases de capacidad del Art. 1463. -/
inductive Capacidad where
  | absolutamenteIncapaz
  | relativamenteIncapaz
  | capaz
  deriving Repr, DecidableEq

/-- Art. 1463: "los impúberes y la persona sorda que no pueda darse a entender
de manera verbal, por escrito o por lengua de señas" son absolutamente
incapaces. "Son también incapaces los menores adultos, los que se hallan en
interdicción de administrar sus bienes, y las personas jurídicas." Art. 1462:
"Toda persona es legalmente capaz, excepto las que la ley declara incapaces."
Las causas que no son la edad (trastorno mental, sordera, interdicción) llegan
como dato. Los menores adultos son los adolescentes (I-1502). -/
def capacidad (edad : Nat) (incapacidadAbsolutaPorOtraCausa interdiccion : Bool) :
    Capacidad :=
  if esImpuber edad || incapacidadAbsolutaPorOtraCausa then .absolutamenteIncapaz
  else if esAdolescente edad || interdiccion then .relativamenteIncapaz
  else .capaz

/-- Por la sola edad, es capaz quien es mayor de edad. -/
theorem capaz_por_edad_iff (e : Nat) :
    capacidad e false false = .capaz ↔ esMayorDeEdad e = true := by
  simp only [capacidad, esImpuber, esAdolescente, esMayorDeEdad, Bool.or_false]
  by_cases h1 : e < 12 <;> by_cases h2 : e < 18 <;> simp [h1, h2] <;> omega

/-- Art. 1463: "Pero la incapacidad de estas clases de personas no es
absoluta". Un adolescente sin otra causa es relativamente incapaz. -/
theorem adolescente_relativamente_incapaz {e : Nat} (h : esAdolescente e = true) :
    capacidad e false false = .relativamenteIncapaz := by
  rw [adolescente_iff] at h
  have : ¬ e < 12 := by omega
  simp [capacidad, esImpuber, esAdolescente, this, h.2]

/-- La interdicción no vuelve absolutamente incapaz a un adulto. -/
example : capacidad 40 false true = .relativamenteIncapaz := by decide
example : capacidad 11 false false = .absolutamenteIncapaz := by decide
example : capacidad 16 false false = .relativamenteIncapaz := by decide

/-- Código del Trabajo, Art. 35: con la capacidad civil del Código Civil, puede
contratar quien tiene quince años o más. Desde los quince años el adolescente
contrata sin autorización; desde los dieciocho tiene además capacidad civil. -/
theorem habil_para_contratar_iff (e : Nat) :
    habilParaContratar e (decide (capacidad e false false = .capaz)) = true ↔ 15 ≤ e := by
  have h := capaz_por_edad_iff e
  by_cases hc : capacidad e false false = .capaz
  · simp only [hc, true_iff, esMayorDeEdad, decide_eq_true_eq] at h
    simp only [hc, decide_true]
    constructor
    · intro _
      omega
    · intro _
      simp [habilParaContratar]
  · have : ¬ 18 ≤ e := fun h' => hc (h.mpr (by simp [esMayorDeEdad, h']))
    simp only [hc, decide_false, habilParaContratar, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- Constitución, Art. 62: quien vota obligatoriamente es mayor de edad según
el Art. 21. -/
theorem voto_obligatorio_es_mayor (el : Elector) (h : voto el = .obligatorio) :
    esMayorDeEdad el.edad = true := by
  have := voto_obligatorio_edad el h
  simp [esMayorDeEdad, this.1]

/-- Constitución, Art. 62: un adolescente de dieciséis o diecisiete años con
derechos políticos vota de forma facultativa. -/
theorem adolescente_vota_facultativamente (el : Elector) (hg : el.enGoceDerechosPoliticos = true)
    (h16 : 16 ≤ el.edad) (h : esAdolescente el.edad = true) : voto el = .facultativo := by
  rw [adolescente_iff] at h
  have : ¬ el.edad < 16 := by omega
  simp [voto, hg, this, h.2]

/-! ## Art. 62: época de la concepción -/

/-- Art. 62: "Se presume de derecho que la concepción ha precedido al
nacimiento no menos de ciento ochenta días cabales, y no más de trescientos,
contados hacia atrás, desde la media noche en que principie el día del
nacimiento." Los días se numeran como en `Fecha.ordinal`. Los 180 días cabales
terminan al empezar el día del nacimiento, así que el último día posible es el 181
anterior. -/
def concepcionPosible (diaDeNacimiento diaDeConcepcion : Nat) : Bool :=
  decide (diaDeConcepcion + 180 < diaDeNacimiento) &&
    decide (diaDeNacimiento ≤ diaDeConcepcion + 300)

set_option maxRecDepth 4000 in
/-- La época de la concepción abarca 120 días. -/
theorem epoca_de_concepcion_120_dias :
    ((List.range 301).filter (concepcionPosible 300)).length = 120 := by decide

/-- Nacido el 1 de enero de 2026, pudo ser concebido entre el 7 de marzo y el 4
de julio de 2025. -/
example : concepcionPosible (Fecha.ordinal ⟨2026, 1, 1⟩) (Fecha.ordinal ⟨2025, 3, 7⟩) = true ∧
    concepcionPosible (Fecha.ordinal ⟨2026, 1, 1⟩) (Fecha.ordinal ⟨2025, 3, 6⟩) = false ∧
    concepcionPosible (Fecha.ordinal ⟨2026, 1, 1⟩) (Fecha.ordinal ⟨2025, 7, 4⟩) = true ∧
    concepcionPosible (Fecha.ordinal ⟨2026, 1, 1⟩) (Fecha.ordinal ⟨2025, 7, 5⟩) = false := by
  decide

/-! ## Arts. 67, 68 y 69: muerte presunta -/

/-- Art. 67, numeral 1: "desde la fecha de las últimas noticias que se
tuvieron de la existencia del desaparecido, han transcurrido, por lo menos,
dos años". Numeral 3: "con tal que hayan transcurrido tres meses, a lo menos,
desde la última citación". Numeral 6: si hubo un peligro, "han transcurrido
desde entonces seis meses". En ese caso los seis meses reemplazan a los dos
años (I-1506). -/
def puedeDeclararseLaMuerte (mesesDesdeNoticias mesesDesdeCitacion : Nat) (peligro : Bool) :
    Bool :=
  (decide (24 ≤ mesesDesdeNoticias) || (peligro && decide (6 ≤ mesesDesdeNoticias))) &&
    decide (3 ≤ mesesDesdeCitacion)

/-- Qué posesión de los bienes del desaparecido puede concederse. -/
inductive Posesion where
  | ninguna
  | provisional
  | definitiva
  deriving Repr, DecidableEq

/-- Orden de las posesiones: ninguna, provisional, definitiva. -/
def Posesion.rango : Posesion → Nat
  | .ninguna => 0
  | .provisional => 1
  | .definitiva => 2

/-- Art. 67, numeral 5: "transcurridos tres años desde la misma fecha,
concederá la posesión provisional de los bienes del desaparecido". Numeral 6:
"concederá inmediatamente la posesión definitiva de los bienes del
desaparecido". Art. 68: "si, cumplidos los tres años, se probare que han
transcurrido ochenta desde el nacimiento del desaparecido" y "transcurridos que
sean diez años, desde la fecha de las últimas noticias". -/
def posesionDeLosBienes (mesesDesdeNoticias mesesDesdeCitacion aniosDesdeNacimiento : Nat)
    (peligro : Bool) : Posesion :=
  if !puedeDeclararseLaMuerte mesesDesdeNoticias mesesDesdeCitacion peligro then .ninguna
  else if peligro || 120 ≤ mesesDesdeNoticias ||
      (36 ≤ mesesDesdeNoticias && 80 ≤ aniosDesdeNacimiento) then .definitiva
  else if 36 ≤ mesesDesdeNoticias then .provisional
  else .ninguna

/-- Art. 69: "se mirará el desaparecimiento como mera ausencia" mientras no
hay posesión de los bienes. -/
def meraAusencia (m c a : Nat) (peligro : Bool) : Bool :=
  posesionDeLosBienes m c a peligro == .ninguna

/-- Con el paso del tiempo la posesión nunca retrocede. -/
theorem posesion_monotona (c a : Nat) (p : Bool) {m m' : Nat} (h : m ≤ m') :
    (posesionDeLosBienes m c a p).rango ≤ (posesionDeLosBienes m' c a p).rango := by
  unfold posesionDeLosBienes puedeDeclararseLaMuerte
  cases p <;> (repeat' split) <;> simp_all [Posesion.rango] <;> omega

/-- Art. 69: sin peligro, durante los tres años desde las últimas noticias el
desaparecido es un mero ausente. -/
theorem mera_ausencia_tres_anios (c a : Nat) {m : Nat} (h : m < 36) :
    meraAusencia m c a false = true := by
  have h1 : ¬ 36 ≤ m := by omega
  have h2 : ¬ 120 ≤ m := by omega
  simp [meraAusencia, posesionDeLosBienes, h1, h2]

/-- Diez años sin noticias, con la declaración pedida, dan la posesión
definitiva a cualquier edad. -/
theorem diez_anios_definitiva (a : Nat) (p : Bool) {m c : Nat} (hm : 120 ≤ m) (hc : 3 ≤ c) :
    posesionDeLosBienes m c a p = .definitiva := by
  have h24 : 24 ≤ m := by omega
  simp [posesionDeLosBienes, puedeDeclararseLaMuerte, h24, hc, hm]

/-- Art. 67, numeral 5: "El juez fijará como día presuntivo de la muerte, el
último del primer año, contado desde la fecha de las últimas noticias". Se
cuenta con el Art. 33. Numeral 6: si hubo un peligro, "fijará el juez como día
presuntivo de la muerte, el de la acción de guerra, naufragio o peligro". Si ese día
no se conoce, el juez fija el término medio de la época y el modelo lo recibe como
dato. -/
def diaPresuntivoDeLaMuerte (ultimasNoticias : Fecha) (diaDelPeligro : Option Fecha) : Fecha :=
  match diaDelPeligro with
  | some d => d
  | none => finPlazoAnios ultimasNoticias 1

example : diaPresuntivoDeLaMuerte ⟨2020, 3, 10⟩ none = ⟨2021, 3, 10⟩ := by decide
example : diaPresuntivoDeLaMuerte ⟨2020, 3, 10⟩ (some ⟨2020, 3, 10⟩) = ⟨2020, 3, 10⟩ := by decide

/-- Tres años y medio sin noticias, con 60 años de edad: posesión
provisional. Con 82 años: definitiva. -/
example : posesionDeLosBienes 42 6 60 false = .provisional := by decide
example : posesionDeLosBienes 42 6 82 false = .definitiva := by decide

/-- Siete meses después de un naufragio: posesión definitiva. -/
example : posesionDeLosBienes 7 4 30 true = .definitiva := by decide

/-- Sin citación con tres meses de anticipación no hay declaración. -/
example : posesionDeLosBienes 130 2 90 false = .ninguna := by decide

end LeyesEcuador.CodigoCivil
