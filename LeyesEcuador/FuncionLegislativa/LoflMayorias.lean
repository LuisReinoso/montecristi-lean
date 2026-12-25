import LeyesEcuador.Constitucion.Asamblea

/-!
# Quórum y mayorías del Pleno (Ley Orgánica de la Función Legislativa, Arts. 7 y 8)

Autor: Daniel Sánchez

Cuántos votos son una mayoría simple, una absoluta y una calificada, y cuántos
asambleístas hacen falta para que el Pleno sesione.

La Constitución pide a veces la mayoría absoluta de los miembros sin definirla. Esta
ley la define como la mitad más uno y manda subir al entero siguiente cuando la
cuenta no es exacta. La mitad de 151 más uno es 76,5, y la mayoría absoluta sube
a 77 votos (I-2601). `Constitucion.mayoriaDeLaAsamblea` usa la misma cuenta. Los
demás órganos siguen con `Constitucion.mayoriaAbsoluta`, más de la mitad, que con
151 integrantes daría 76.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Art. 8: las tres mayorías -/

/-- La mitad más uno de `n`, subida al entero siguiente si `n` es impar.

Art. 8: "Si en el cálculo del número de votos requerido para cada mayoría, el
resultado no es un número entero, se entenderá que el número requerido es el
número entero inmediato superior." Primero se suma el uno y después se redondea
(I-2601). -/
def mitadMasUno (n : Nat) : Nat := (n + 3) / 2

/-- Para un número par es la mitad y uno más; para uno impar, la mitad exacta más
uno termina en coma cinco y se sube al entero siguiente. -/
theorem mitadMasUno_par (k : Nat) : mitadMasUno (2 * k) = k + 1 := by
  unfold mitadMasUno; omega

theorem mitadMasUno_impar (k : Nat) : mitadMasUno (2 * k + 1) = k + 2 := by
  unfold mitadMasUno; omega

/-- Art. 8, numeral 1: "Se entenderá por mayoría simple, el voto favorable de la
mitad más uno de las y los asambleístas presentes en la sesión del Pleno". -/
def mayoriaSimple (votos presentes : Nat) : Bool := decide (mitadMasUno presentes ≤ votos)

/-- Art. 8, numeral 2: "Será mayoría absoluta, el voto favorable de la mitad más
uno de las y los asambleístas que integran la Asamblea Nacional". -/
def absolutaLofl (votos miembros : Nat) : Bool := decide (mitadMasUno miembros ≤ votos)

/-- Art. 8, numeral 3: "Será mayoría calificada, el voto favorable de las dos
terceras partes de las y los asambleístas que integran la Asamblea Nacional." -/
def calificada (votos miembros : Nat) : Bool := alMenos 2 3 votos miembros

/-- Con 151 integrantes: 77 para la absoluta y 101 para la calificada. -/
example : mitadMasUno 151 = 77 := by decide
example : absolutaLofl 76 151 = false ∧ absolutaLofl 77 151 = true := by decide
example : calificada 100 151 = false ∧ calificada 101 151 = true := by decide

/-- Con 137 integrantes la absoluta es de 70 y no de 69. -/
example : absolutaLofl 69 137 = false ∧ absolutaLofl 70 137 = true := by decide

theorem absolutaLofl_iff (v n : Nat) : absolutaLofl v n = true ↔ n + 2 ≤ v * 2 := by
  simp only [absolutaLofl, decide_eq_true_eq]
  unfold mitadMasUno
  omega

/-- Subir los dos tercios al entero siguiente es lo mismo que pedir "al menos"
dos tercios: en la mayoría calificada la regla de redondeo no cambia nada. -/
theorem calificada_iff_entero_superior (v n : Nat) :
    calificada v n = true ↔ (2 * n + 2) / 3 ≤ v := by
  simp only [calificada, alMenos, decide_eq_true_eq]
  omega

/-! ## Comparación con la Constitución -/

/-- La mayoría absoluta de esta ley es la que el modelo de la Constitución usa para la Asamblea. -/
theorem absolutaLofl_es_la_de_la_constitucion (v n : Nat) :
    absolutaLofl v n = mayoriaDeLaAsamblea v n := by
  rw [Bool.eq_iff_iff, absolutaLofl_iff]
  simp only [mayoriaDeLaAsamblea, decide_eq_true_eq]

/-- La mayoría absoluta de esta ley es siempre más de la mitad de los integrantes. -/
theorem absolutaLofl_es_absoluta (v n : Nat) (h : absolutaLofl v n = true) :
    mayoriaAbsoluta v n = true := by
  rw [absolutaLofl_iff] at h
  simp only [mayoriaAbsoluta, decide_eq_true_eq]
  omega

/-- Las dos lecturas difieren en un solo caso: cuando el número de integrantes es
impar y los votos son exactamente uno más que los demás. Con 151 integrantes, ese
caso es 76 contra 75. -/
theorem difieren_solo_por_un_voto (v n : Nat) :
    (mayoriaAbsoluta v n = true ∧ absolutaLofl v n = false) ↔ v * 2 = n + 1 := by
  rw [← Bool.not_eq_true, absolutaLofl_iff]
  simp only [mayoriaAbsoluta, decide_eq_true_eq]
  omega

/-- Con un número par de integrantes son la misma mayoría. -/
theorem iguales_si_son_pares (v k : Nat) :
    absolutaLofl v (2 * k) = mayoriaAbsoluta v (2 * k) := by
  rw [Bool.eq_iff_iff, absolutaLofl_iff]
  simp only [mayoriaAbsoluta, decide_eq_true_eq]
  omega

/-- La lectura que se descartó para el numeral 2: redondear la mitad hacia abajo y sumar uno. Es
más de la mitad, para cualquier número de integrantes. -/
theorem lectura_alternativa_es_mas_de_la_mitad (v n : Nat) :
    n / 2 + 1 ≤ v ↔ mayoriaAbsoluta v n = true := by
  simp only [mayoriaAbsoluta, decide_eq_true_eq]
  omega

/-- Con cuatro integrantes o más, la calificada contiene a la absoluta. -/
theorem calificada_es_absoluta (v n : Nat) (hn : 4 ≤ n) (h : calificada v n = true) :
    absolutaLofl v n = true := by
  rw [absolutaLofl_iff]
  simp only [calificada, alMenos, decide_eq_true_eq] at h
  omega

/-- Con tres no: dos votos son dos tercios, y la mitad más uno sube a tres. -/
example : calificada 2 3 = true ∧ absolutaLofl 2 3 = false := by decide

/-- La absoluta alcanza para la simple, estén presentes cuantos estén. -/
theorem absoluta_alcanza_simple (v presentes miembros : Nat) (hp : presentes ≤ miembros)
    (h : absolutaLofl v miembros = true) : mayoriaSimple v presentes = true := by
  rw [absolutaLofl_iff] at h
  simp only [mayoriaSimple, decide_eq_true_eq]
  unfold mitadMasUno
  omega

/-! ## Art. 7: quórum -/

/-- Art. 7: "Para la instalación y funcionamiento del Pleno se requerirá la
presencia de la mayoría absoluta de las y los miembros de la Asamblea Nacional."
Se aplica la definición del Art. 8, numeral 2. -/
def hayQuorum (presentes miembros : Nat) : Bool := absolutaLofl presentes miembros

/-- Art. 7: "De no existir la mayoría absoluta de legisladores, la sesión quedará
suspendida de hecho." -/
def suspendidaDeHecho (presentes miembros : Nat) : Bool := !hayQuorum presentes miembros

/-- Con 151 integrantes el Pleno necesita 77 presentes. Con ese quórum mínimo la
mayoría simple es de 40 votos: poco más de la cuarta parte de la Asamblea. -/
theorem simple_con_quorum_minimo :
    hayQuorum 77 151 = true ∧ suspendidaDeHecho 76 151 = true ∧
      mayoriaSimple 40 77 = true ∧ mayoriaSimple 39 77 = false := by decide

/-- Con el quórum justo, una decisión por mayoría absoluta exige que todos los
presentes voten a favor. -/
theorem quorum_justo_exige_unanimidad (v n : Nat) (hv : v ≤ mitadMasUno n)
    (h : absolutaLofl v n = true) : v = mitadMasUno n := by
  simp only [absolutaLofl, decide_eq_true_eq] at h
  omega

/-- En una Asamblea de diez integrantes o más, el quórum justo no da los votos de
una mayoría calificada. -/
theorem quorum_justo_no_alcanza_calificada (v n : Nat) (hn : 10 ≤ n) (hv : v ≤ mitadMasUno n) :
    calificada v n = false := by
  simp only [calificada, alMenos, mitadMasUno, decide_eq_false_iff_not] at *
  omega

/-! ## Art. 8: qué mayoría pide cada decisión -/

/-- Las decisiones del Pleno para las que el Art. 8 fija la mayoría. -/
inductive DecisionPleno where
  /-- "El Pleno de la Asamblea Nacional aprobará por mayoría simple y en un solo
  debate, sus acuerdos o resoluciones." -/
  | acuerdoOResolucion
  /-- "La introducción de semillas y cultivos genéticamente modificados". -/
  | semillasModificadas
  /-- "la declaratoria de interés nacional de áreas protegidas y en zonas
  declaradas intangibles, incluida la explotación forestal". -/
  | interesNacional
  deriving Repr, DecidableEq

/-- Art. 8: los acuerdos y resoluciones van "por mayoría simple y en un solo
debate"; las dos resoluciones especiales, "en dos debates y con el voto favorable
de la mayoría calificada, previo el informe favorable de las comisiones
respectivas". -/
def apruebaDecision (d : DecisionPleno) (debates votos presentes miembros : Nat)
    (informeFavorable : Bool) : Bool :=
  match d with
  | .acuerdoOResolucion => debates == 1 && mayoriaSimple votos presentes
  | _ => debates == 2 && calificada votos miembros && informeFavorable

/-- Una resolución especial no se aprueba sin el informe favorable de la comisión,
aunque vote a favor toda la Asamblea. -/
theorem especial_sin_informe (d : DecisionPleno) (hd : d ≠ .acuerdoOResolucion)
    (debates v p n : Nat) : apruebaDecision d debates v p n false = false := by
  cases d <;> simp_all [apruebaDecision]

/-- Con 77 presentes bastan 40 votos para un acuerdo, y 77 votos no alcanzan para
declarar el interés nacional. -/
example : apruebaDecision .acuerdoOResolucion 1 40 77 151 false = true ∧
    apruebaDecision .interesNacional 2 77 77 151 true = false := by decide

end LeyesEcuador.FuncionLegislativa
