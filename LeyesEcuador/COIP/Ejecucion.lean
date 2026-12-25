import LeyesEcuador.COIP.MedidasCautelares
import LeyesEcuador.Constitucion.Asamblea

/-!
# Sentencia y ejecución de la pena (COIP, Arts. 74, 624, 625, 667, 698 y 699)

Autor: Daniel Sánchez

Cuántos votos hacen una sentencia, cuándo puede cumplirse la pena de una mujer embarazada o de una
persona adulta mayor, cuándo se pasa a los regímenes semiabierto y abierto, y cuándo puede pedirse
de nuevo un indulto.

Los porcentajes de pena cumplida se comparan sin redondear, con `alMenos` de `Asamblea.lean`. El
tiempo cumplido incluye la prisión preventiva y el arresto domiciliario (Art. 59). Las listas de
delitos que no acceden a los regímenes y el perfil de riesgo se reciben como datos (I-516).
-/

namespace LeyesEcuador.COIP

/-! ## Art. 625: votos de la sentencia -/

/-- Art. 625: "Toda sentencia se dictará con el voto concordante de al menos dos juzgadores." -/
def sentenciaConVotosSuficientes (votosConcordantes : Nat) : Bool := decide (2 ≤ votosConcordantes)

/-- En un tribunal de tres juzgadores, dos votos concordantes son la mayoría absoluta del
`Asamblea.lean`. -/
theorem dos_de_tres_es_mayoria (v : Nat) :
    sentenciaConVotosSuficientes v = Constitucion.mayoriaAbsoluta v 3 := by
  simp only [sentenciaConVotosSuficientes, Constitucion.mayoriaAbsoluta]
  by_cases h : 2 ≤ v
  · have h' : 3 < v * 2 := by omega
    simp [h, h']
  · have h' : ¬3 < v * 2 := by omega
    simp [h, h']

/-! ## Art. 624: cuándo se cumple la pena -/

/-- Art. 624: "Ninguna mujer embarazada podrá ser privada de su libertad, ni será notificada con
sentencia, sino noventa días después del parto." `diasDesdeElParto` es `none` durante el
embarazo. -/
def puedeSerPrivadaDeLibertad (diasDesdeElParto : Option Nat) : Bool :=
  match diasDesdeElParto with
  | none => false
  | some d => decide (90 ≤ d)

/-- Mientras el Art. 624 impide privarla de libertad, el Art. 537 permite sustituir la prisión
preventiva por arresto domiciliario: las dos reglas cubren el mismo período. -/
theorem maternidad_sin_hueco (dias : Option Nat) (hijo : Bool)
    (h : puedeSerPrivadaDeLibertad dias = false) : casoEspecialPorMaternidad dias hijo = true := by
  cases dias with
  | none => rfl
  | some d =>
    simp only [puedeSerPrivadaDeLibertad, decide_eq_false_iff_not] at h
    simp only [casoEspecialPorMaternidad, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (by omega)

/-- Art. 624: "En los casos de personas adultas mayores, las penas privativas de libertad se
cumplirán en establecimientos especialmente adaptados para su condición." -/
def lugarDeLaCondena (edad : Nat) : Constitucion.LugarDeCumplimiento :=
  if Constitucion.esAdultoMayor edad then .centroAdecuado else .carcelOrdinaria

/-- Es lo que manda el Art. 38, numeral 7, de la Constitución cuando no se aplican medidas
alternativas. -/
theorem condena_como_art38 (edad : Nat) :
    lugarDeLaCondena edad = Constitucion.lugarDeCumplimiento edad false .condena := by
  simp [lugarDeLaCondena, Constitucion.lugarDeCumplimiento]

/-! ## Arts. 667, 698 y 699: cómputo y regímenes -/

/-- Art. 667: el cómputo puede objetarse "dentro del plazo de cinco días a partir de la
notificación." -/
def objecionDelComputoATiempo (diasDesdeLaNotificacion : Nat) : Bool :=
  decide (diasDesdeLaNotificacion ≤ 5)

/-- Art. 698: "Para acceder a este régimen se requiere el cumplimiento de por menos el 60 % de la
pena impuesta." Los delitos excluidos y el perfil de riesgo alto se reciben como datos. -/
def accedeSemiabierto (penaImpuesta cumplida : Nat) (delitoExcluido riesgoAlto : Bool) : Bool :=
  Constitucion.alMenos 60 100 cumplida penaImpuesta && !delitoExcluido && !riesgoAlto

/-- Art. 699: "Para acceder a este régimen se requiere el cumplimiento de por lo menos el 80 % de
la pena." Tampoco acceden quienes se fugaron o intentaron fugarse. Art. 699, numeral 1: "o aquellas
sancionadas con la revocatoria del régimen semiabierto". -/
def accedeAbierto (penaImpuesta cumplida : Nat) (fuga revocadoElSemiabierto delitoExcluido
    riesgoAlto : Bool) : Bool :=
  Constitucion.alMenos 80 100 cumplida penaImpuesta && !(fuga || revocadoElSemiabierto) && !delitoExcluido && !riesgoAlto

/-- Quien puede pasar al régimen abierto cumple también lo que pide el semiabierto. -/
theorem abierto_incluye_semiabierto (p c : Nat) (f rv e r : Bool)
    (h : accedeAbierto p c f rv e r = true) : accedeSemiabierto p c e r = true := by
  simp only [accedeAbierto, accedeSemiabierto, Constitucion.alMenos, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h ⊢
  exact ⟨⟨by omega, h.1.2⟩, h.2⟩

/-- Con diez años de pena, el semiabierto llega a los seis años y el abierto a los ocho. -/
example : accedeSemiabierto (anios 10) (anios 6) false false = true := by decide
example : accedeSemiabierto (anios 10) (anios 6 - 1) false false = false := by decide
example : accedeAbierto (anios 10) (anios 8) false false false false = true := by decide
example : accedeAbierto (anios 10) (anios 8) false true false false = false := by decide

/-- Los días de prisión preventiva cuentan para el porcentaje (Art. 59): quien pasó un año preso
antes de una condena de cinco, llega al semiabierto tras dos años más. -/
example : accedeSemiabierto (anios 5) (anios 1 + anios 2) false false = true := by decide

/-! ## Art. 74: indulto presidencial -/

/-- Art. 74: "Si la solicitud es negada, se podrá presentar nuevamente si ha transcurrido por lo
menos un año más de cumplimiento de la pena y si se ha observado conducta ejemplar." -/
def puedePedirIndultoDeNuevo (diasCumplidosDesdeLaNegativa : Nat) (conductaEjemplar : Bool) : Bool :=
  decide (anios 1 ≤ diasCumplidosDesdeLaNegativa) && conductaEjemplar

example : puedePedirIndultoDeNuevo 364 true = false := by decide

end LeyesEcuador.COIP
