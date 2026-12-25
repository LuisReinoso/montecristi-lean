import LeyesEcuador.CodigoCivil.Matrimonio
import LeyesEcuador.CodigoCivil.Sucesiones

/-!
# Unión de hecho (Código Civil, Arts. 222, 223, 231, 233 y 233A)

Autor: Daniel Sánchez

> La unión estable y monogámica entre dos personas libres de vínculo
> matrimonial, mayores de edad, que formen un hogar de hecho, genera los
> mismos derechos y obligaciones que tienen las familias constituidas mediante
> matrimonio y da origen a una sociedad de bienes.

El Art. 68 de la Constitución deja a la ley "el lapso" de la unión de hecho
(I-47). El Art. 223 del Código Civil lo fija como presunción: dos años. Como en
el matrimonio, el modelo no tiene en cuenta el sexo de los convivientes (I-254).

Los Arts. 224 a 230 y 232 tratan del régimen de bienes, la terminación y los
beneficios sociales sin cifras que calcular.
-/

namespace LeyesEcuador.CodigoCivil

/-! ## Arts. 222 y 223: requisitos y prueba -/

/-- Lo que el modelo sabe de cada conviviente. -/
structure Conviviente where
  edad : Nat
  libreDeVinculoMatrimonial : Bool := true
  deriving Repr

/-- Art. 222: "entre dos personas libres de vínculo matrimonial, mayores de
edad, que formen un hogar de hecho". -/
def requisitosArt222 (a b : Conviviente) (hogarDeHecho : Bool) : Bool :=
  a.libreDeVinculoMatrimonial && b.libreDeVinculoMatrimonial &&
    esMayorDeEdad a.edad && esMayorDeEdad b.edad && hogarDeHecho

/-- Art. 223: "En caso de controversia o para efectos probatorios, se presumirá
que la unión es estable y monogámica, transcurridos al menos dos años de esta."
Meses completos (I-1505). -/
def presuncionDeEstabilidad (mesesDeUnion : Nat) : Bool := decide (24 ≤ mesesDeUnion)

/-- Art. 223: el juez "verificará que no se trate de ninguna de las personas
enumeradas en el artículo 95." Sin la presunción, la estabilidad puede
probarse de otro modo (dato). -/
def unionDeHechoProbada (a b : Conviviente) (i : Impedimentos) (hogarDeHecho : Bool)
    (mesesDeUnion : Nat) (estabilidadProbadaDeOtroModo : Bool) : Bool :=
  requisitosArt222 a b hogarDeHecho &&
    (presuncionDeEstabilidad mesesDeUnion || estabilidadProbadaDeOtroModo) &&
    causalesArt95 ⟨a.edad, false⟩ ⟨b.edad, false⟩
      { i with vinculoNoDisuelto := !a.libreDeVinculoMatrimonial || !b.libreDeVinculoMatrimonial }
      == []

/-- Quien forma una unión de hecho probada tiene la edad para casarse (Art.
83). -/
theorem union_tiene_edad_de_matrimonio (a b : Conviviente) (i : Impedimentos) (h : Bool)
    (m : Nat) (e : Bool) (hu : unionDeHechoProbada a b i h m e = true) :
    puedeCasarsePorEdad a.edad = true ∧ puedeCasarsePorEdad b.edad = true := by
  simp only [unionDeHechoProbada, requisitosArt222, Bool.and_eq_true] at hu
  exact ⟨hu.1.1.1.1.2, hu.1.1.1.2⟩

/-- Dos años de convivencia, sin impedimentos: unión probada por la presunción. -/
example : unionDeHechoProbada ⟨30, true⟩ ⟨28, true⟩ {} true 24 false = true := by decide

/-- Veintitrés meses no bastan para la presunción. -/
example : unionDeHechoProbada ⟨30, true⟩ ⟨28, true⟩ {} true 23 false = false := by decide

/-- Dos hermanos no forman unión de hecho (Art. 95, numeral 6). -/
example : unionDeHechoProbada ⟨30, true⟩ ⟨28, true⟩ { consanguinidad := some hermanos } true 60
    false = false := by decide

/-- Con un conviviente casado no hay unión de hecho. -/
example : unionDeHechoProbada ⟨30, false⟩ ⟨28, true⟩ {} true 60 false = false := by decide

/-! ## Art. 231: sucesión del conviviente -/

/-- Art. 231: las reglas de la sucesión intestada "en lo que concierne al
cónyuge, se aplicarán al conviviente que sobreviviere, del mismo modo que los
preceptos relacionados a la porción conyugal." El conviviente sobreviviente
ocupa el lugar del cónyuge. -/
def conConvivienteSobreviviente (s : Sobrevivientes) : Sobrevivientes :=
  { s with conyuge := true }

/-- El conviviente recibe lo mismo que habría recibido un cónyuge. -/
theorem conviviente_como_conyuge (s : Sobrevivientes) (a : Nat) :
    (reparto (conConvivienteSobreviviente s) a).conyuge = (reparto { s with conyuge := true } a).conyuge :=
  rfl

/-- Sin hijos y con la madre viva, el conviviente recibe la mitad. -/
example : (reparto (conConvivienteSobreviviente { ascendientesDeGradoMasProximo := 1 })
    (usd 80000)).conyuge = usd 40000 := by decide

/-! ## Art. 233: hijo concebido en el matrimonio o la unión -/

/-- Art. 233: "El hijo que nace después de expirados los ciento ochenta días
subsiguientes al matrimonio, se reputa concebido en él". "Esta presunción se
extenderá al conviviente en los casos de unión de hecho que reúna los
requisitos previstos en este Código." Días numerados como en `Fecha.ordinal`. -/
def seReputaConcebidoEnElMatrimonio (diaDelMatrimonio diaDelNacimiento : Nat) : Bool :=
  decide (diaDelMatrimonio + 180 < diaDelNacimiento)

/-- Art. 62: cuando opera la presunción del Art. 233, la concepción pudo
ocurrir desde el día del matrimonio: los 180 días son el mínimo de gestación que
presume el Art. 62. -/
theorem art233_conforme_art62 (m n : Nat) (h : seReputaConcebidoEnElMatrimonio m n = true) :
    ∃ c, m ≤ c ∧ concepcionPosible n c = true := by
  simp only [seReputaConcebidoEnElMatrimonio, decide_eq_true_eq] at h
  refine ⟨n - 181, by omega, ?_⟩
  simp only [concepcionPosible, Bool.and_eq_true, decide_eq_true_eq]
  omega

example : seReputaConcebidoEnElMatrimonio 0 180 = false ∧
    seReputaConcebidoEnElMatrimonio 0 181 = true := by decide

/-! ## Art. 233A: impugnación de la paternidad o maternidad -/

/-- Art. 233A: quiénes pueden impugnar: "Quien se pretenda verdadero padre o madre", el hijo, "El que
consta legalmente registrado como padre o madre y cuya filiación impugna" y "Las personas a quienes la
paternidad o maternidad impugnable perjudique en sus derechos sobre la sucesión de los que constan
legalmente como padre o madre". -/
inductive QuienImpugna where
  | pretendidoPadreOMadre
  | hijo
  | registradoComoPadreOMadre
  | perjudicadoEnLaSucesion
  deriving Repr, DecidableEq

/-- Art. 233A: solo a los perjudicados en la sucesión este artículo les fija plazo: "En este caso, el
plazo para impugnar será de ciento ochenta días contados a partir de la defunción del padre o madre."
Días corridos desde la defunción. -/
def impugnacionEnPlazo (q : QuienImpugna) (diasDesdeLaDefuncion : Nat) : Bool :=
  q != .perjudicadoEnLaSucesion || decide (diasDesdeLaDefuncion ≤ 180)

/-- El hijo puede impugnar años después; un heredero perjudicado, hasta el día 180. -/
example : impugnacionEnPlazo .hijo 5000 = true ∧
    impugnacionEnPlazo .perjudicadoEnLaSucesion 180 = true ∧
    impugnacionEnPlazo .perjudicadoEnLaSucesion 181 = false := by decide

end LeyesEcuador.CodigoCivil
