import LeyesEcuador.CodigoCivil.Personas

/-!
# Nulidad y rescisión (Código Civil, Arts. 1698, 1699, 1708 y 1709)

Autor: Daniel Sánchez

> El plazo para pedir la rescisión dura cuatro años.

La nulidad es absoluta o relativa según el vicio (Art. 1698). La absoluta no
se sanea por un lapso que no pase de quince años (Art. 1699); la relativa da
cuatro años para pedir la rescisión, contados desde un día que depende del
vicio (Art. 1708). Los plazos se cuentan en meses completos (I-1505).

Lean prueba que la incapacidad absoluta del Art. 1463 da nulidad absoluta y la
relativa da nulidad relativa, y que el contrato de un adolescente puede
rescindirse hasta que cumpla veintidós años.

Los Arts. 1697 y 1700 a 1707 y 1710 a 1714 definen la nulidad, quién la alega,
sus efectos y la ratificación, sin cifras que calcular.
-/

namespace LeyesEcuador.CodigoCivil

/-! ## Art. 1698: nulidad absoluta y relativa -/

/-- Vicio de un acto o contrato. -/
inductive Vicio where
  | objetoOCausaIlicita
  /-- Falta de un requisito que se exige por la naturaleza del acto. -/
  | requisitoPorLaNaturaleza
  /-- Incapacidad de quien lo celebró. -/
  | incapacidad (c : Capacidad)
  | error
  | dolo
  | fuerza
  /-- Cualquier otro vicio, incluida la falta de un requisito exigido por la
  calidad o estado de las personas. -/
  | otro
  /-- Art. 1463: la incapacidad relativa que alcanza a "las personas jurídicas". -/
  | incapacidadDePersonaJuridica
  deriving Repr, DecidableEq

/-- Clase de nulidad. -/
inductive Nulidad where
  | absoluta
  | relativa
  deriving Repr, DecidableEq

/-- Art. 1698: "La nulidad producida por un objeto o causa ilícita, y la
nulidad producida por la omisión de algún requisito o formalidad que las leyes
prescriben para el valor de ciertos actos o contratos, en consideración a la
naturaleza de ellos" son nulidades absolutas. "Hay asimismo nulidad absoluta
en los actos y contratos de personas absolutamente incapaces." "Cualquiera
otra especie de vicio produce nulidad relativa, y da derecho a la rescisión
del acto o contrato." Un capaz no produce nulidad por incapacidad. -/
def nulidad : Vicio → Option Nulidad
  | .objetoOCausaIlicita | .requisitoPorLaNaturaleza => some .absoluta
  | .incapacidad .absolutamenteIncapaz => some .absoluta
  | .incapacidad .capaz => none
  | _ => some .relativa

/-- El contrato de un impúber es absolutamente nulo; el de un adolescente,
relativamente nulo; el de un mayor de edad sin otra causa, válido en cuanto a la
capacidad. -/
theorem nulidad_por_edad (e : Nat) :
    nulidad (.incapacidad (capacidad e false false)) =
      if esImpuber e then some .absoluta
      else if esAdolescente e then some .relativa
      else none := by
  simp only [capacidad, Bool.or_false]
  by_cases h1 : esImpuber e = true <;> by_cases h2 : esAdolescente e = true <;>
    simp [h1, h2, nulidad]

example : nulidad (.incapacidad (capacidad 10 false false)) = some .absoluta := by decide
example : nulidad (.incapacidad (capacidad 16 false false)) = some .relativa := by decide
example : nulidad (.incapacidad (capacidad 30 false true)) = some .relativa := by decide

/-! ## Art. 1699: la nulidad absoluta no se sanea en quince años -/

/-- Art. 1699: la nulidad absoluta "no puede sanearse por la ratificación de
las partes, ni por un lapso que no pase de quince años." Se sanea por el
tiempo cuando pasan más de quince años (I-1516). -/
def nulidadAbsolutaSaneada (mesesDesdeElActo : Nat) : Bool := decide (180 < mesesDesdeElActo)

example : nulidadAbsolutaSaneada 180 = false ∧ nulidadAbsolutaSaneada 181 = true := by decide

/-! ## Arts. 1708 y 1709: el cuadrienio -/

/-- Desde qué hecho corre el cuadrienio del Art. 1708. -/
inductive InicioDelCuadrienio where
  | ceseDeLaViolencia
  | celebracion
  | ceseDeLaIncapacidad
  deriving Repr, DecidableEq

/-- Art. 1708: "Este cuadrienio se contará, en el caso de violencia, desde el
día en que ésta hubiere cesado; y en el caso de error o de dolo, desde el día de
la celebración del acto o contrato." "Cuando la nulidad proviene de una
incapacidad legal, se contará el cuadrienio desde el día en que haya cesado
esta incapacidad." Para otros vicios relativos se toma la celebración
(I-1517). "A las personas jurídicas que, por asimilación a los menores, tengan
derecho para pedir la declaración de nulidad, les correrá el cuadrienio desde la
fecha del contrato." -/
def inicioDelCuadrienio : Vicio → InicioDelCuadrienio
  | .fuerza => .ceseDeLaViolencia
  | .incapacidad _ => .ceseDeLaIncapacidad
  | _ => .celebracion

example : inicioDelCuadrienio .incapacidadDePersonaJuridica = .celebracion := rfl

/-- ¿Puede pedirse todavía la rescisión? Meses desde el inicio del cuadrienio. -/
def rescisionOportuna (mesesDesdeElInicio : Nat) : Bool := decide (mesesDesdeElInicio < 48)

/-- Un adolescente que contrató a los dieciséis puede pedir la rescisión hasta
antes de cumplir veintidós años: el cuadrienio empieza al llegar a la mayoría de
edad del Art. 21. Edad en años cumplidos. -/
def rescisionOportunaPorMinoria (edadActual : Nat) : Bool :=
  if esMayorDeEdad edadActual then rescisionOportuna ((edadActual - 18) * 12) else true

theorem rescision_por_minoria_hasta_los_22 (e : Nat) :
    rescisionOportunaPorMinoria e = true ↔ e < 22 := by
  simp only [rescisionOportunaPorMinoria, esMayorDeEdad, rescisionOportuna]
  by_cases h : 18 ≤ e <;> simp [h] <;> omega

/-- Art. 1709: "Los herederos mayores de edad, gozarán del cuadrienio completo
si no hubiere principiado a correr; y gozarán del residuo en caso contrario." -/
def residuoParaElHeredero (mesesCorridosAlCausante : Nat) : Nat := 48 - mesesCorridosAlCausante

/-- Art. 1709: "A los herederos menores empieza a correr el cuadrienio o su
residuo, desde que hubieren llegado a la mayor edad." "Pero en este caso no se
podrá pedir la declaración de nulidad, pasados quince años desde la celebración
del acto o contrato." -/
def herederoPuedePedir (mesesCorridosAlCausante mesesCorridosAlHeredero mesesDesdeLaCelebracion : Nat)
    (herederoMenor : Bool) : Bool :=
  decide (mesesCorridosAlHeredero < residuoParaElHeredero mesesCorridosAlCausante) &&
    (!herederoMenor || decide (mesesDesdeLaCelebracion ≤ 180))

/-- Entre el causante y el heredero mayor de edad nunca hay más de cuatro años. -/
theorem causante_y_heredero_cuatro_anios (a b c : Nat)
    (h : herederoPuedePedir a b c false = true) : a + b < 48 := by
  simp only [herederoPuedePedir, residuoParaElHeredero, Bool.not_false, Bool.true_or,
    Bool.and_true] at h
  have := of_decide_eq_true h
  omega

/-- Al heredero menor, pasados quince años desde el contrato, no le sirve el
residuo. -/
theorem heredero_menor_quince_anios (a b : Nat) {c : Nat} (hc : 180 < c) :
    herederoPuedePedir a b c true = false := by
  have : ¬ c ≤ 180 := by omega
  simp [herederoPuedePedir, this]

example : herederoPuedePedir 30 17 40 false = true ∧ herederoPuedePedir 30 18 40 false = false := by
  decide

end LeyesEcuador.CodigoCivil
