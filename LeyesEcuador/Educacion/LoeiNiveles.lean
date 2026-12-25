import LeyesEcuador.Constitucion.Educacion

/-!
# Niveles, edades, año lectivo y escolaridad inconclusa (LOEI, Arts. 6, 13, 14, 52 a 54, 56, 57, 60, 62, 69, 70, 83, 84, 228)

Autor: Daniel Sánchez

El articulado es el de la Codificación publicada en el Registro Oficial 5S. 689 (22-XI-2024), que
renumeró la ley de 2011.

Los tres niveles de la educación escolarizada, la edad que la ley asigna a cada uno, los años que
dura cada nivel y quién puede entrar a los programas de escolaridad inconclusa. La edad es la de
años cumplidos y "mayor de N años" es quien cumplió N (I-04).

La obligatoriedad y la gratuidad del Art. 6 se prueban iguales a las del Art. 28 de la
Constitución.
-/

namespace LeyesEcuador.Educacion

/-! ## Arts. 6 y 52: niveles, obligatoriedad y gratuidad -/

/-- Art. 52: la educación escolarizada "Tiene tres niveles: nivel de educación inicial, nivel de
educación básico y nivel de educación bachillerato." -/
inductive NivelEscolar where
  | inicial
  | basico
  | bachillerato
  deriving Repr, DecidableEq

/-- El nivel que le corresponde en la lista del Art. 28 de la Constitución. -/
def NivelEscolar.enLaConstitucion : NivelEscolar → Constitucion.Nivel
  | .inicial => .inicial
  | .basico => .basico
  | .bachillerato => .bachillerato

/-- Art. 6, literal n: "Se establece la obligatoriedad de la educación desde el nivel de educación
inicial hasta el nivel de bachillerato o su equivalente en cualquier etapa o ciclo de la vida de las
personas". -/
def nivelObligatorio : NivelEscolar → Bool
  | .inicial | .basico | .bachillerato => true

/-- La ley declara obligatorios los mismos niveles que el Art. 28 de la Constitución. -/
theorem obligatorios_como_la_constitucion (n : NivelEscolar) :
    nivelObligatorio n = Constitucion.obligatorio n.enLaConstitucion := by
  cases n <;> rfl

/-- Qué clase de institución ofrece la educación, según quién la financia. -/
inductive Sostenimiento where
  | fiscal
  | municipal
  | comunitaria
  | fiscomisional
  | particular
  deriving Repr, DecidableEq

/-- Art. 6, literal m: "Se garantiza la gratuidad de la educación pública a través de la eliminación
de cualquier cobro de valores por conceptos de matrículas, pensiones y otros rubros". Art. 83: los
establecimientos públicos "son fiscales, municipales o comunitarias. La educación impartida por estas
instituciones es laica y gratuita, sin costo para sus beneficiarios." Una institución
fiscomisional también es gratuita si el Estado la financia por completo. Art. 84: las "que cuenten con
financiamiento total del Estado deberán garantizar el principio de gratuidad", y las "que reciban
financiamiento parcial del Estado contarán con el cobro de" matrículas y pensiones. -/
def cobroPermitido (s : Sostenimiento) (financiamientoTotalDelEstado : Bool) : Bool :=
  match s with
  | .fiscal | .municipal | .comunitaria => false
  | .fiscomisional => !financiamientoTotalDelEstado
  | .particular => true

/-- Ninguna institución pública cobra, la financie quien la financie. -/
theorem publica_no_cobra (f : Bool) :
    cobroPermitido .fiscal f = false ∧ cobroPermitido .municipal f = false ∧
      cobroPermitido .comunitaria f = false := ⟨rfl, rfl, rfl⟩

/-- La fiscomisional cobra solo si el Estado no la financia por completo. -/
theorem fiscomisional_cobra_si_financiamiento_parcial (f : Bool) :
    cobroPermitido .fiscomisional f = true ↔ f = false := by
  cases f <;> simp [cobroPermitido]

/-! ## Arts. 53, 54, 56 y 57: edades y duración -/

/-- Etapa que corresponde a una edad. -/
inductive Etapa where
  | primeraInfancia
  | escolar (n : NivelEscolar)
  | despuesDelBachillerato
  deriving Repr, DecidableEq

/-- Art. 56: "La educación general básica está compuesta por diez años de atención obligatoria". -/
def aniosDeBasica : Nat := 10

/-- Art. 57: "El bachillerato general comprende tres años de educación obligatoria a continuación de
la educación general básica." -/
def aniosDeBachillerato : Nat := 3

/-- Art. 53: la atención a la primera infancia "Está dirigida a personas desde el nacimiento hasta los
tres años de edad". Art. 54: la educación inicial acompaña a "los niños y niñas desde los tres años
hasta los cinco años de edad". Los dos artículos nombran los tres años; aquí cada etapa termina al
cumplir la edad que cierra el rango (I-2301). La básica y el bachillerato siguen sin
interrupción durante los años que fijan los Arts. 56 y 57. -/
def etapaTeorica (edad : Nat) : Etapa :=
  if edad < 3 then .primeraInfancia
  else if edad < 5 then .escolar .inicial
  else if edad < 5 + aniosDeBasica then .escolar .basico
  else if edad < 5 + aniosDeBasica + aniosDeBachillerato then .escolar .bachillerato
  else .despuesDelBachillerato

example : etapaTeorica 2 = .primeraInfancia := by decide
example : etapaTeorica 3 = .escolar .inicial := by decide
example : etapaTeorica 4 = .escolar .inicial := by decide
example : etapaTeorica 5 = .escolar .basico := by decide
example : etapaTeorica 14 = .escolar .basico := by decide
example : etapaTeorica 15 = .escolar .bachillerato := by decide
example : etapaTeorica 18 = .despuesDelBachillerato := by decide

/-- Años que dura cada nivel. Los dos de la inicial salen del rango de tres a cinco años. -/
def aniosDelNivel : NivelEscolar → Nat
  | .inicial => 5 - 3
  | .basico => aniosDeBasica
  | .bachillerato => aniosDeBachillerato

/-- La educación obligatoria suma quince años, de los tres a los dieciocho. -/
theorem quince_anios_obligatorios :
    aniosDelNivel .inicial + aniosDelNivel .basico + aniosDelNivel .bachillerato = 15 ∧
      3 + 15 = 18 := by decide

/-- Quien está en un nivel escolar tiene entre tres y diecisiete años cumplidos. -/
theorem edad_escolar (e : Nat) (n : NivelEscolar) (h : etapaTeorica e = .escolar n) :
    3 ≤ e ∧ e ≤ 17 := by
  constructor
  · refine Nat.le_of_not_lt fun h3 => ?_
    simp [etapaTeorica, h3] at h
  · refine Nat.le_of_not_lt fun h17 => ?_
    have h1 : ¬ e < 3 := by omega
    have h2 : ¬ e < 5 := by omega
    have h4 : ¬ e < 15 := by omega
    have h5 : ¬ e < 18 := by omega
    simp [etapaTeorica, aniosDeBasica, aniosDeBachillerato, h1, h2, h4, h5] at h

/-! ## Art. 54: quién responde por la educación de los más pequeños -/

/-- Responsable principal. -/
inductive Responsable where
  | familia
  | estado
  deriving Repr, DecidableEq

/-- Art. 54: "La educación de los niños y niñas desde su nacimiento hasta los tres años de edad es
responsabilidad principal de la familia", y la de "los niños y niñas, entre tres a cinco años, es
obligación del Estado". Desde los cinco años rige la obligación de los demás niveles. -/
def responsableDeLaEducacion (edad : Nat) : Responsable :=
  if edad < 3 then .familia else .estado

/-- La obligación del Estado empieza donde empieza la educación obligatoria. -/
theorem estado_responde_desde_la_inicial (e : Nat) :
    responsableDeLaEducacion e = .familia ↔ etapaTeorica e = .primeraInfancia := by
  simp only [responsableDeLaEducacion, etapaTeorica]
  split
  · simp
  · simp only [reduceCtorEq, false_iff]
    split
    · simp
    · split
      · simp
      · split <;> simp

/-! ## Art. 60: bachillerato técnico productivo -/

/-- Art. 60: el bachillerato técnico productivo "es de carácter optativo, dura un año y el único
requisito de ingreso es haber obtenido el título de bachiller." La edad no cuenta. -/
def puedeIngresarAlTecnicoProductivo (tituloDeBachiller : Bool) (_edad : Nat) : Bool :=
  tituloDeBachiller

/-- Años de estudio de quien suma el técnico productivo a su bachillerato. -/
def aniosHastaElTecnicoProductivo : Nat := aniosDeBasica + aniosDeBachillerato + 1

example : aniosHastaElTecnicoProductivo = 14 := by decide

/-! ## Art. 62: año lectivo -/

/-- Modalidades del Art. 62. -/
inductive Modalidad where
  | presencial
  | semipresencial
  | aDistancia
  deriving Repr, DecidableEq

/-- Art. 62, literal a: la educación presencial exige asistencia regular "durante el año lectivo, cuya
duración es de doscientos días laborables de régimen escolar". Para las otras dos modalidades la ley
no fija días. -/
def diasDelAnioLectivo : Modalidad → Option Nat
  | .presencial => some 200
  | _ => none

/-- Art. 62: las modalidades semipresencial y a distancia "tendrán que cumplir con los mismos
estándares y exigencia académica de la educación presencial." -/
def exigeEstandaresDeLaPresencial (_m : Modalidad) : Bool := true

/-- Doscientos días laborables son cuarenta semanas de cinco días. -/
theorem anio_lectivo_cuarenta_semanas : diasDelAnioLectivo .presencial = some (40 * 5) := by decide

/-! ## Arts. 69 y 70: educación artesanal y escolaridad inconclusa -/

/-- Art. 69: la educación artesanal es "una oferta alternativa al bachillerato para estudiantes que
tengan aprobado el séptimo año de educación básica." -/
def puedeIngresarAArtesanal (anioDeBasicaAprobado : Nat) : Bool := decide (7 ≤ anioDeBasicaAprobado)

/-- A la educación artesanal se entra tres años antes de terminar la básica. -/
theorem artesanal_antes_de_terminar_la_basica :
    puedeIngresarAArtesanal (aniosDeBasica - 3) = true ∧
      puedeIngresarAArtesanal (aniosDeBasica - 4) = false := by decide

/-- Art. 70: "Las personas mayores de quince años que no han culminado la educación general básica y
las mayores de dieciocho años que no han concluido el nivel de bachillerato, sin considerar ninguna
otra forma de rezago, accederán a programas, proyectos y servicios educativos intensivos". "Mayor de"
quince años es quien ya los cumplió (I-04). -/
def accedeAEscolaridadInconclusa (edad : Nat) (terminoBasica terminoBachillerato : Bool) : Bool :=
  (decide (15 ≤ edad) && !terminoBasica) || (decide (18 ≤ edad) && !terminoBachillerato)

example : accedeAEscolaridadInconclusa 14 false false = false := by decide
example : accedeAEscolaridadInconclusa 15 false false = true := by decide
example : accedeAEscolaridadInconclusa 17 true false = false := by decide
example : accedeAEscolaridadInconclusa 18 true false = true := by decide

/-- Las edades del Art. 70 son las del final teórico de cada nivel: quien empezó a tiempo termina la
básica a los quince y el bachillerato a los dieciocho. -/
theorem rezago_empieza_al_terminar_el_nivel (e : Nat) :
    (accedeAEscolaridadInconclusa e false true = true ↔ 5 + aniosDeBasica ≤ e) ∧
      (accedeAEscolaridadInconclusa e true false = true ↔
        5 + aniosDeBasica + aniosDeBachillerato ≤ e) := by
  simp [accedeAEscolaridadInconclusa, aniosDeBasica, aniosDeBachillerato]

/-- Quien terminó los dos niveles no entra al programa, a ninguna edad. -/
theorem con_bachillerato_no_hay_rezago (e : Nat) :
    accedeAEscolaridadInconclusa e true true = false := by
  simp [accedeAEscolaridadInconclusa]

/-! ## Arts. 13, 14 y 228: lo que se enseña a todos -/

/-- Contenidos que la ley manda incluir y que agregaron las reformas de 2026. -/
inductive ContenidoObligatorio where
  | educacionFinanciera
  | seguridadDigital
  | psicoeducacion
  | desarrolloSostenible
  deriving Repr, DecidableEq

/-- Todos los contenidos que agregaron las reformas de 2026. -/
def contenidosDe2026 : List ContenidoObligatorio :=
  [.educacionFinanciera, .seguridadDigital, .psicoeducacion, .desarrolloSostenible]

/-- Art. 13: el Estado garantiza la salud mental, "que incluye la incorporación de la materia
obligatoria" Psicoeducación "en la malla curricular escolar en unidades educativas públicas, privadas
y fiscomisionales". Dos leyes agregaron al artículo un literal pp, y aquí rigen los dos (I-2304). Art.
14: los estudiantes tienen derecho a "Recibir educación práctica en materia de emprendimiento e
innovación, que incluya educación financiera" y a "Recibir educación en seguridad digital y buenas
prácticas en el uso de las tecnologías de la información". Art. 228: la educación para el desarrollo
sostenible "se incorporará de manera obligatoria y transversal en las diferentes áreas del
conocimiento y en el perfil de salida del bachiller ecuatoriano". Un currículo cumple con las
reformas si tiene los cuatro contenidos. -/
def curriculoAlDia (contenidos : List ContenidoObligatorio) : Bool :=
  contenidosDe2026.all (contenidos.contains ·)

example : curriculoAlDia [.educacionFinanciera, .seguridadDigital, .desarrolloSostenible] = false := by
  decide
example : curriculoAlDia [.desarrolloSostenible, .psicoeducacion, .seguridadDigital,
    .educacionFinanciera] = true := by decide

end LeyesEcuador.Educacion
