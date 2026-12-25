import LeyesEcuador.CodigoCivil.CivilSociedadConyugal
import LeyesEcuador.Ninez.ConaPatriaPotestad

/-!
# Quién recibe y quién paga alimentos (Código de la Niñez y Adolescencia, innumerados 1 a 13 y Arts. 148 y 149)

Autor: Daniel Sánchez

El título de alimentos del Código es el que puso la ley del 28 de julio de 2009, con 45 artículos
innumerados después del Art. 125. Este archivo trata los titulares (innumerado 4), los obligados
principales y subsidiarios (5 y 7), quién demanda (6), desde cuándo se debe la pensión (8), la
prueba de ADN (9 y 10) y los alimentos de la mujer embarazada (Arts. 148 y 149).

Lean prueba que los titulares son los mismos hijos que dan derecho de uso y habitación en el Art.
190 del Código Civil, y que un tío solo paga si los abuelos y los hermanos no alcanzan a cubrir la
pensión.
-/

namespace LeyesEcuador.Ninez

/-! ## innumerado-tras-125-4: titulares -/

/-- Una persona que reclama alimentos. -/
structure Alimentario where
  edad : Nat
  emancipadoVoluntariamenteConIngresos : Bool := false
  /-- Estudios que le impiden trabajar y falta de recursos propios suficientes. -/
  estudiaYCareceDeRecursos : Bool := false
  /-- Con certificado del CONADIS o de la institución de salud. -/
  discapacidadCertificada : Bool := false
  deriving Repr

/-- innumerado-tras-125-4, numeral 1: "Las niñas, niños y adolescentes, salvo los emancipados
voluntariamente que tengan ingresos propios". Numeral 2: "Los adultos o adultas hasta la edad de 21
años que demuestren que se encuentran cursando estudios en cualquier nivel educativo que les impida
o dificulte dedicarse a una actividad productiva y carezcan de recursos propios y suficientes".
Numeral 3: "Las personas de cualquier edad, que padezcan de una discapacidad o sus circunstancias
físicas o mentales les impida o dificulte procurarse los medios para subsistir por sí mismas".

"Hasta la edad de 21 años" es antes de cumplirlos, como en el Código Civil (I-1501, I-1911). -/
def tieneDerechoAAlimentos (a : Alimentario) : Bool :=
  (decide (a.edad < 18) && !a.emancipadoVoluntariamenteConIngresos) ||
    (decide (18 ≤ a.edad) && decide (a.edad < 21) && a.estudiaYCareceDeRecursos) ||
    a.discapacidadCertificada

example : tieneDerechoAAlimentos { edad := 20, estudiaYCareceDeRecursos := true } = true ∧
    tieneDerechoAAlimentos { edad := 21, estudiaYCareceDeRecursos := true } = false ∧
    tieneDerechoAAlimentos { edad := 45, discapacidadCertificada := true } = true ∧
    tieneDerechoAAlimentos { edad := 16, emancipadoVoluntariamenteConIngresos := true } = false := by
  decide

/-- Si no hay emancipación, los titulares son los mismos hijos que el Art. 190 del Código Civil toma
en cuenta para el uso y habitación de la vivienda. -/
theorem titulares_como_codigo_civil (a : Alimentario)
    (h : a.emancipadoVoluntariamenteConIngresos = false) :
    tieneDerechoAAlimentos a = CodigoCivil.SociedadConyugal.hijoDaDerecho
      { edad := a.edad, estudiaSinRecursos := a.estudiaYCareceDeRecursos,
        discapacidadQueImpideSubsistir := a.discapacidadCertificada } := by
  simp only [tieneDerechoAAlimentos, CodigoCivil.SociedadConyugal.hijoDaDerecho, CodigoCivil.esMenorDeEdad,
    CodigoCivil.esMayorDeEdad, h]
  by_cases h1 : a.edad < 18
  · have : ¬ 18 ≤ a.edad := by omega
    simp [h1, this]
  · have : 18 ≤ a.edad := by omega
    simp only [this, h1, decide_true, decide_false, Bool.false_and, Bool.false_or, Bool.true_and,
      Bool.not_false]
    cases a.estudiaYCareceDeRecursos <;> simp

/-! ## innumerado-tras-125-5 e innumerado-tras-125-7: obligados -/

/-- Parientes que pueden ser obligados subsidiarios, en el orden de la ley. -/
inductive Subsidiario where
  | abuelo
  | hermano
  | tio
  deriving Repr, DecidableEq

/-- Datos de un pariente. -/
structure Pariente where
  parentesco : Subsidiario
  edad : Nat
  discapacitado : Bool := false
  /-- El hermano estudia sin recursos o tiene la discapacidad del numeral 3 del innumerado 4. -/
  esTambienTitular : Bool := false
  /-- Convive con el titular por una medida de protección o como tutor. -/
  conviveConElTitularPorProteccionOTutela : Bool := false
  deriving Repr

/-- innumerado-tras-125-5: los subsidiarios pagan "siempre y cuando no se encuentren discapacitados,
en su orden". Son los abuelos, los tíos y "Los hermanos/as que hayan cumplido 21 años y no estén
comprendidos en los casos de los numerales dos y tres del artículo anterior". innumerado-tras-125-7:
quienes conviven con el titular por una medida de protección o "en ejercicio de la tutela" "no serán
obligados subsidiarios de la pensión de alimentos." -/
def puedeSerSubsidiario (p : Pariente) : Bool :=
  !p.discapacitado && !p.conviveConElTitularPorProteccionOTutela &&
    match p.parentesco with
    | .hermano => decide (21 ≤ p.edad) && !p.esTambienTitular
    | _ => true

example : puedeSerSubsidiario ⟨.hermano, 20, false, false, false⟩ = false ∧
    puedeSerSubsidiario ⟨.hermano, 21, false, false, false⟩ = true ∧
    puedeSerSubsidiario ⟨.abuelo, 60, false, false, true⟩ = false := by decide

/-- innumerado-tras-125-5: "En caso de: ausencia, impedimento, insuficiencia de recursos o
discapacidad de los obligados principales, debidamente comprobado por quien lo alega". Los padres
deben alimentos "aún en los casos de limitación, suspensión o privación de la patria potestad." -/
def seLlamaASubsidiarios (ausencia impedimento insuficiencia discapacidad comprobado : Bool) : Bool :=
  (ausencia || impedimento || insuficiencia || discapacidad) && comprobado

/-- Lo que paga cada grupo, de primero a último: cada uno cubre lo que falta hasta donde alcanzan
sus recursos. -/
def repartirFaltante (falta : Nat) : List Nat → List Nat
  | [] => []
  | capacidad :: resto => min capacidad falta :: repartirFaltante (falta - min capacidad falta) resto

/-- innumerado-tras-125-5: los parientes, "en base al orden previsto en los numerales precedentes",
proveen "hasta completar el monto total de la pensión fijada o asumirla en su totalidad, según el
caso." La ley dice también "de modo simultáneo y con base en sus recursos": aquí el orden rige entre
los tres grupos y la simultaneidad dentro de cada uno, así que cada capacidad es la suma del grupo
(I-1912). `loQuePaganLosPadres` se descuenta primero. -/
def pagoDeSubsidiarios (pension loQuePaganLosPadres abuelos hermanos tios : Nat) : List Nat :=
  repartirFaltante (pension - loQuePaganLosPadres) [abuelos, hermanos, tios]

/-- El reparto cubre todo lo que falta, o todo lo que los parientes pueden pagar, lo que sea menor.
-/
theorem suma_del_reparto (falta : Nat) (cs : List Nat) :
    (repartirFaltante falta cs).sum = min cs.sum falta := by
  induction cs generalizing falta with
  | nil => simp [repartirFaltante]
  | cons c cs ih =>
    simp only [repartirFaltante, List.sum_cons, ih]
    omega

/-- Los subsidiarios nunca pagan más de lo que dejaron de cubrir los padres. -/
theorem subsidiarios_completan (p l a h t : Nat) :
    (pagoDeSubsidiarios p l a h t).sum ≤ p - l := by
  rw [pagoDeSubsidiarios, suma_del_reparto]
  exact Nat.min_le_right _ _

/-- Los tíos solo pagan si los padres, los abuelos y los hermanos juntos no alcanzan. -/
theorem tio_paga_al_final (p l a h t x y z : Nat)
    (hr : pagoDeSubsidiarios p l a h t = [x, y, z]) (hz : 0 < z) : l + a + h < p := by
  simp only [pagoDeSubsidiarios, repartirFaltante, List.cons.injEq, and_true] at hr
  omega

/-- Pensión de US$ 200, un padre que paga 80 y abuelos que pueden 100: los hermanos ponen 20 y los
tíos nada. -/
example : pagoDeSubsidiarios 200 80 100 50 300 = [100, 20, 0] := by decide

/-! ## innumerado-tras-125-6 e innumerado-tras-125-8: demanda -/

/-- Quién presenta la demanda de alimentos de una persona menor de edad. -/
inductive Demandante where
  | progenitorQueLoCuida
  | representanteOCuidadorAFaltaDeEllos
  | elMismoAdolescente (edad : Nat)
  | otro
  deriving Repr, DecidableEq

/-- innumerado-tras-125-6: demanda "La madre o el padre bajo cuyo cuidado se encuentre el hijo o
hija y, a falta de ellos, la persona que ejerza su representación legal o quien esté a cargo de su
cuidado", y "Los y las adolescentes mayores de 15 años." Quince años cumplidos (I-1901). -/
def puedeDemandarAlimentos : Demandante → Bool
  | .progenitorQueLoCuida => true
  | .representanteOCuidadorAFaltaDeEllos => true
  | .elMismoAdolescente e => decide (15 ≤ e) && decide (e < 18)
  | .otro => false

/-- innumerado-tras-125-6: "Para plantear la demanda no se requerirá del auspicio de abogado." El
juez o la parte pueden pedir patrocinio si el caso es complejo. -/
def demandaNecesitaAbogado : Bool := false

/-- Lo que se pide al juez. -/
inductive Peticion where
  | fijacion
  | aumento
  | reduccion
  deriving Repr, DecidableEq

/-- innumerado-tras-125-8: "La pensión de alimentos se debe desde la presentación de la demanda. El
aumento se debe desde la presentación del correspondiente incidente, pero su reducción es exigible
sólo desde la fecha de la resolución que la declara." Días contados en un mismo calendario. -/
def rigeDesde (p : Peticion) (presentacion resolucion : Nat) : Nat :=
  match p with
  | .fijacion | .aumento => presentacion
  | .reduccion => resolucion

/-- Pensión que se debe un día `hoy`, con el valor anterior y el nuevo. -/
def pensionDebidaElDia (p : Peticion) (presentacion resolucion hoy anterior nueva : Nat) : Nat :=
  if rigeDesde p presentacion resolucion ≤ hoy then nueva else anterior

/-- Entre la presentación y la resolución la regla favorece siempre al alimentario: se debe la mayor
de las dos pensiones. -/
theorem mientras_se_resuelve_rige_la_mayor (pres res hoy ant nue : Nat) (h1 : pres ≤ hoy)
    (h2 : hoy < res) :
    (ant ≤ nue → pensionDebidaElDia .aumento pres res hoy ant nue = max ant nue) ∧
      (nue ≤ ant → pensionDebidaElDia .reduccion pres res hoy ant nue = max ant nue) := by
  have h3 : ¬ res ≤ hoy := by omega
  constructor <;> intro h <;> simp only [pensionDebidaElDia, rigeDesde, h1, h3, ite_true, ite_false]
  · omega
  · omega

/-! ## innumerado-tras-125-9 e innumerado-tras-125-10: filiación no establecida -/

/-- Cómo respondió el demandado a la prueba de ADN. -/
inductive RespuestaAlADN where
  | seNiega
  | noTieneRecursos
  | positivo
  | negativo
  deriving Repr, DecidableEq

inductive EfectoDelADN where
  | presuncionYPensionProvisional
  | examenGratuito
  | filiacionYPensionDefinitiva
  | sinFiliacion
  deriving Repr, DecidableEq

/-- innumerado-tras-125-10, letra a): ante la negativa a la prueba, "se presumirá de hecho la
filiación o relación de parentesco". Letra b): si el resultado "es positivo, el Juez/a declarará la
filiación y la correspondiente paternidad o maternidad". Letra c): si alega falta de recursos, el
Ministerio de Salud Pública "realice el examen de ADN en forma gratuita." innumerado-tras-125-13: la
prueba "se tendrá por suficiente para afirmar o descartar la paternidad o maternidad." -/
def efectoDelADN : RespuestaAlADN → EfectoDelADN
  | .seNiega => .presuncionYPensionProvisional
  | .noTieneRecursos => .examenGratuito
  | .positivo => .filiacionYPensionDefinitiva
  | .negativo => .sinFiliacion

/-- innumerado-tras-125-10: "Se prohíbe practicar los exámenes de ADN al que está por nacer; sin
embargo se lo puede hacer en personas fallecidas, cuando ello sea necesario para establecer la
relación parentofilial." -/
def examenDeADNPermitido (porNacer fallecido necesario : Bool) : Bool :=
  !porNacer && (!fallecido || necesario)

/-! ## Arts. 148 y 149: mujer embarazada -/

/-- Situación de la madre. -/
inductive Embarazo where
  | enCurso
  | conHijoVivo (mesesDesdeElNacimiento : Nat)
  /-- Murió antes o después de nacer; el juez fija cuántos meses sigue la protección. -/
  | conHijoFallecido (mesesDesdeLaMuerte mesesQueFijaElJuez : Nat)
  deriving Repr, DecidableEq

/-- Art. 148: la mujer embarazada tiene derecho a alimentos "durante el período de lactancia por un
tiempo de doce meses contados desde el nacimiento del hijo o hija". Si la criatura muere, "la
protección a la madre subsistirá hasta por un período no mayor a doce meses contados desde que se
produjo la muerte fetal o del niño o niña." -/
def madreTieneAlimentos : Embarazo → Bool
  | .enCurso => true
  | .conHijoVivo m => decide (m < 12)
  | .conHijoFallecido m f => decide (m < min f 12)

/-- El juez no puede extender la protección más de doce meses después de la muerte. -/
theorem proteccion_a_lo_mas_doce_meses {m : Nat} (f : Nat) (h : 12 ≤ m) :
    madreTieneAlimentos (.conHijoFallecido m f) = false := by
  simp only [madreTieneAlimentos, decide_eq_false_iff_not]
  omega

/-- Art. 149: pagan "el padre del niño o niña, el presunto padre en el caso del artículo 131, y las
demás personas indicadas en el artículo 129." La ley de 2009 quitó esos dos artículos; las
remisiones se leen a los innumerados 10 y 5, que tratan lo mismo (I-1913). Contra quien no consta
como padre, el juez decreta el pago con "indicios precisos, suficientes y concordantes". -/
def pagaAlimentosDeLaEmbarazada (padreLegal indiciosPrecisosSuficientesYConcordantes : Bool) : Bool :=
  padreLegal || indiciosPrecisosSuficientesYConcordantes

end LeyesEcuador.Ninez
