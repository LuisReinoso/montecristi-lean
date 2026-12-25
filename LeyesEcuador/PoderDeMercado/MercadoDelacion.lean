import LeyesEcuador.PoderDeMercado.MercadoMultas

/-!
# Delación: exención y reducción de la multa (LORCPM, Arts. 82, 83 y 84)

Autor: Daniel Sánchez

Quien participó en un acuerdo prohibido y lo revela puede librarse de la multa o pagar menos. La
exención es para el primero que aporta algo que la Superintendencia no tenía. La reducción depende
del puesto: 30 a 50 % para el primero, 20 a 30 % para el segundo y hasta 20 % para los demás. Las dos
piden los mismos cuatro requisitos.

Fuente: Ley Orgánica de Regulación y Control del Poder de Mercado, R.O.-S. 555, 13-X-2011, texto
consolidado de Lexis con última reforma del 24-VII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.PoderDeMercado

/-! ## Art. 83: requisitos comunes -/

/-- Conducta de quien delata. -/
structure Colaboracion where
  /-- 1. Coopera plena, continua y diligentemente durante toda la investigación. -/
  coopera : Bool
  /-- 2. Puso fin a su participación al facilitar las pruebas. -/
  pusoFin : Bool
  /-- 2. La Superintendencia estimó necesario que continuara. -/
  laSCELePidioContinuar : Bool
  /-- 3. Destruyó elementos de prueba. -/
  destruyoPruebas : Bool
  /-- 3. Reveló a terceros su intención o el contenido de la solicitud. -/
  reveloLaSolicitud : Bool
  /-- 4. Adoptó medidas para obligar a otras empresas a participar. -/
  obligoAOtros : Bool
  deriving DecidableEq, Repr

/-- Art. 83: "1. Cooperar plena, continua y diligentemente con la Superintendencia de Competencia
Económica"; "2. Poner fin a su participación en la presunta infracción", "excepto en aquellos
supuestos en los que la Superintendencia de Competencia Económica estime necesario que dicha
participación continúe con el fin de preservar la eficacia de una inspección"; "3. No haber destruido
elementos de prueba relacionados con la solicitud de exención ni haber revelado, directa o
indirectamente, a terceros", su intención; y "4. No haber adoptado medidas para obligar a otras
empresas u operadores económicos a participar en la infracción." -/
def cumpleLosCuatro (c : Colaboracion) : Bool :=
  c.coopera && (c.pusoFin || c.laSCELePidioContinuar) && !c.destruyoPruebas &&
    !c.reveloLaSolicitud && !c.obligoAOtros

/-! ## Art. 83: exención -/

/-- Lo que aporta una solicitud y lo que la Superintendencia ya tenía. -/
structure Solicitud where
  /-- La infracción es una práctica colusoria del Art. 11. -/
  porColusion : Bool
  /-- Es la primera en aportar elementos que permiten ordenar una inspección. -/
  primeraParaInspeccion : Bool
  /-- La Superintendencia ya tenía elementos suficientes para ordenarla. -/
  yaPodiaInspeccionar : Bool
  /-- Es la primera en aportar elementos que permiten comprobar la infracción. -/
  primeraParaComprobar : Bool
  /-- La Superintendencia ya tenía prueba suficiente de la infracción. -/
  yaTeniaPrueba : Bool
  /-- Ya se concedió a otro una exención por la letra a. -/
  exencionPorLetraAConcedida : Bool
  /-- Aporta un valor añadido significativo respecto de lo que ya se tenía. -/
  valorAnadido : Bool
  colaboracion : Colaboracion
  deriving DecidableEq, Repr

/-- Art. 83, letra a: "Sea la primera en aportar elementos de prueba" que "le permitan ordenar el
desarrollo de una inspección en los términos establecidos en los artículos 48 y 49 en relación con
una infracción del artículo 11, siempre y cuando en el momento de aportarse aquellos no se disponga
de elementos suficientes para ordenar la misma". -/
def exencionPorLetraA (s : Solicitud) : Bool :=
  s.porColusion && s.primeraParaInspeccion && !s.yaPodiaInspeccionar

/-- Art. 83, letra b: elementos que "le permitan comprobar una infracción del artículo 11", siempre
que la Superintendencia "no disponga de elementos de prueba suficiente para establecer la existencia
de la infracción y no se haya concedido una exención a una empresa u operador económico o persona
física en virtud de lo establecido en la letra a." -/
def exencionPorLetraB (s : Solicitud) : Bool :=
  s.porColusion && s.primeraParaComprobar && !s.yaTeniaPrueba && !s.exencionPorLetraAConcedida

/-- Art. 83: la Superintendencia "eximirá a una persona natural o jurídica del pago de la multa que
hubiera podido imponerle" por la letra a o la b, si cumple los cuatro requisitos. -/
def eximeDeLaMulta (s : Solicitud) : Bool :=
  (exencionPorLetraA s || exencionPorLetraB s) && cumpleLosCuatro s.colaboracion

/-- La exención es solo para acuerdos: quien confiesa un abuso de poder de mercado no la obtiene. -/
theorem abuso_no_se_exime (s : Solicitud) (h : s.porColusion = false) : eximeDeLaMulta s = false := by
  simp [eximeDeLaMulta, exencionPorLetraA, exencionPorLetraB, h]

/-- Concedida la exención por la letra a, nadie la obtiene ya por la b. -/
theorem una_vez_dada_la_a_no_hay_b (s : Solicitud) (h : s.exencionPorLetraAConcedida = true) :
    exencionPorLetraB s = false := by
  simp [exencionPorLetraB, h]

/-! ## Art. 84: reducción -/

/-- Art. 84: rango de la reducción en porcentaje, según el puesto entre quienes cumplen. "1. La
primera empresa u operador económico o persona natural que cumpla lo establecido en el apartado
anterior, podrá beneficiarse de una reducción de entre el 30 y el 50%." La segunda, "de una reducción
de entre el 20 y el 30%." Las sucesivas, "de una reducción de hasta el 20% del importe de la multa."
El puesto 0 es el primero, sin contar a quien obtuvo la exención (I-3029). -/
def rangoDeReduccion : Nat → Nat × Nat
  | 0 => (30, 50)
  | 1 => (20, 30)
  | _ => (0, 20)

/-- Llegar un puesto después nunca mejora la reducción: el máximo del segundo es el mínimo del
primero, y el máximo de los demás, el mínimo del segundo. -/
theorem llegar_despues_no_mejora :
    (rangoDeReduccion 1).2 = (rangoDeReduccion 0).1 ∧
      ∀ n, (rangoDeReduccion (n + 2)).2 = (rangoDeReduccion 1).1 :=
  ⟨rfl, fun _ => rfl⟩

/-- Art. 84: la reducción es para quienes, "sin reunir los requisitos establecidos en el inciso
primero del artículo anterior", "Faciliten elementos de prueba de la presunta infracción que aporten
un valor añadido significativo" y "Cumplan los requisitos establecidos en los números 1, 2, 3 y 4 del
artículo anterior." -/
def reduccionAdmisible (s : Solicitud) (puesto porciento : Nat) : Bool :=
  !(exencionPorLetraA s || exencionPorLetraB s) && s.valorAnadido &&
    cumpleLosCuatro s.colaboracion && decide ((rangoDeReduccion puesto).1 ≤ porciento) &&
    decide (porciento ≤ (rangoDeReduccion puesto).2)

/-- Exención y reducción no se acumulan. -/
theorem exencion_o_reduccion (s : Solicitud) (n p : Nat) (h : eximeDeLaMulta s = true) :
    reduccionAdmisible s n p = false := by
  simp only [eximeDeLaMulta, Bool.and_eq_true] at h
  simp [reduccionAdmisible, h.1]

/-- Quien obligó a otros a entrar en el cartel no obtiene ni exención ni reducción, aunque sea el
primero en delatarlo. -/
theorem quien_coacciona_no_se_beneficia (s : Solicitud) (n p : Nat)
    (h : s.colaboracion.obligoAOtros = true) :
    eximeDeLaMulta s = false ∧ reduccionAdmisible s n p = false := by
  simp [eximeDeLaMulta, reduccionAdmisible, cumpleLosCuatro, h]

/-- Arts. 83 y 84: lo que se paga. `porciento` es la reducción concedida; si no cabe, se paga la
multa entera. -/
def multaAPagar (s : Solicitud) (puesto porciento multa : Nat) : Nat :=
  if eximeDeLaMulta s then 0
  else if reduccionAdmisible s puesto porciento then multa - porcentaje porciento multa
  else multa

/-- Sin exención, quien delata paga al menos la mitad de la multa. -/
theorem sin_exencion_paga_la_mitad (s : Solicitud) (n p m : Nat) (h : eximeDeLaMulta s = false) :
    m ≤ 2 * multaAPagar s n p m := by
  simp only [multaAPagar, h, Bool.false_eq_true, ite_false]
  split
  · rename_i hr
    simp only [reduccionAdmisible, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hp : p ≤ 50 := by
      have := hr.2
      match n with
      | 0 => exact this
      | 1 => simp only [rangoDeReduccion] at this; omega
      | n + 2 => simp only [rangoDeReduccion] at this; omega
    have hm : m * p ≤ m * 50 := Nat.mul_le_mul_left m hp
    have hq : porcentaje p m = m * p / 100 := rfl
    rw [hq]
    omega
  · omega

/-- Colaboración que cumple los cuatro requisitos. -/
def colaboracionPlena : Colaboracion := ⟨true, true, false, false, false, false⟩

/-- Tres empresas de un cartel con una multa de US$ 1.000.000 cada una. La primera revela lo que
permite la inspección y no paga. La segunda aporta prueba nueva y puede pagar US$ 500.000. La tercera
llega cuando ya hay otra antes: paga al menos US$ 700.000. -/
example :
    let exenta : Solicitud := ⟨true, true, false, false, false, false, true, colaboracionPlena⟩
    let otra : Solicitud := ⟨true, false, true, false, false, true, true, colaboracionPlena⟩
    multaAPagar exenta 0 0 (usd 1000000) = 0 ∧
      multaAPagar otra 0 50 (usd 1000000) = usd 500000 ∧
      multaAPagar otra 1 30 (usd 1000000) = usd 700000 ∧
      multaAPagar otra 1 31 (usd 1000000) = usd 1000000 := by decide

/-- Art. 82, literal d: atenúa "La colaboración activa y efectiva con la Superintendencia de
Competencia Económica llevada a cabo fuera de los supuestos de exención y de reducción del importe de
la multa regulados en los artículos 83 y 84 de esta Ley." -/
def colaboracionAtenua (s : Solicitud) (puesto porciento : Nat) (colaboracionEfectiva : Bool) : Bool :=
  colaboracionEfectiva && !eximeDeLaMulta s && !reduccionAdmisible s puesto porciento

/-- La misma colaboración no se premia dos veces: quien ya obtuvo la reducción no tiene además la
atenuante. -/
theorem reduccion_excluye_la_atenuante (s : Solicitud) (n p : Nat) (c : Bool)
    (h : reduccionAdmisible s n p = true) : colaboracionAtenua s n p c = false := by
  simp [colaboracionAtenua, h]

/-! ## Arts. 83 y 84: directivos -/

/-- Art. 83: la exención "beneficiará igualmente a sus representantes legales, o a las personas
integrantes de los órganos directivos y que hayan intervenido en el acuerdo o decisión, siempre y
cuando hayan colaborado con la Superintendencia de Competencia Económica." Art. 84: la reducción de
la empresa será aplicable, "en el mismo porcentaje", a la multa de sus representantes o directivos
que hayan colaborado. -/
def multaAPagarDirectivo (s : Solicitud) (puesto porciento multa : Nat) (colaboro : Bool) : Nat :=
  if colaboro then multaAPagar s puesto porciento multa else multa

/-- El directivo que no colabora paga su multa entera aunque la empresa quede exenta. -/
theorem directivo_que_no_colabora_paga (s : Solicitud) (n p m : Nat) :
    multaAPagarDirectivo s n p m false = m := rfl

end LeyesEcuador.PoderDeMercado
