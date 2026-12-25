import LeyesEcuador.COIP.COIPContravenciones

/-!
# Agravantes generales, expulsión, derechos de participación y ejercicio de la acción (COIP, Arts. 47 a 430.2)

Autor: Daniel Sánchez

Artículos de la parte general y del procedimiento con cifras o plazos que no tenían módulo: la lista
de agravantes del Art. 47, la expulsión de personas extranjeras (Art. 61), la pérdida de los
derechos de participación (Art. 68), el principio de oportunidad (Arts. 412 y 413), el ejercicio
privado de la acción (Art. 415), la remisión de la denuncia (Art. 423) y los incentivos por denuncia
efectiva (Art. 430.2).
-/

namespace LeyesEcuador.COIP

/-! ## Art. 47: circunstancias agravantes -/

/-- Art. 47: "Son circunstancias agravantes de la infracción penal:" Cada constructor es un numeral.
El texto vigente tiene dos numerales 21; aquí son `n21a` y `n21b`. -/
inductive AgravanteGeneral where
  | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10 | n11 | n12 | n13 | n14 | n15 | n16 | n17
  | n18 | n19 | n20 | n21a | n21b | n22 | n23 | n24 | n25 | n26
  deriving Repr, DecidableEq

/-- El numeral 20 (aprehensiones previas en delito flagrante) fue declarado inconstitucional por la
sentencia 53-20-IN/21, y los numerales 25 y 26 de 2025 cayeron con la sentencia 51-25-IN/25. La ley
del R.O.-8S. 407 (11-XI-2026) agregó otro numeral 25.

Art. 47, numeral 25: "Aprovecharse de la situación de desplazamiento interno forzado o de
confinamiento forzado en que se encuentre la víctima para cometer la infracción". -/
def AgravanteGeneral.vigente : AgravanteGeneral → Bool
  | .n20 | .n26 => false
  | _ => true

/-- Número de agravantes vigentes en una lista, para el Art. 44. -/
def agravantesVigentes (l : List AgravanteGeneral) : Nat := (l.filter (·.vigente)).length

/-- La pena según las circunstancias del Art. 44, contando solo agravantes vigentes. -/
def penaConAgravantes (r : Rango) (atenuantes : Nat) (l : List AgravanteGeneral) : Rango :=
  penaSegunCircunstancias r atenuantes (agravantesVigentes l)

/-- Art. 47, numeral 1: "Ejecutar la infracción con alevosía o fraude." Basta una agravante vigente
para pasar al máximo aumentado en un tercio. -/
example : penaConAgravantes (rangoAnios 1 3) 0 [.n1] = ⟨anios 4, anios 4⟩ := by decide

/-- Las aprehensiones previas del numeral 20 ya no agravan: con solo ese numeral rige el rango del
tipo. -/
theorem numeral_20_no_agrava (r : Rango) : penaConAgravantes r 0 [.n20] = r := by
  simp [penaConAgravantes, agravantesVigentes, AgravanteGeneral.vigente, penaSegunCircunstancias]

/-- Veinticinco numerales están vigentes. -/
theorem veinticinco_vigentes :
    agravantesVigentes [.n1, .n2, .n3, .n4, .n5, .n6, .n7, .n8, .n9, .n10, .n11, .n12, .n13, .n14,
      .n15, .n16, .n17, .n18, .n19, .n20, .n21a, .n21b, .n22, .n23, .n24, .n25, .n26] = 25 := by
  decide

/-! ## Arts. 61 y 68: expulsión y derechos de participación -/

/-- Art. 61: al condenar a una persona extranjera, el juez ordena "la expulsión y la prohibición de
retorno al territorio ecuatoriano por un periodo de diez años."

Art. 61: si reingresa y es sorprendida, "será expulsada de manera inmediata por la autoridad
competente, reiniciándose el cómputo del plazo de prohibición de entrada."

Art. 61: "El juez competente resolverá la solicitud en un plazo máximo de quince (15) dias". -/
def prohibicionRetorno : Nat := anios 10

def plazoResolverExpulsion : Nat := 15

/-- Día, contado desde la expulsión original, en que termina la prohibición si hubo un reingreso
el día `reingreso`: el plazo vuelve a correr entero. Entrar cuando la prohibición ya terminó no la
reinicia. -/
def finProhibicion (reingreso : Option Nat) : Nat :=
  match reingreso with
  | none => prohibicionRetorno
  | some d => if d ≤ prohibicionRetorno then d + prohibicionRetorno else prohibicionRetorno

example : finProhibicion (some 4000) = prohibicionRetorno := by decide

/-- Reingresar nunca acorta la prohibición. -/
theorem reingreso_no_acorta (d : Nat) : finProhibicion none ≤ finProhibicion (some d) := by
  simp only [finProhibicion]
  split <;> omega

/-- Art. 61, numeral 2: no se expulsa a quien "haya contraido matrimonio o registrada unión de hecho
con una persona ecuatoriana o extranjera residente en Ecuador con al menos dos (2) años de
anterioridad al cometimiento del delito."

Art. 61: "Las excepciones previstas en los numerales 1 y 2 no serán aplicables en los casos de
delitos contra la seguridad del Estado, el orden público, la vida, la integridad personal". La lista
de delitos excluidos es un dato. -/
def expulsionExceptuada (proteccionInternacional vinculoPrimerGrado : Bool)
    (diasMatrimonioAntesDelDelito : Option Nat) (delitoExcluido : Bool) : Bool :=
  !delitoExcluido &&
    (proteccionInternacional || vinculoPrimerGrado ||
      match diasMatrimonioAntesDelDelito with
      | some d => decide (anios 2 ≤ d)
      | none => false)

example : expulsionExceptuada false false (some (anios 2)) false = true ∧
    expulsionExceptuada false false (some (anios 2 - 1)) false = false ∧
    expulsionExceptuada true true (some (anios 5)) true = false := by decide

/-- Art. 68: la persona sentenciada "no podrá ejercerlos por el tiempo determinado en cada tipo
penal, una vez cumplida la pena privativa de libertad."

Art. 68: en peculado, cohecho, lavado de activos y los demás delitos de la lista, "los jueces de
forma obligatoria aplicarán esta sanción por un lapso de entre diez y veinticinco años." -/
def perdidaParticipacionCorrupcion : Rango := rangoAnios 10 25

/-- El día en que la persona recupera los derechos: corre desde que termina la pena. -/
def recuperaDerechos (finPena lapso : Nat) : Nat := finPena + lapso

/-- Con diez años de prisión cumplidos, la persona recupera los derechos de participación, como
pronto, veinte años después de empezar la pena. -/
example : recuperaDerechos (anios 10) perdidaParticipacionCorrupcion.min = anios 20 := rfl

/-! ## Arts. 412 a 430.2: ejercicio de la acción y denuncia -/

/-- Art. 412, numeral 1: el fiscal puede abstenerse "Cuando se trate de una infracción sancionada con
pena privativa de libertad de hasta cinco años, con excepción de las infracciones que comprometen
gravemente el interés público y no vulneren a los intereses del Estado." La pena se mide por el
máximo del tipo (I-529).

Art. 412, numeral 2: "En aquellas infracciones culposas en las que el investigado o procesado sufre
un daño físico grave que le imposibilite llevar una vida normal."

Art. 412: "No podrá aplicarse el principio de oportunidad cuando la persona ha sido sancionada
previamente por el cometimiento de otro delito que afecte al mismo bien jurídico protegido." Los
delitos excluidos (violencia contra la mujer, delincuencia organizada y los demás) son un dato. -/
def oportunidadProcede (r : Rango) (culposaConDanoGrave delitoExcluido sancionMismoBien
    comprometeInteresPublico : Bool) : Bool :=
  !delitoExcluido && !sancionMismoBien &&
    ((decide (r.max ≤ anios 5) && !comprometeInteresPublico) || culposaConDanoGrave)

/-- Un delito de tres a cinco años admite oportunidad; uno de cinco a siete solo si es culposo con
daño grave al procesado. -/
example : oportunidadProcede (rangoAnios 3 5) false false false false = true ∧
    oportunidadProcede (rangoAnios 3 5) false false false true = false ∧
    oportunidadProcede (rangoAnios 5 7) false false false false = false ∧
    oportunidadProcede (rangoAnios 5 7) true false false false = true := by decide

/-- El homicidio culposo (Art. 145, tres a cinco años) entra en el numeral 1. -/
example : oportunidadProcede homicidioCulposo false false false false = true := by decide

/-- Art. 413: si el juzgador no está de acuerdo, "enviará dentro de los tres días siguientes a la o al
fiscal superior, para que ratifique o revoque dicha decisión en el plazo de diez días contados desde
la recepción del expediente." -/
def plazoEnvioFiscalSuperior : Nat := 3

def plazoRatificacion : Nat := 10

/-- En el peor caso, el fiscal superior decide trece días después de la audiencia, si el expediente
llega el mismo día en que se envía. -/
example : plazoEnvioFiscalSuperior + plazoRatificacion = 13 := rfl

/-- Art. 415: "Procede el ejercicio privado de la acción en los siguientes" delitos: calumnia,
usurpación, estupro, lesiones y delitos contra animales de fauna urbana.

Art. 415, numeral 4: "Lesiones que generen incapacidad o enfermedad de hasta treinta días, con
excepción de los casos de violencia contra la mujer o miembros del núcleo familiar y delitos de
tránsito." -/
def lesionDeAccionPrivada (diasIncapacidad : Nat) (violenciaIntrafamiliarOTransito : Bool) : Bool :=
  !violenciaIntrafamiliarOTransito && decide (4 ≤ diasIncapacidad ∧ diasIncapacidad ≤ 30)

/-- Las lesiones de acción privada son las de los numerales 1 y 2 del Art. 152; desde treinta y un
días la acción es pública. -/
theorem accion_privada_numerales_1_y_2 :
    lesionDeAccionPrivada 30 false = true ∧ lesionesPorDias 30 = some ⟨meses 2, anios 1⟩ ∧
      lesionDeAccionPrivada 31 false = false := by decide

/-- Art. 423: la denuncia presentada ante la Policía o el organismo de tránsito "se remitirá en un
plazo máximo de veinticuatro horas a la o al fiscal." -/
def horasRemisionDenuncia : Nat := 24

/-- Art. 430.2: quien aporte pruebas que permitan recuperar bienes de peculado, cohecho, lavado y los
demás delitos de la lista "podrá acceder a una compensación económica proporcional a los recursos
económicos que el Estado logre recuperar, hasta un monto de entre el 10 % y máximo el 20 % de lo
recuperado."

Art. 430.2: "Se podrá acceder a este beneficio una vez que se haya dictado sentencia condenatoria
ejecutoriada."

Art. 430.2: "No podrán acceder a este beneficio quienes, en cualquier grado, hayan participado en la
comisión de la infracción." -/
def compensacionDenuncia (recuperado : Nat) (sentenciaEjecutoriada participo : Bool) :
    Option Rango :=
  if sentenciaEjecutoriada && !participo then
    some ⟨porcentaje 10 recuperado, porcentaje 20 recuperado⟩
  else none

/-- La compensación nunca pasa de la quinta parte de lo recuperado. -/
theorem compensacion_hasta_un_quinto (m : Nat) (r : Rango)
    (h : compensacionDenuncia m true false = some r) : 5 * r.max ≤ m := by
  simp only [compensacionDenuncia, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq]
    at h
  subst h
  show 5 * (m * 20 / 100) ≤ m
  omega

end LeyesEcuador.COIP
