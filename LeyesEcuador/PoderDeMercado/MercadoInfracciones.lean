import LeyesEcuador.PoderDeMercado.MercadoColusion
import LeyesEcuador.PoderDeMercado.MercadoConcentraciones

/-!
# Infracciones y responsables (LORCPM, Arts. 64.1, 77, 78 y 81)

Autor: Daniel Sánchez

La clasificación de las infracciones, el procedimiento que le toca a cada una y quién responde. La
lista del Art. 78 perdió cinco letras con la Ley Orgánica de Regulación contra la Competencia Desleal
(R.O.-3S. 113, 29-VIII-2025): a), b), i) y j) de las leves y c) de las graves. Los Arts. 64.1 y 81
siguen remitiendo a letras que ya no están o que no corresponden.

Fuente: Ley Orgánica de Regulación y Control del Poder de Mercado, R.O.-S. 555, 13-X-2011, texto
consolidado de Lexis con última reforma del 24-VII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.PoderDeMercado

/-! ## Art. 78: infracciones vigentes -/

/-- Art. 78: "se clasifican en leves, graves y muy graves." -/
inductive Gravedad where
  | leve
  | grave
  | muyGrave
  deriving DecidableEq, Repr

/-- Orden de las clases, de menor a mayor. -/
def Gravedad.nivel : Gravedad → Nat
  | .leve => 1
  | .grave => 2
  | .muyGrave => 3

/-- Infracciones vigentes del Art. 78. La letra i) de las leves, sobre competencia desleal, no se
incluye: el texto del R.O.-7S. 333 la reproduce, pero la ley de 2025 ya la había derogado (I-3001). -/
inductive Infraccion where
  /-- 1.c "No haber cumplido con las medidas correctivas dispuestas en virtud de los artículos 73 y
  siguientes de esta Ley." -/
  | incumplirMedidasCorrectivas
  /-- 1.d "Incumplir o contravenir lo establecido en una resolución de la Superintendencia de
  Competencia Económica." -/
  | incumplirResolucion
  /-- 1.e Funcionarios que admiten o conceden recursos que restringen la competencia. -/
  | concederRecursosAnticompetitivos
  /-- 1.f "No haberse sometido a una inspección ordenada de acuerdo con lo establecido en esta
  Ley." -/
  | noSometerseAInspeccion
  /-- 1.g Denuncia falsa con datos o documentos falsos. -/
  | denunciaFalsa
  /-- 1.h "La obstrucción por cualquier medio de la labor de inspección". -/
  | obstruirInspeccion
  /-- 2.a Colusión entre quienes no son competidores. -/
  | colusionEntreNoCompetidores
  /-- 2.b "El abuso de poder de mercado tipificado en el artículo 9 que no tenga la consideración de
  muy grave." -/
  | abuso
  /-- 2.d Ejecutar una concentración sin notificación o sin autorización. -/
  | ejecutarConcentracion
  /-- 2.e "La utilización infundada, deliberada y reincidente de incidentes legales o judiciales, o
  recursos administrativos". -/
  | incidentesInfundados
  /-- 2.f Incumplir medidas correctivas en casos de abuso o de acuerdos restrictivos. -/
  | incumplirMedidasPorAbusoOColusion
  /-- 2.g "No haber cumplido con los compromisos adquiridos de conformidad con esta Ley." -/
  | incumplirCompromisos
  /-- 2.h Suministrar "información engañosa o falsa." -/
  | informacionFalsa
  /-- 3.a Colusión entre competidores, reales o potenciales. -/
  | colusionEntreCompetidores
  /-- 3.b Abuso con efectos altamente nocivos, cuota próxima al monopolio o derechos especiales. -/
  | abusoAgravado
  /-- 3.c Actos del operador resultante de una concentración no notificada o no autorizada. -/
  | actosDelOperadorResultante
  /-- 3.d Incumplir una resolución sobre abuso, conductas anticompetitivas o concentraciones. -/
  | incumplirResolucionSobreCompetencia
  deriving DecidableEq, Repr

/-- Las diecisiete infracciones vigentes. -/
def Infraccion.todas : List Infraccion :=
  [.incumplirMedidasCorrectivas, .incumplirResolucion, .concederRecursosAnticompetitivos,
    .noSometerseAInspeccion, .denunciaFalsa, .obstruirInspeccion, .colusionEntreNoCompetidores,
    .abuso, .ejecutarConcentracion, .incidentesInfundados, .incumplirMedidasPorAbusoOColusion,
    .incumplirCompromisos, .informacionFalsa, .colusionEntreCompetidores, .abusoAgravado,
    .actosDelOperadorResultante, .incumplirResolucionSobreCompetencia]

/-- La lista no olvida ninguna. -/
theorem todas_completa (i : Infraccion) : i ∈ Infraccion.todas := by
  cases i <;> decide

/-- Numeral y letra del Art. 78 en que está cada infracción. -/
def Infraccion.lugar : Infraccion → Nat × Char
  | .incumplirMedidasCorrectivas => (1, 'c')
  | .incumplirResolucion => (1, 'd')
  | .concederRecursosAnticompetitivos => (1, 'e')
  | .noSometerseAInspeccion => (1, 'f')
  | .denunciaFalsa => (1, 'g')
  | .obstruirInspeccion => (1, 'h')
  | .colusionEntreNoCompetidores => (2, 'a')
  | .abuso => (2, 'b')
  | .ejecutarConcentracion => (2, 'd')
  | .incidentesInfundados => (2, 'e')
  | .incumplirMedidasPorAbusoOColusion => (2, 'f')
  | .incumplirCompromisos => (2, 'g')
  | .informacionFalsa => (2, 'h')
  | .colusionEntreCompetidores => (3, 'a')
  | .abusoAgravado => (3, 'b')
  | .actosDelOperadorResultante => (3, 'c')
  | .incumplirResolucionSobreCompetencia => (3, 'd')

/-- La clase la da el numeral: 1, leves; 2, graves; 3, muy graves. -/
def Infraccion.gravedad (i : Infraccion) : Gravedad :=
  match i.lugar.1 with
  | 1 => .leve
  | 2 => .grave
  | _ => .muyGrave

/-- Quedan seis leves, siete graves y cuatro muy graves. -/
theorem cuenta_por_clase :
    (Infraccion.todas.filter (·.gravedad == .leve)).length = 6 ∧
      (Infraccion.todas.filter (·.gravedad == .grave)).length = 7 ∧
      (Infraccion.todas.filter (·.gravedad == .muyGrave)).length = 4 := by decide

/-- Art. 78, numerales 2.a y 3.a: la colusión es grave "entre empresas u operadores económicos que
no sean competidores entre sí, reales o potenciales", y muy grave entre "operadores económicos
competidores entre sí, reales o potenciales." Las prácticas horizontales del Art. 11 son las que se
dan entre competidores. -/
def infraccionDeColusion : Practica → Infraccion
  | .horizontal _ => .colusionEntreCompetidores
  | .vertical _ => .colusionEntreNoCompetidores

/-- Toda práctica prohibida por su objeto es una infracción muy grave. Lo contrario no vale: una
horizontal que se analiza por su efecto también lo es. -/
theorem por_objeto_es_muy_grave (p : Practica) (h : prohibidaPorObjeto p = true) :
    (infraccionDeColusion p).gravedad = .muyGrave := by
  cases p with
  | horizontal q => rfl
  | vertical q => rw [vertical_siempre_por_efecto] at h; cases h

example : (infraccionDeColusion (.horizontal .calidad)).gravedad = .muyGrave ∧
    prohibidaPorObjeto (.horizontal .calidad) = false := by decide

/-- Art. 78, numeral 3.b: el abuso es muy grave cuando "produzca efectos altamente nocivos para el
mercado y los consumidores o que tengan una cuota de mercado próxima al monopolio o disfrute de
derechos especiales o exclusivos." Basta una de las tres. -/
def infraccionDeAbuso (efectosAltamenteNocivos cuotaProximaAlMonopolio derechosEspeciales : Bool) :
    Infraccion :=
  if efectosAltamenteNocivos || cuotaProximaAlMonopolio || derechosEspeciales then .abusoAgravado
  else .abuso

/-- Art. 78, numerales 1.d y 3.d: incumplir una resolución es leve, y es muy grave cuando la
resolución es "en materia de abuso de poder de mercado, conductas anticompetitivas y de control de
concentraciones." La más específica se prefiere (I-3022). -/
def infraccionPorDesacato (materiaDeCompetencia : Bool) : Infraccion :=
  if materiaDeCompetencia then .incumplirResolucionSobreCompetencia else .incumplirResolucion

/-- Art. 78, numerales 1.c y 2.f: incumplir una medida correctiva es leve, y es grave "tratándose de
abuso de poder de mercado o acuerdos y prácticas restrictivas." -/
def infraccionPorIncumplirMedida (porAbusoOColusion : Bool) : Infraccion :=
  if porAbusoOColusion then .incumplirMedidasPorAbusoOColusion else .incumplirMedidasCorrectivas

/-- La misma desobediencia salta de leve a muy grave si es de una resolución y a grave si es de una
medida correctiva. -/
example : (infraccionPorDesacato false).gravedad = .leve ∧
    (infraccionPorDesacato true).gravedad = .muyGrave ∧
    (infraccionPorIncumplirMedida true).gravedad = .grave := by decide

/-- Art. 78, numeral 2.d: es infracción grave "La ejecución de una operación de concentración sujeta
a control, antes de haber sido notificada a la Superintendencia de Competencia Económica; o antes de
que haya sido autorizada de conformidad con lo previsto en esta Ley." -/
def infraccionPorEjecutar (t : Tramite) (notificada autorizada : Bool) : Option Infraccion :=
  if ejecucionIrregular t true notificada autorizada then some .ejecutarConcentracion else none

/-- Quien espera el silencio administrativo no comete la infracción: la autorización tácita vale como
expresa. Quien ejecuta un acuerdo que no necesitaba autorización, tampoco. -/
example : infraccionPorEjecutar .autorizacionPrevia true true = none ∧
    infraccionPorEjecutar .notificacionInformativa false false = none ∧
    infraccionPorEjecutar .autorizacionPrevia true false = some .ejecutarConcentracion := by decide

/-! ## Art. 64.1: procedimiento -/

/-- Procedimiento con que se tramita una infracción. -/
inductive Procedimiento where
  /-- El de investigación y sanción de esta ley (Arts. 53 a 61). -/
  | deLaLORCPM
  /-- El sancionador del Código Orgánico Administrativo. -/
  | delCOA
  deriving DecidableEq, Repr

/-- Art. 64.1: letras que "se considerarán como infracciones administrativas no derivadas de
conductas anticompetitivas": "numeral 1, literales a), c), d), f), h); numeral 2, literales f), g),
h); numeral 3, literal d) del artículo 78". -/
def letrasDelCOA : List (Nat × Char) :=
  [(1, 'a'), (1, 'c'), (1, 'd'), (1, 'f'), (1, 'h'), (2, 'f'), (2, 'g'), (2, 'h'), (3, 'd')]

/-- Art. 64.1: esas infracciones "serán tramitadas conforme el procedimiento administrativo
sancionador previsto en el Código Orgánico Administrativo." La lista se lee como cerrada, salvo la
falta de información que el mismo artículo agrega (I-3023). -/
def procedimientoDe (i : Infraccion) : Procedimiento :=
  if letrasDelCOA.contains i.lugar then .delCOA else .deLaLORCPM

/-- Art. 64.1: también es infracción no derivada de una conducta anticompetitiva "la no suministración
de información o la entrega de información incompleta o incorrecta a la Superintendencia de
Competencia Económica." El Art. 79 la sanciona sin darle letra en el Art. 78. -/
def procedimientoPorFaltaDeInformacion : Procedimiento := .delCOA

/-- La letra a) del numeral 1 ya no existe: de las nueve que nombra el artículo quedan ocho. -/
theorem una_letra_sin_infraccion :
    letrasDelCOA.length = 9 ∧
      (Infraccion.todas.filter (procedimientoDe · == .delCOA)).length = 8 ∧
      (Infraccion.todas.all (·.lugar != (1, 'a'))) = true := by decide

/-- La colusión y el abuso siguen siempre el procedimiento de esta ley. -/
theorem colusion_y_abuso_por_la_LORCPM (p : Practica) (a b c : Bool) :
    procedimientoDe (infraccionDeColusion p) = .deLaLORCPM ∧
      procedimientoDe (infraccionDeAbuso a b c) = .deLaLORCPM := by
  constructor
  · cases p <;> rfl
  · cases a <;> cases b <;> cases c <;> decide

/-- Ejecutar una concentración sin permiso no está en la lista del Art. 64.1, aunque tampoco es un
abuso ni un acuerdo. -/
example : procedimientoDe .ejecutarConcentracion = .deLaLORCPM := by decide

/-! ## Art. 81: una letra equivocada -/

/-- Art. 81, literal d: agrava "La falta de colaboración u obstrucción de la labor inspectora, sin
perjuicio de la posible consideración como infracción independiente, según lo previsto en el
artículo 78 numeral 1, literal g." La letra g) es la denuncia falsa; la obstrucción está en la h)
(I-3024). -/
theorem agravante_remite_a_otra_letra :
    Infraccion.denunciaFalsa.lugar = (1, 'g') ∧ Infraccion.obstruirInspeccion.lugar = (1, 'h') :=
  ⟨rfl, rfl⟩

/-! ## Art. 77: quién responde -/

/-- Art. 77: la actuación de un operador "es también imputable a los operadores o personas que la
controlan, excepto cuando su comportamiento económico no venga determinado por alguna de ellas." -/
def respondeQuienControla (controla determinaElComportamiento : Bool) : Bool :=
  controla && determinaElComportamiento

/-- El Art. 2 pide además que se demuestre que actúan como una sola entidad: lo imputable por el
Art. 2 lo es también por el Art. 77. -/
theorem imputable_por_art2_lo_es_por_art77 (c d u : Bool) (h : imputableAlControlador c d u = true) :
    respondeQuienControla c d = true := by
  cases c <;> cases d <;> cases u <;> simp_all [imputableAlControlador, respondeQuienControla]

/-- Un miembro de una asociación multada que no puede pagar. -/
structure Miembro where
  /-- Sus representantes son miembros de los órganos de gobierno de la asociación. -/
  enElGobierno : Bool
  /-- Opera en el mercado en que se produjo la infracción. -/
  operaEnElMercado : Bool
  /-- Demostró que no aplicó la decisión de la asociación. -/
  noLaAplico : Bool
  ignorabaSuExistencia : Bool
  /-- Se distanció activamente antes de que se iniciara la investigación. -/
  seDistancioATiempo : Bool
  deriving DecidableEq, Repr

/-- Art. 77: no se exige el pago a las empresas "que demuestren que no han aplicado la decisión o
recomendación de la asociación constitutiva de infracción y que o bien ignoraban su existencia o se
distanciaron activamente de ella antes de que se iniciase la investigación del caso." -/
def liberadoDelPago (m : Miembro) : Bool :=
  m.noLaAplico && (m.ignorabaSuExistencia || m.seDistancioATiempo)

/-- Art. 77: si no se aportan las contribuciones, "se podrá exigir el pago de la multa a cualquiera de
los operadores económicos cuyos representantes sean miembros de los órganos de gobierno de la
asociación". Requerido ese pago, el saldo se puede exigir "a cualquier miembro de la asociación que
operase en el mercado en que se hubiese producido la infracción cuando ello sea necesario para
garantizar el pago íntegro de la multa." -/
def sePuedeCobrarA (m : Miembro) (asociacionInsolvente contribucionesAportadas yaSeRequirioAlGobierno
    haySaldo : Bool) : Bool :=
  asociacionInsolvente && !contribucionesAportadas && !liberadoDelPago m &&
    (m.enElGobierno || (m.operaEnElMercado && yaSeRequirioAlGobierno && haySaldo))

/-- No aplicar la decisión no basta para librarse: hay que haberla ignorado o haberse apartado. -/
example :
    sePuedeCobrarA ⟨true, true, true, false, false⟩ true false false true = true ∧
      sePuedeCobrarA ⟨true, true, true, false, true⟩ true false false true = false ∧
      sePuedeCobrarA ⟨false, true, false, false, false⟩ true false false true = false ∧
      sePuedeCobrarA ⟨false, true, false, false, false⟩ true false true true = true := by decide

end LeyesEcuador.PoderDeMercado
