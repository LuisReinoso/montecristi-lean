import LeyesEcuador.Basico
import LeyesEcuador.CodigoCivil.Plazos
import LeyesEcuador.Constitucion.Asamblea

/-!
# Junta, directorios y autoridades (Código Orgánico Monetario y Financiero, Arts. 13, 14, 15, 22, 25.1, 50, 68, 83, 86, 88 y 409)

Autor: Daniel Sánchez

La Junta de Política y Regulación Financiera y Monetaria tiene cinco miembros
de período fijo, se instala con tres y resuelve con tres votos afirmativos.
Aquí quedan su conformación, los requisitos con número (años, meses,
porcentajes), las causales de remoción por inasistencia, el período del
Gerente General del Banco Central, el directorio de la Corporación del Seguro
de Depósitos (COSEDE), los requisitos del Superintendente de Bancos y el
directorio de las entidades financieras privadas.

El texto de los Arts. 13 a 25.1 es el que sustituyó la ley reformatoria del
R.O.-S. 142, 13-X-2025 (sexto suplemento).
-/

namespace LeyesEcuador.CodigoMonetario

open Constitucion

/-! ## Art. 13: conformación de la Junta -/

/-- Art. 13: "La Junta de Política y Regulación Financiera y Monetaria estará
conformada por cinco miembros que ejercerán sus funciones a tiempo completo". -/
def miembrosJunta : Nat := 5

/-- Art. 13: los miembros "durarán en su cargo un período de cuatro años". En
meses, para contar el tiempo que le queda a un reemplazo. -/
def mesesPeriodoJunta : Nat := 4 * 12

/-- Art. 13: "Los miembros podrán ser reelegidos por una sola vez." Número de
períodos que una persona puede ejercer. -/
def periodosMaximosJunta : Nat := 2

/-- Art. 13: "La Asamblea Nacional en un término no mayor a quince días a
partir de la recepción del listado de candidatos, deberá pronunciarse. Si no
lo hiciere dentro de ese término se entenderán designadas las personas
propuestas por el Presidente de la República." `diasHabiles` cuenta los días
del término desde la recepción del listado (I-1401). -/
def designacionTacita (diasHabiles : Nat) (asambleaSePronuncio : Bool) : Bool :=
  !asambleaSePronuncio && decide (15 < diasHabiles)

/-- Dentro de los quince días no hay designación tácita, aunque la Asamblea no
haya decidido. -/
theorem sin_designacion_tacita_en_termino {d : Nat} (h : d ≤ 15) (p : Bool) :
    designacionTacita d p = false := by
  simp only [designacionTacita, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Si la Asamblea se pronunció, nunca hay designación tácita. -/
theorem pronunciarse_evita_designacion_tacita (d : Nat) :
    designacionTacita d true = false := rfl

example : designacionTacita 16 false = true := by decide

/-- Art. 13: "En caso de renuncia, deberán permanecer en el cargo por el plazo
de un mes o hasta que sean legalmente reemplazados, lo que ocurra primero."
El mes se cuenta de fecha a fecha, con el Art. 33 del Código Civil (I-1402). -/
def sigueTrasRenuncia (renuncia hoy : CodigoCivil.Fecha) (reemplazado : Bool) : Bool :=
  !reemplazado && decide (hoy.ordinal ≤ (CodigoCivil.finPlazoMeses renuncia 1).ordinal)

/-- Pasado el día en que vence el mes, nadie sigue por haber renunciado. -/
theorem renuncia_maximo_un_mes {r h : CodigoCivil.Fecha}
    (v : (CodigoCivil.finPlazoMeses r 1).ordinal < h.ordinal) (b : Bool) :
    sigueTrasRenuncia r h b = false := by
  simp only [sigueTrasRenuncia, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Quien renuncia el 15 de enero sigue hasta el 15 de febrero: treinta y un
días, no treinta. -/
example : sigueTrasRenuncia ⟨2026, 1, 15⟩ ⟨2026, 2, 15⟩ false = true := by decide
example : sigueTrasRenuncia ⟨2026, 1, 15⟩ ⟨2026, 2, 16⟩ false = false := by decide

/-- Si el reemplazo llega antes, el renunciante deja el cargo. -/
example : sigueTrasRenuncia ⟨2026, 1, 15⟩ ⟨2026, 1, 20⟩ true = false := by decide

/-- Art. 13: "Los nuevos miembros durarán en sus funciones el tiempo que resta
para completar el período del miembro a quien reemplaza." Meses de funciones
del reemplazo, según los meses que ya corrieron del período. -/
def mesesDelReemplazo (mesesTranscurridos : Nat) : Nat :=
  mesesPeriodoJunta - mesesTranscurridos

/-- El reemplazo y el miembro reemplazado completan juntos un solo período de
cuatro años. -/
theorem reemplazo_completa_el_periodo {m : Nat} (h : m ≤ mesesPeriodoJunta) :
    m + mesesDelReemplazo m = mesesPeriodoJunta := by
  simp only [mesesDelReemplazo]
  omega

/-- Art. 13: la Junta elige a su Presidente y a un Presidente subrogante "para
un periodo de dos años, pudiendo ser reelegidos". En meses. -/
def mesesPeriodoPresidenteJunta : Nat := 2 * 12

/-- Dos períodos de presidencia caben en un período de miembro. -/
theorem dos_presidencias_por_periodo : 2 * mesesPeriodoPresidenteJunta = mesesPeriodoJunta :=
  rfl

/-! ## Art. 14: requisitos con número -/

/-- Art. 14, numeral 3: "Tener experiencia profesional de por lo menos diez
años en funciones de dirección o administración en el ámbito monetario y/o
financiero". "Hasta cuatro años de los diez exigidos de la experiencia
profesional solicitada pueden acreditarse con el ejercicio de la cátedra
universitaria en materias afines". `aniosCatedra` son los años de cátedra en
que no hubo a la vez dirección o administración: un año cuenta una sola vez
(I-1404). -/
def experienciaJuntaSuficiente (aniosDireccion aniosCatedra : Nat) : Bool :=
  decide (10 ≤ aniosDireccion + min aniosCatedra 4)

/-- Por mucha cátedra que haya, se necesitan seis años de dirección o
administración. -/
theorem seis_anios_de_direccion {d c : Nat}
    (h : experienciaJuntaSuficiente d c = true) : 6 ≤ d := by
  simp only [experienciaJuntaSuficiente, decide_eq_true_eq] at h
  omega

example : experienciaJuntaSuficiente 6 20 = true := by decide
example : experienciaJuntaSuficiente 5 20 = false := by decide
example : experienciaJuntaSuficiente 10 0 = true := by decide

/-- Art. 14, numeral 4: "No estar afiliado a movimiento o partido político
alguno en los últimos doce meses". `none` si nunca estuvo afiliado; si no,
los meses desde la desafiliación. -/
def sinAfiliacionReciente : Option Nat → Bool
  | none => true
  | some meses => decide (12 ≤ meses)

/-- Art. 14, numeral 6: no haber sido propietario "en un porcentaje igual o
mayor al 6% o un monto nominal equivalente a 25 salarios básicos unificados del
capital suscrito y pagado". Se mide la mayor tenencia de los cinco años
anteriores en una entidad, el capital de esa entidad y el salario básico
(I-1403). -/
def tenenciaImpide (tenencia capital salarioBasico : Centavos) : Bool :=
  decide (capital * 6 ≤ tenencia * 100) || decide (25 * salarioBasico ≤ tenencia)

/-- Con el salario básico de 2026 (US$ 482), una tenencia de US$ 12.050 impide
la designación aunque sea una parte mínima del capital. -/
example : tenenciaImpide (usd 12050) (usd 100000000) (usd 482) = true := by decide

/-- Un 5 % de un capital pequeño no impide. -/
example : tenenciaImpide (usd 5000) (usd 100000) (usd 482) = false := by decide

/-- Art. 14, numeral 7: no haber sido, "en los veinticuatro meses anteriores a
la designación, miembro del directorio" ni representante legal de una entidad
financiera privada o popular y solidaria. -/
def sinCargoFinancieroReciente : Option Nat → Bool
  | none => true
  | some meses => decide (24 ≤ meses)

/-- Art. 14, numeral 13: la declaración juramentada incluye la "declaración de
no adeudar más de dos pensiones alimenticias". Comprueba solo el contenido de esa
declaración. El numeral 11 pide además "No encontrarse en mora del pago" de pensiones
alimenticias, y el modelo recibe ese hecho ya calificado (I-1462). -/
def pensionesEnRegla (pensionesAdeudadas : Nat) : Bool := decide (pensionesAdeudadas ≤ 2)

/-- Los requisitos con número del Art. 14 (numerales 3, 4, 6, 7 y 13). Los
demás son hechos que el modelo recibe ya calificados. -/
structure CandidatoJunta where
  aniosDireccion : Nat
  aniosCatedra : Nat
  mesesDesdeAfiliacion : Option Nat
  mayorTenencia : Centavos
  capitalDeEsaEntidad : Centavos
  mesesDesdeCargoFinanciero : Option Nat
  pensionesAdeudadas : Nat
  deriving Repr

/-- Cumple los requisitos con número del Art. 14. -/
def cumpleRequisitosNumericosJunta (c : CandidatoJunta) (salarioBasico : Centavos) : Bool :=
  experienciaJuntaSuficiente c.aniosDireccion c.aniosCatedra &&
    sinAfiliacionReciente c.mesesDesdeAfiliacion &&
    !tenenciaImpide c.mayorTenencia c.capitalDeEsaEntidad salarioBasico &&
    sinCargoFinancieroReciente c.mesesDesdeCargoFinanciero &&
    pensionesEnRegla c.pensionesAdeudadas

/-- Un economista con doce años en un organismo de control, nunca afiliado y
sin acciones, cumple. -/
example :
    cumpleRequisitosNumericosJunta
      { aniosDireccion := 12, aniosCatedra := 0, mesesDesdeAfiliacion := none,
        mayorTenencia := 0, capitalDeEsaEntidad := usd 50000000,
        mesesDesdeCargoFinanciero := none, pensionesAdeudadas := 0 }
      (usd 482) = true := by decide

/-- Quien dejó el directorio de un banco hace un año no cumple. -/
example :
    cumpleRequisitosNumericosJunta
      { aniosDireccion := 12, aniosCatedra := 0, mesesDesdeAfiliacion := none,
        mayorTenencia := 0, capitalDeEsaEntidad := usd 50000000,
        mesesDesdeCargoFinanciero := some 12, pensionesAdeudadas := 0 }
      (usd 482) = false := by decide

/-! ## Art. 15: remoción -/

/-- Art. 15: "La Asamblea Nacional a petición del Presidente de la República
o, a solicitud de una tercera parte de sus miembros, podrá solicitar la
remoción de uno o varios de los miembros". -/
def puedeSolicitarRemocion (pidePresidente : Bool) (firmantes miembrosAsamblea : Nat) : Bool :=
  pidePresidente || alMenos 1 3 firmantes miembrosAsamblea

/-- Sin pedido del Presidente, la tercera parte es la misma que pide el juicio
político en la Constitución (Art. 129). -/
theorem remocion_como_juicio_politico (f m : Nat) :
    puedeSolicitarRemocion false f m = puedeSolicitarJuicio f m := rfl

/-- Con 151 asambleístas bastan 51 firmas; 50 no. -/
example : puedeSolicitarRemocion false 51 151 = true := by decide
example : puedeSolicitarRemocion false 50 151 = false := by decide

/-- Art. 15, numeral 3: "No asistir sin justificación alguna a tres sesiones
consecutivas o a cinco sesiones dentro del mismo ejercicio económico". -/
def causalInasistencia (faltasConsecutivas faltasEnElEjercicio : Nat) : Bool :=
  decide (3 ≤ faltasConsecutivas) || decide (5 ≤ faltasEnElEjercicio)

/-- Cuatro faltas sueltas en el año no son causal; la quinta sí. -/
example : causalInasistencia 1 4 = false := by decide
example : causalInasistencia 1 5 = true := by decide

/-- Más faltas nunca quitan la causal. -/
theorem inasistencia_monotona {c c' a a' : Nat} (hc : c ≤ c') (ha : a ≤ a')
    (h : causalInasistencia c a = true) : causalInasistencia c' a' = true := by
  simp only [causalInasistencia, Bool.or_eq_true, decide_eq_true_eq] at *
  omega

/-! ## Art. 22: funcionamiento de la Junta -/

/-- Art. 22: "El quórum requerido para la instalación de la Junta es de tres
de los cinco miembros." -/
def juntaInstalada (presentes : Nat) : Bool := decide (3 ≤ presentes)

/-- Art. 22: "Las resoluciones de la Junta de Política y Regulación Financiera
y Monetaria se tomarán con el voto afirmativo de al menos tres de sus
miembros". -/
def resolucionJunta (votosAfirmativos : Nat) : Bool := decide (3 ≤ votosAfirmativos)

/-- Art. 22: "Los votos de los miembros de la Junta de Política y Regulación
Financiera y Monetaria se expresarán en forma afirmativa o negativa y no se
permite la abstención." El tipo no tiene abstención. -/
inductive VotoJunta where
  | afirmativo
  | negativo
  deriving Repr, DecidableEq

/-- Votos afirmativos de una votación. -/
def afirmativos (votos : List VotoJunta) : Nat :=
  (votos.filter (· = .afirmativo)).length

/-- Tres votos afirmativos son la mayoría absoluta de los cinco miembros: la
regla del Art. 22 es la misma que `mayoriaAbsoluta` de la Constitución. -/
theorem resolucion_es_mayoria_absoluta (v : Nat) :
    resolucionJunta v = mayoriaAbsoluta v miembrosJunta := by
  apply Bool.eq_iff_iff.mpr
  show decide (3 ≤ v) = true ↔ decide (5 < v * 2) = true
  simp only [decide_eq_true_eq]
  omega

/-- Toda resolución aprobada viene de una sesión instalada: quien vota está
presente. -/
theorem resolucion_supone_quorum (votos : List VotoJunta)
    (h : resolucionJunta (afirmativos votos) = true) : juntaInstalada votos.length = true := by
  have h' : 3 ≤ afirmativos votos := of_decide_eq_true h
  exact decide_eq_true (Nat.le_trans h' (List.length_filter_le _ _))

/-- Tres a favor y dos en contra aprueban; dos a favor no. -/
example : resolucionJunta (afirmativos [.afirmativo, .afirmativo, .afirmativo, .negativo,
    .negativo]) = true := by decide

example : resolucionJunta (afirmativos [.afirmativo, .afirmativo, .negativo]) = false := by
  decide

/-- Art. 22: la Junta se reúne de manera extraordinaria "cuando lo convoque su
Presidente, de oficio o a pedido de al menos tres de sus miembros". -/
def convocaExtraordinaria22 (deOficio : Bool) (miembrosQuePiden : Nat) : Bool :=
  deOficio || decide (3 ≤ miembrosQuePiden)

/-- Art. 25.1, numeral 2: el Presidente convoca a la Junta "por iniciativa
propia o a solicitud de tres o más de sus miembros o del Gerente General del
Banco Central". -/
def convocaJunta251 (deOficio : Bool) (miembrosQuePiden : Nat) (pideGerente : Bool) : Bool :=
  deOficio || decide (3 ≤ miembrosQuePiden) || pideGerente

/-- El Art. 25.1 suma al Gerente General: todo pedido válido según el Art. 22
lo es según el Art. 25.1. -/
theorem convocatoria_22_en_25_1 (o : Bool) (m : Nat) (g : Bool) :
    convocaExtraordinaria22 o m = true → convocaJunta251 o m g = true := by
  cases o <;> cases g <;> simp [convocaExtraordinaria22, convocaJunta251]

/-! ## Art. 50: Gerente General del Banco Central -/

/-- Art. 50: "El Gerente General será designado por la Junta de Política y
Regulación Monetaria a propuesta de su Presidente para un período de cuatro
años renovables una sola vez." Años máximos en el cargo. -/
def aniosMaximosGerenteBCE : Nat := 4 * 2

/-- El Gerente General tiene el mismo período y el mismo límite de
reelección que los miembros de la Junta. -/
theorem gerente_como_miembro : aniosMaximosGerenteBCE * 12 = periodosMaximosJunta * mesesPeriodoJunta :=
  rfl

/-- Art. 50: el Gerente General "deberá cumplir los mismos requisitos que para
miembros de la Junta de Política y Regulación Monetaria". -/
def cumpleRequisitosNumericosGerenteBCE : CandidatoJunta → Centavos → Bool :=
  cumpleRequisitosNumericosJunta

/-! ## Art. 68: Superintendente de Bancos -/

/-- Art. 68, numeral 3: "Experiencia profesional de por lo menos diez años en
áreas relacionadas". -/
def experienciaSuperintendenteSuficiente (anios : Nat) : Bool := decide (10 ≤ anios)

/-! ## Arts. 83, 86 y 88: directorio y Gerente General de la COSEDE -/

/-- Art. 83: la Corporación de Seguro de Depósitos, Fondo de Liquidez y Fondo de
Seguros Privados "tendrá un directorio integrado por tres miembros plenos". -/
def miembrosDirectorioCOSEDE : Nat := 3

/-- Art. 86: "El quórum requerido para la instalación del directorio es con la
totalidad sus miembros." Los delegados que se suman para el Fondo de Liquidez
no cuentan (I-1406). -/
def directorioCOSEDEInstalado (presentes : Nat) : Bool :=
  decide (presentes = miembrosDirectorioCOSEDE)

/-- Art. 86: "Las decisiones del directorio se tomarán por mayoría simple." Sin
abstención, es más votos afirmativos que negativos (I-1405). -/
def decisionCOSEDE (afirmativos negativos : Nat) : Bool :=
  directorioCOSEDEInstalado (afirmativos + negativos) && decide (negativos < afirmativos)

/-- Con el directorio completo, dos votos deciden y uno no. -/
theorem cosede_dos_de_tres : decisionCOSEDE 2 1 = true ∧ decisionCOSEDE 1 2 = false := by
  decide

/-- Una decisión del directorio de la COSEDE siempre es mayoría absoluta de sus
tres miembros. -/
theorem cosede_mayoria_absoluta {a n : Nat} (h : decisionCOSEDE a n = true) :
    mayoriaAbsoluta a miembrosDirectorioCOSEDE = true := by
  simp only [decisionCOSEDE, directorioCOSEDEInstalado, Bool.and_eq_true] at h
  have e : a + n = 3 := of_decide_eq_true h.1
  have l : n < a := of_decide_eq_true h.2
  show decide (3 < a * 2) = true
  exact decide_eq_true (by omega)

/-- Art. 88, numeral 3: el Gerente General de la COSEDE necesita "Experiencia
profesional en áreas relacionadas de por lo menos cinco años". -/
def experienciaGerenteCOSEDESuficiente (anios : Nat) : Bool := decide (5 ≤ anios)

/-- Quien tiene la experiencia del Superintendente de Bancos tiene la del
Gerente de la COSEDE. -/
theorem superintendente_alcanza_cosede {a : Nat}
    (h : experienciaSuperintendenteSuficiente a = true) :
    experienciaGerenteCOSEDESuficiente a = true := by
  simp only [experienciaSuperintendenteSuficiente, experienciaGerenteCOSEDESuficiente,
    decide_eq_true_eq] at *
  omega

/-! ## Art. 409: directorio de las entidades financieras privadas -/

/-- Art. 409: "Cada una de las entidades financieras privadas tendrá un
directorio, conformado por un número impar de miembros, con un mínimo de cinco
y un máximo de quince directores principales". -/
def directorioPrivadoValido (principales : Nat) : Bool :=
  decide (principales % 2 = 1) && decide (5 ≤ principales) && decide (principales ≤ 15)

/-- Solo hay seis tamaños posibles: 5, 7, 9, 11, 13 y 15. -/
theorem tamanios_de_directorio :
    (List.range 20).filter directorioPrivadoValido = [5, 7, 9, 11, 13, 15] := by decide

/-- Art. 409: los directores son "elegidos por un período de hasta dos años por
la junta general de accionistas, pudiendo ser reelegidos indefinidamente".
Período en meses. -/
def periodoDirectorValido (meses : Nat) : Bool := decide (0 < meses) && decide (meses ≤ 24)

/-- Art. 409: "La entidad financiera privada notificará al organismo de
control la designación de directores, representantes legales y auditores
interno y externo, dentro del plazo de ocho días de su designación." -/
def notificacionDesignacionATiempo (diasDesdeLaDesignacion : Nat) : Bool :=
  decide (diasDesdeLaDesignacion ≤ 8)

end LeyesEcuador.CodigoMonetario
