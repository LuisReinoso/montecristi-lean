import LeyesEcuador.COOTAD.CootadAutoridades
import LeyesEcuador.COOTAD.SesionesGAD

/-!
# Ejecutivos y órganos legislativos según la reforma de 2026 (COOTAD, Arts. 33, 39.1, 50, 52, 52.1, 57, 58, 60, 62.1, 70, 71.1, 87, 88, 90, 92.1, 316, 317, 327 y 333)

Autor: Daniel Sánchez

Cuánto puede durar la ausencia temporal de un ejecutivo, cuándo su voto decide,
qué contratos necesitan autorización, cómo se elige la vicepresidencia de una
junta parroquial, qué sesiones son públicas y la causal de remoción por obras
paralizadas. Son artículos que cambió la Ley Orgánica Reformatoria al COOTAD
(R.O.-3S. 425, 9-XII-2026). Las citas de lo reformado se comparan con la
transcripción de esa edición (`data/reformas/cootad.txt`); las demás, con el
consolidado de Lexis.
-/

namespace LeyesEcuador.COOTAD

open Constitucion

/-! ## Arts. 39.1, 52.1, 62.1, 71.1 y 92.1: ausencia de más de noventa días -/

/-- Un tramo de la ausencia temporal de un ejecutivo. -/
inductive Tramo where
  /-- Días seguidos sin ir. -/
  | ausente (dias : Nat)
  /-- Actuó por medios telemáticos; `medidaDeProteccion` dice si es por una
  medida de protección dispuesta por autoridad competente, con ejercicio efectivo
  y continuo del cargo. -/
  | actuaADistancia (medidaDeProteccion : Bool)
  /-- Volvió en persona. -/
  | regresa
  deriving DecidableEq, Repr

/-- Art. 52.1: "la realización de actuaciones mediante medios telemáticos,
electrónicos o mecanismos de comunicación a distancia no interrumpirá el cómputo
del plazo de ausencia temporal, salvo cuando la reincorporación presencial
obedezca a medidas de protección dispuestas por autoridad competente". Con la
medida, actuar a distancia vale como regresar (I-738). Días continuos de ausencia después de cada tramo. -/
def sumarTramo (acumulado : Nat) : Tramo → Nat
  | .ausente d => acumulado + d
  | .actuaADistancia medidaDeProteccion => if medidaDeProteccion then 0 else acumulado
  | .regresa => 0

/-- Si en algún momento la ausencia pasó de noventa días continuos. Lo que venga
después no la borra: ya es definitiva. -/
def superaNoventaDias : Nat → List Tramo → Bool
  | acumulado, [] => decide (90 < acumulado)
  | acumulado, t :: ts => decide (90 < acumulado) || superaNoventaDias (sumarTramo acumulado t) ts

/-- Art. 39.1: "La ausencia temporal del gobernador regional no podrá exceder de
noventa (90) días continuos. Transcurrido dicho plazo, la ausencia temporal se
convierte en ausencia definitiva por ministerio de la ley, sin necesidad de
declaratoria o resolución previa del consejo regional." Art. 52.1: "La ausencia
temporal del prefecto no podrá exceder de noventa (90) días continuos."
Art. 62.1: "La ausencia temporal del alcalde no podrá exceder de noventa (90)
días continuos." Art. 71.1: "La ausencia temporal del presidente de la junta
parroquial rural no podrá exceder de noventa (90) días continuos." Art. 92.1:
"La ausencia temporal del alcalde metropolitano no podrá exceder de noventa (90)
días continuos." -/
def ausenciaDefinitiva (tramos : List Tramo) : Bool := superaNoventaDias 0 tramos

/-- Sesionar por videollamada no detiene la cuenta, sin importar cuándo se haga. -/
theorem lo_telematico_no_cuenta (a b : List Tramo) (n : Nat) :
    superaNoventaDias n (a ++ .actuaADistancia false :: b) = superaNoventaDias n (a ++ b) := by
  induction a generalizing n with
  | nil =>
    cases b with
    | nil => simp [superaNoventaDias, sumarTramo]
    | cons t ts =>
      simp only [List.nil_append, superaNoventaDias, sumarTramo, Bool.false_eq_true, ite_false]
      rw [← Bool.or_assoc, Bool.or_self]
  | cons t ts ih => simp only [List.cons_append, superaNoventaDias, ih]

/-- Cumplidos los noventa y un días, regresar no devuelve el cargo. -/
theorem regresar_tarde_no_sirve (n : Nat) (ts : List Tramo) (h : 90 < n) :
    ausenciaDefinitiva (.ausente n :: ts) = true := by
  cases ts <;> simp [ausenciaDefinitiva, superaNoventaDias, sumarTramo, h]

example : ausenciaDefinitiva [.ausente 90] = false := by decide
example : ausenciaDefinitiva [.ausente 60, .actuaADistancia false, .ausente 31] = true := by
  decide
example : ausenciaDefinitiva [.ausente 60, .regresa, .ausente 60] = false := by decide

/-! ## Arts. 57 y 87: licencias -/

/-- Art. 57, literal s): "Conceder licencias a sus miembros, que acumulados, no
sobrepasen sesenta días." Art. 87, literal r): "Conceder licencias a los miembros
del gobierno metropolitano, que acumulados, no sobrepasen sesenta días." Es el
tope de los Arts. 34, 47 y 67. -/
def licenciaCantonalConcedible (diasYaConcedidos diasSolicitados : Nat)
    (enfermedadCatastroficaOCalamidad : Bool) : Bool :=
  licenciaConcedible diasYaConcedidos diasSolicitados enfermedadCatastroficaOCalamidad

/-- Una licencia ordinaria nunca llega a los noventa días: por sí sola no vuelve
definitiva la ausencia. -/
theorem licencia_ordinaria_no_quita_el_cargo (dias : Nat)
    (h : licenciaCantonalConcedible 0 dias false = true) :
    ausenciaDefinitiva [.ausente dias] = false := by
  simp only [licenciaCantonalConcedible, licenciaConcedible, Bool.false_or,
    decide_eq_true_eq] at h
  have h' : ¬ 90 < dias := by omega
  simp [ausenciaDefinitiva, superaNoventaDias, sumarTramo, h']

/-- La licencia por enfermedad catastrófica se puede prorrogar sin tope, pero el
límite de noventa días no la exceptúa: cien días concedidos por el concejo
terminan en ausencia definitiva. El texto no resuelve el choque; el modelo hace
prevalecer el límite nuevo (I-737). -/
example : licenciaCantonalConcedible 0 100 true = true ∧
    ausenciaDefinitiva [.ausente 100] = true := by decide

/-! ## Arts. 57 y 87: remoción y parroquias -/

/-- Art. 57, literal n): "Remover según sea el caso, con el voto conforme de las
dos terceras partes de sus integrantes, a la alcaldesa o alcalde". Art. 87,
literal m): "Decidir la remoción, con el voto conforme de las dos terceras partes
de sus integrantes, del alcalde o alcaldesa". -/
def remocionCantonal (votos integrantes : Nat) : Bool := alMenos 2 3 votos integrantes

/-- Es la misma mayoría de los gobiernos regionales y provinciales. -/
theorem remocion_igual_en_todos_los_niveles (v i : Nat) :
    remocionCantonal v i = remocionRegionalOProvincial v i := rfl

/-- Art. 57, literal v): "Crear, suprimir y fusionar parroquias urbanas y rurales,
cambiar sus nombres y determinar sus linderos en el territorio cantonal, para lo
que se requiere el voto favorable de la mayoría absoluta de sus miembros." El
mismo literal permite parroquias con menos población: ver
`RegimenDeParroquia.conservacionOPueblos`. -/
def creacionDeParroquiaAprobada (votos concejales : Nat) : Bool := mayoriaAbsoluta votos concejales

/-! ## Arts. 33, 50, 60, 70 y 90: voto dirimente -/

/-- Art. 33: el consejo regional lo integra "el gobernador o gobernadora regional
quien lo presidirá con voto dirimente". Art. 50, literal c): "El ejecutivo tendrá
voto dirimente en caso de empate en las votaciones del órgano legislativo y de
fiscalización". Art. 60, literal c): "Convocar y presidir con voz y voto
dirimente las sesiones del concejo municipal". Art. 70, literal c): "El ejecutivo
tendrá voto dirimente en caso de empate en las votaciones del órgano legislativo
y de fiscalización". Art. 90, literal c): "El ejecutivo tendrá voto dirimente en
caso de empate en las votaciones del órgano legislativo y de fiscalización". -/
def decisionDelOrgano (aFavor enContra : Nat) (votoDelEjecutivo : Bool) : Bool :=
  resuelveConDirimente aFavor enContra votoDelEjecutivo

/-- Es la regla general de votación del Art. 321. -/
theorem dirimente_igual_al_321 (s n b : Nat) (v : Bool) :
    decisionDelOrgano s n v = votacionAprobada s n b v := rfl

/-! ## Arts. 50, 60, 70 y 90: contratos que necesitan autorización -/

/-- Nivel de gobierno que firma. -/
inductive GobiernoQueFirma where
  | provincial
  | municipal
  | parroquial
  | metropolitano
  deriving DecidableEq, Repr

/-- Art. 50, literal k): "Los convenios de crédito o aquellos que comprometan el
patrimonio institucional requerirán autorización del consejo provincial, en los
montos y casos previstos en las ordenanzas provinciales que se dicten en la
materia". Art. 60, literal n): "Los convenios de crédito o aquellos que
comprometan el patrimonio institucional requerirán autorización del Concejo, en
los montos y casos previstos en las ordenanzas cantonales que se dicten en la
materia". Art. 70, literal l): "Los convenios de crédito o aquellos que
comprometan el patrimonio institucional requerirán autorización de la junta
parroquial rural". Art. 90, literal n): "Los convenios de crédito o aquellos que
comprometan el patrimonio institucional requerirán de la autorización del concejo
metropolitano, en los montos y casos previstos en las ordenanzas distritales que
se dicten en la materia".

`previstoEnOrdenanza` dice si el monto y el caso están en la ordenanza. La junta
parroquial no depende de ninguna. El empréstito se autoriza siempre. Art. 57,
literal i): "Autorizar la contratación de empréstitos destinados a financiar la
ejecución de programas y proyectos previstos en el plan cantonal de desarrollo";
los Arts. 47, 67 y 87 dan la misma atribución a los otros niveles. -/
def requiereAutorizacion (g : GobiernoQueFirma)
    (esEmprestito comprometePatrimonio previstoEnOrdenanza : Bool) : Bool :=
  esEmprestito || (comprometePatrimonio && (decide (g = .parroquial) || previstoEnOrdenanza))

/-- Un convenio que compromete el patrimonio sin ser empréstito: la junta
parroquial lo autoriza siempre; los demás órganos, solo si la ordenanza lo prevé. -/
theorem solo_la_junta_autoriza_siempre (g : GobiernoQueFirma) :
    requiereAutorizacion g false true false = true ↔ g = .parroquial := by
  cases g <;> decide

/-- Ningún ejecutivo contrata solo un empréstito. -/
theorem emprestito_siempre_se_autoriza (g : GobiernoQueFirma) (p o : Bool) :
    requiereAutorizacion g true p o = true := by
  simp [requiereAutorizacion]

/-! ## Art. 52: viceprefectura -/

/-- Art. 52: "Subrogar a la prefecta o prefecto en caso de ausencia temporal mayor
a tres días y reemplazarlo en caso de ausencia definitiva". -/
def subrogaLaViceprefectura (diasDeAusencia : Nat) (definitiva : Bool) : Bool :=
  haySubrogacion diasDeAusencia definitiva

/-- Art. 52: "Las viceprefectas o viceprefectos no podrán pronunciarse en su
calidad de consejeros o consejeras sobre la legalidad de los actos o contratos que
hayan ejecutado en ejercicio de sus funciones delegadas como ejecutivos. Las
resoluciones que el órgano legislativo adopte contraviniendo esta disposición
serán nulas". -/
def resolucionNula (trataDeSuPropioActoDelegado votoLaViceprefectura : Bool) : Bool :=
  trataDeSuPropioActoDelegado && votoLaViceprefectura

/-- Una resolución vale si reúne los votos y no es nula. -/
def resolucionValida (aFavor enContra : Nat)
    (votoDelEjecutivo trataDeSuPropioActoDelegado votoLaViceprefectura : Bool) : Bool :=
  decisionDelOrgano aFavor enContra votoDelEjecutivo
    && !resolucionNula trataDeSuPropioActoDelegado votoLaViceprefectura

/-- La nulidad no depende de que su voto fuera decisivo: basta con que haya votado,
sean cuales sean los demás votos. -/
theorem nula_aunque_sobren_votos (aFavor enContra : Nat) (v : Bool) :
    resolucionValida aFavor enContra v true true = false := by
  simp [resolucionValida, resolucionNula]

/-! ## Arts. 58 y 88: jornada de los concejales -/

/-- Art. 58, literal e): "Cumplir una jornada de trabajo de cuarenta (40) horas
semanales, de conformidad con la ley, que incluya un horario permanente de
atención ciudadana en despacho". Art. 88, literal e): "Cumplir una jornada de
trabajo de cuarenta (40) horas semanales, de conformidad con la ley, que incluya
un horario permanente de atención ciudadana en despacho". -/
def jornadaDeConcejalCumplida (horasDeLaSemana horasDeAtencionCiudadana : Nat) : Bool :=
  decide (40 ≤ horasDeLaSemana) && decide (0 < horasDeAtencionCiudadana)

example : jornadaDeConcejalCumplida 40 5 = true := by decide
example : jornadaDeConcejalCumplida 40 0 = false := by decide

/-! ## Art. 316: publicidad y sede de las sesiones -/

/-- Art. 316: las sesiones "serán públicas y se transmitirán en vivo a través de
las plataformas digitales institucionales, garantizando el acceso libre y gratuito
de la ciudadanía, excepto cuando se traten asuntos que involucren información
reservada o confidencial, o datos personales cuya divulgación se encuentre
restringida por la ley." -/
def sesionPublicaYTransmitida (informacionReservada datosPersonalesRestringidos : Bool) : Bool :=
  !informacionReservada && !datosPersonalesRestringidos

/-- Art. 316: "Los consejos y concejos podrán sesionar fuera de la sede del
respectivo gobierno autónomo descentralizado, cuando lo consideren necesario,
previa convocatoria de su máxima autoridad ejecutiva, realizada con al menos
setenta y dos horas de anticipación." -/
def sesionValidaPorSuConvocatoria (fueraDeLaSede extraordinaria : Bool) (horas : Nat) : Bool :=
  convocatoriaATiempo extraordinaria horas && (!fueraDeLaSede || decide (72 ≤ horas))

/-- Una sesión extraordinaria fuera de la sede pierde la ventaja de las
veinticuatro horas: necesita tres días, como la ordinaria. -/
theorem fuera_de_sede_no_hay_urgencia (e : Bool) (h : Nat) :
    sesionValidaPorSuConvocatoria true e h = convocatoriaATiempo false h := by
  cases e <;> simp only [sesionValidaPorSuConvocatoria, convocatoriaATiempo, Bool.not_true,
    Bool.false_or, ite_true, Bool.false_eq_true, ite_false, Bool.and_self]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

example : sesionValidaPorSuConvocatoria false true 24 = true := by decide
example : sesionValidaPorSuConvocatoria true true 24 = false := by decide

/-! ## Art. 317: vicepresidencia de la junta parroquial -/

/-- Género con que se registró la candidatura. -/
inductive Genero where
  | femenino
  | masculino
  deriving DecidableEq, Repr

/-- Un vocal electo. -/
structure Vocal where
  genero : Genero
  /-- Votos en la elección parroquial. -/
  votos : Nat
  deriving DecidableEq, Repr

/-- Art. 317: "Las juntas parroquiales rurales procederán a posesionar como
presidenta o presidente a la o el vocal más votado en el proceso electoral
respectivo." Los vocales van en orden de votación: preside el primero. -/
def presidencia : List Vocal → Option Vocal
  | [] => none
  | v :: _ => some v

/-- Art. 317: "Para esta elección serán elegibles las y los vocales del género
distinto al de la presidenta o presidente, sin que el orden de votación obtenido
en el proceso electoral constituya un requisito para su designación." -/
def elegiblesParaVicepresidencia : List Vocal → List Vocal
  | [] => []
  | p :: resto => resto.filter (fun v => v.genero ≠ p.genero)

/-- Art. 317: la vicepresidencia se elige "mediante el voto favorable de la mayoría
absoluta de los miembros de la junta parroquial rural". Si toda la junta es del
mismo género, "la vicepresidencia corresponderá a la o el vocal que le siga en el
orden de votación obtenido en el respectivo proceso electoral." `elegido` es el
vocal votado y `votos`, los que obtuvo en la junta. `none` si esa votación no da
mayoría absoluta. Eso incluye el empate: el Art. 317 manda repetir la votación y,
si el empate sigue, la vicepresidencia es de `desempate`. -/
def vicepresidencia (junta : List Vocal) (elegido : Vocal) (votos : Nat) : Option Vocal :=
  match elegiblesParaVicepresidencia junta with
  | [] => junta.tail.head?
  | elegibles =>
    if elegido ∈ elegibles ∧ mayoriaAbsoluta votos junta.length = true then some elegido else none

/-- Art. 317: "de persistir el empate, se preferirá a quien haya obtenido una mayor
votación en el proceso electoral." Se usa cuando el empate persiste tras la segunda
votación, en la que `vicepresidencia` da `none`. -/
def desempate (a b : Vocal) : Vocal := if b.votos ≤ a.votos then a else b

/-- Si alguien es elegible, la vicepresidencia nunca queda en el género de quien
preside. -/
theorem vicepresidencia_de_otro_genero (p v e : Vocal) (resto : List Vocal) (n : Nat)
    (h : elegiblesParaVicepresidencia (p :: resto) ≠ [])
    (hv : vicepresidencia (p :: resto) e n = some v) : v.genero ≠ p.genero := by
  unfold vicepresidencia at hv
  split at hv
  · contradiction
  · split at hv
    · rename_i hc
      have hm := hc.1
      cases hv
      simp only [elegiblesParaVicepresidencia, List.mem_filter, decide_eq_true_eq] at hm
      exact hm.2
    · cases hv

/-- Junta de cinco con un solo hombre, el menos votado, y presidenta mujer: con
tres votos el hombre es vicepresidente. Con la regla anterior lo era la segunda
más votada. -/
example :
    let junta : List Vocal := [⟨.femenino, 900⟩, ⟨.femenino, 800⟩, ⟨.femenino, 700⟩,
      ⟨.femenino, 600⟩, ⟨.masculino, 100⟩]
    vicepresidencia junta ⟨.masculino, 100⟩ 3 = some ⟨.masculino, 100⟩ ∧
      vicepresidencia junta ⟨.femenino, 800⟩ 5 = none := by decide

/-- Junta de un solo género: sigue el orden de votación y no hace falta votar. -/
example : vicepresidencia [⟨.masculino, 900⟩, ⟨.masculino, 800⟩, ⟨.masculino, 700⟩]
    ⟨.masculino, 700⟩ 0 = some ⟨.masculino, 800⟩ := by decide

/-! ## Art. 327: comisiones -/

/-- Art. 327: cada integrante del órgano legislativo "integrará obligatoriamente al
menos una comisión permanente". Antes el texto decía "en lo posible". `comisiones`
da, por cada integrante, cuántas comisiones permanentes integra. -/
def todosEnComision (comisiones : List Nat) : Bool := comisiones.all (1 ≤ ·)

/-- Art. 327: los integrantes de las comisiones permanentes "serán designados para
un período de dos (2) años, pudiendo ser nuevamente designados". -/
def aniosEnComision : Nat := 2

example : todosEnComision [1, 2, 1, 1, 3] = true := by decide
example : todosEnComision [1, 2, 0, 1, 3] = false := by decide

/-! ## Art. 333: remoción por obras paralizadas -/

/-- Hechos sobre una obra paralizada, suspendida o inconclusa. -/
structure ObraParalizada where
  /-- "comprometa gravemente la prestación de servicios públicos". -/
  afectaServicios : Bool
  /-- "genere un perjuicio económico comprobado". -/
  perjuicioEconomico : Bool
  /-- La autoridad tenía las competencias y condiciones jurídicas, técnicas y
  presupuestarias. -/
  teniaCondiciones : Bool
  /-- Omitió injustificadamente las medidas que correspondían. -/
  omitioMedidas : Bool
  /-- Hay relación causal directa entre la omisión y el perjuicio. -/
  relacionCausal : Bool
  /-- La paralización se justifica con informes o no es imputable. -/
  justificada : Bool
  /-- La contrató o inició una administración anterior. -/
  heredada : Bool
  deriving DecidableEq, Repr

/-- Art. 333, literal i): "Incumplir injustificadamente, por acción u omisión, las
obligaciones que le correspondan en el ámbito de sus competencias respecto de la
gestión de obras públicas paralizadas, suspendidas o inconclusas, incluidas
aquellas contratadas o iniciadas por administraciones anteriores". "Esta causal se
configurará únicamente cuando se acredite que la autoridad, contando con las
competencias y condiciones jurídicas, técnicas y presupuestarias necesarias,
omitió injustificadamente adoptar las medidas que legalmente correspondían para
atender la situación de la obra y que exista una relación causal directa entre
dicha omisión y el perjuicio producido." -/
def causalPorObraParalizada (o : ObraParalizada) : Bool :=
  (o.afectaServicios || o.perjuicioEconomico) && o.teniaCondiciones && o.omitioMedidas
    && o.relacionCausal && !o.justificada

/-- Haber heredado la obra no salva a la autoridad ni la condena. -/
theorem heredar_la_obra_no_cambia_nada (o : ObraParalizada) (b : Bool) :
    causalPorObraParalizada { o with heredada := b } = causalPorObraParalizada o := rfl

/-- Sin presupuesto o sin competencia para actuar no hay causal. -/
theorem sin_condiciones_no_hay_causal (o : ObraParalizada) (h : o.teniaCondiciones = false) :
    causalPorObraParalizada o = false := by
  simp [causalPorObraParalizada, h]

end LeyesEcuador.COOTAD
