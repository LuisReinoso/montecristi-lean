import LeyesEcuador.FuncionLegislativa.LoflMayorias
import LeyesEcuador.Constitucion.FinanzasPublicas

/-!
# La Asamblea ante la Presidencia de la República (Ley Orgánica de la Función Legislativa, Arts. 32, 34 a 43, 50 y 51)

Autor: Daniel Sánchez

Posesión, renuncia, incapacidad, abandono, ausencias y licencias de la
Presidencia, designación de la Vicepresidencia, disolución de la Asamblea y
destitución. La Constitución (Arts. 130, 145, 146, 148 y 150) fija las causas y
las mayorías; esta ley agrega los pasos y los plazos, y cierra un vacío: con
cuántos votos se acepta una renuncia.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Art. 32: posesión -/

/-- Art. 32: la Asamblea posesiona a la Presidencia el "24 de mayo del año de elección". "En el caso
de elecciones anticipadas provocadas por la aplicación de los artículos 130 o 148 de la Constitución
de la República, las autoridades se posesionarán quince días después de proclamados los
resultados." El resultado es el día del año, con enero 1 como día 1 y sin contar años bisiestos. -/
def diaDePosesion (anticipadas : Bool) (diaDeProclamacion : Nat) : Nat :=
  if anticipadas then diaDeProclamacion + 15 else diaPosesion

example : diaDePosesion false 60 = 144 ∧ diaDePosesion true 290 = 305 := by decide

/-! ## Art. 34: renuncia -/

/-- Art. 34: "La Asamblea Nacional, en un solo debate y con la mayoría absoluta de sus integrantes
aceptará la renuncia voluntaria de la Presidenta o Presidente de la República". -/
def aceptaRenuncia (debates votos miembros : Nat) : Bool :=
  debates == 1 && absolutaLofl votos miembros

/-- La ley llena un vacío de la Constitución: el Art. 145 no fija mayoría para aceptar la renuncia
(I-28), así que allí cualquier votación sirve; aquí hacen falta 77 votos de 151. -/
theorem renuncia_la_ley_fija_mayoria :
    declaracionValida .renuncia 0 151 = true ∧ aceptaRenuncia 1 76 151 = false ∧
      aceptaRenuncia 1 77 151 = true := by decide

/-! ## Arts. 35 a 37: incapacidad -/

/-- Art. 35: "La mayoría absoluta de los miembros de la Asamblea Nacional podrá solicitar la
declaratoria de incapacidad física o mental permanente e inhabilitante". -/
def solicitaIncapacidad (firmantes miembros : Nat) : Bool := absolutaLofl firmantes miembros

/-- Los plazos máximos de los Arts. 35 a 37, en días. Los del informe médico son hábiles. -/
structure PlazosIncapacidad where
  remisionAlCal : Nat
  calificacion : Nat
  pedidoDeTernas : Nat
  envioDeTernas : Nat
  convocatoriaDelPleno : Nat
  informeMedicoHabiles : Nat
  sesionDeclaratoria : Nat
  deriving Repr

/-- Art. 35: "en un plazo máximo de tres días, la remitirá al Consejo", "para que sea calificada, en
el plazo máximo de diez días". Art. 36: "en el plazo máximo de tres días" pide las ternas; las
entidades "tendrán un plazo de cinco días para remitir las mismas"; el Pleno se convoca "en un plazo
máximo de tres días luego de receptadas las ternas"; y los médicos informan "en el máximo de diez
días hábiles posteriores a su designación". Art. 37: el Pleno conoce el informe "máximo en tres días
después de ser recibido". -/
def plazosIncapacidad : PlazosIncapacidad := ⟨3, 10, 3, 5, 3, 10, 3⟩

/-- Desde la petición hasta la declaratoria corren a lo más 27 días de calendario y diez días
hábiles. -/
theorem incapacidad_en_27_dias_y_10_habiles :
    plazosIncapacidad.remisionAlCal + plazosIncapacidad.calificacion
        + plazosIncapacidad.pedidoDeTernas + plazosIncapacidad.envioDeTernas
        + plazosIncapacidad.convocatoriaDelPleno + plazosIncapacidad.sesionDeclaratoria = 27 ∧
      plazosIncapacidad.informeMedicoHabiles = 10 := by decide

/-- Art. 36: designa "con el voto favorable de la mayoría absoluta de sus miembros, a tres
profesionales médicos". -/
def designaComiteMedico (votos miembros medicos : Nat) : Bool :=
  absolutaLofl votos miembros && medicos == 3

/-- Art. 36: "No podrá integrar el comité quien haya participado como candidato a asambleísta,
Presidenta o Presidente, Vicepresidenta o Vicepresidente de la República en las dos anteriores
elecciones o quien haya sido adherente o afiliado a un partido o movimiento político, en los últimos
diez años." `aniosDesdeAfiliacion` son los años desde que dejó de serlo, si lo fue. -/
def puedeIntegrarComiteMedico (candidatoEnDosUltimasElecciones : Bool)
    (aniosDesdeAfiliacion : Option Nat) : Bool :=
  !candidatoEnDosUltimasElecciones &&
    match aniosDesdeAfiliacion with
    | none => true
    | some a => decide (10 ≤ a)

example : puedeIntegrarComiteMedico false (some 9) = false ∧
    puedeIntegrarComiteMedico false (some 10) = true ∧
    puedeIntegrarComiteMedico true none = false := by decide

/-- Art. 37: "En un solo debate y con el voto favorable de la mayoría calificada de sus integrantes
podrá declarar la incapacidad". La Presidencia "podrá solicitar ser escuchado ante el Pleno de la
Asamblea Nacional, previo a la votación": si lo pidió, tiene que haber sido escuchada. -/
def declaraIncapacidad (debates votos miembros : Nat) (pidioSerEscuchada fueEscuchada : Bool) :
    Bool :=
  debates == 1 && calificada votos miembros && (!pidioSerEscuchada || fueEscuchada)

/-- La mayoría es la del Art. 145 de la Constitución; la audiencia la agrega la ley. -/
theorem incapacidad_agrega_audiencia (v n : Nat) (h : declaracionValida .incapacidad v n = true) :
    declaraIncapacidad 1 v n false false = true ∧ declaraIncapacidad 1 v n true false = false := by
  have h' : calificada v n = true := by
    simpa [declaracionValida, requiereDosTercios, calificada] using h
  simp [declaraIncapacidad, h']

/-! ## Arts. 38 y 40: abandono -/

/-- Art. 38: la solicitud la presenta "la mayoría absoluta de las y los miembros de la Asamblea
Nacional". -/
def solicitaAbandono (firmantes miembros : Nat) : Bool := absolutaLofl firmantes miembros

/-- Art. 40: "La declaratoria de abandono del cargo requerirá el voto favorable de la mayoría
calificada de la Asamblea Nacional." Art. 39: antes, la solicitud va a la Corte Constitucional "para
que se pronuncie de conformidad con lo previsto en el numeral 5 del artículo 145 de la Constitución
de la República", que pide que la Corte compruebe el abandono. -/
def declaraAbandono (comprobadoPorLaCorte : Bool) (votos miembros : Nat) : Bool :=
  comprobadoPorLaCorte && calificada votos miembros

/-- La mayoría que pide el abandono no basta para declararlo: entre una y otra hay 24 votos en una
Asamblea de 151. -/
theorem pedir_abandono_no_es_declararlo :
    solicitaAbandono 77 151 = true ∧ declaraAbandono true 100 151 = false ∧
      declaraAbandono true 101 151 = true := by decide

/-! ## Arts. 41 y 42: ausencia temporal y licencia -/

/-- Art. 41: "Se considerará ausencia temporal la enfermedad u otra circunstancia de fuerza mayor o
caso fortuito que impida a la Presidenta o Presidente de la República ejercer su función durante un
período máximo de tres meses." Tres meses son 90 días (I-29). -/
def ausenciaTemporalLofl (enfermedadFuerzaMayorOCasoFortuito : Bool) (dias : Nat) : Bool :=
  enfermedadFuerzaMayorOCasoFortuito && decide (dias ≤ 90)

/-- Toda ausencia temporal de esta ley lo es también con el Art. 146 de la Constitución, si el caso
fortuito se cuenta como fuerza mayor. -/
theorem ausencia_como_la_constitucion (f : Bool) (d : Nat) :
    ausenciaTemporalLofl f d = ausenciaTemporal f d false := by
  simp [ausenciaTemporalLofl, ausenciaTemporal]

/-- Art. 42: la licencia es "por un período máximo de un mes" y la Asamblea "podrá aceptarla o
negarla con el voto favorable de la mayoría absoluta de sus integrantes". Un mes son 30 días (I-23).
-/
def concedeLicenciaPresidencial (dias votos miembros : Nat) : Bool :=
  decide (dias ≤ 30) && absolutaLofl votos miembros

/-- La Constitución no le pone tope a la licencia que concede la Asamblea; la ley, sí: una de 45
días sería ausencia temporal para el Art. 146 y esta ley no permite concederla. -/
theorem licencia_con_tope (votos miembros : Nat) :
    ausenciaTemporal false 45 true = true ∧
      concedeLicenciaPresidencial 45 votos miembros = false := by
  constructor
  · decide
  · simp [concedeLicenciaPresidencial]

/-! ## Art. 43: Vicepresidencia -/

/-- Art. 43: la terna se presenta "en un plazo de quince días luego de verificada dicha cesación", y
la Asamblea designa "En el plazo de treinta días desde la presentación de la terna
correspondiente". -/
def diasParaPresentarTerna : Nat := 15

/-- La falta de la Vicepresidencia dura a lo más 45 días si cada uno usa todo su plazo. -/
theorem vicepresidencia_en_45_dias : diasParaPresentarTerna + plazoTerna = 45 := rfl

/-- Art. 43: "En caso de que el Pleno de la Asamblea Nacional no designare a la Vicepresidenta o
Vicepresidente en el plazo señalado, se declarará, por ministerio de la Ley, elegido al primer
candidato integrante de la terna". -/
def primeroDeLaTernaPorLey (dias : Nat) (designo : Bool) : Bool :=
  !designo && decide (plazoTerna < dias)

/-- La ley va más lejos que la Constitución. El Art. 150 de la Constitución habla de que la Asamblea
"omite pronunciarse"; el Art. 43 de esta ley, de que "no designare". Si hubo votación y nadie llegó
a la mayoría absoluta, la Constitución leída a la letra no elige a nadie, y la ley elige al primero
de la terna (I-2608). -/
theorem votacion_sin_mayoria (dias : Nat) (h : 30 < dias) :
    primeroDeLaTernaPorLey dias false = true ∧
      elegidaPrimeraPorSilencio dias true = false := by
  simp [primeroDeLaTernaPorLey, elegidaPrimeraPorSilencio, plazoTerna, h]

/-- Si no hubo ninguna votación, las dos normas coinciden. -/
theorem sin_votacion_coinciden (dias : Nat) :
    primeroDeLaTernaPorLey dias false = elegidaPrimeraPorSilencio dias false := by
  simp [primeroDeLaTernaPorLey, elegidaPrimeraPorSilencio]

/-! ## Art. 50: disolución de la Asamblea -/

/-- Las causales del Art. 50. -/
inductive CausalDisolucion where
  /-- Art. 50: "se hubiera arrogado funciones que no le competan constitucionalmente, previo
  dictamen favorable de la Corte Constitucional". -/
  | arrogacionDeFunciones
  /-- Art. 50: "si de forma reiterada e injustificada obstruye la ejecución del Plan Nacional de
  Desarrollo". -/
  | obstruccionDelPlan
  /-- Art. 50: "por grave crisis política y conmoción interna". -/
  | crisisYConmocion
  deriving Repr, DecidableEq

/-- Art. 50: "Esta facultad podrá ser ejercida por una sola vez en los tres primeros años de su
mandato." Solo la primera causal pide dictamen de la Corte. -/
def disuelveAsamblea (c : CausalDisolucion) (dictamenFavorable : Bool) (anio : Nat)
    (yaUsada : Bool) : Bool :=
  puedeDisolver anio yaUsada && (c != .arrogacionDeFunciones || dictamenFavorable)

/-- Con las otras dos causales el artículo no pide dictamen. -/
theorem disolucion_sin_corte (c : CausalDisolucion) (hc : c ≠ .arrogacionDeFunciones)
    (d : Bool) (a : Nat) (u : Bool) : disuelveAsamblea c d a u = puedeDisolver a u := by
  cases c <;> simp_all [disuelveAsamblea]

/-- Arts. 50 y 51: el Consejo Nacional Electoral convoca "En un plazo máximo de siete días", y "Las
elecciones se realizarán en un plazo máximo de noventa días posteriores a la convocatoria". Los
siete días están en la Constitución (Arts. 130 y 148); los noventa los agrega la ley. -/
def eleccionesAnticipadasATiempo (diasHastaConvocar diasHastaVotar : Nat) : Bool :=
  decide (diasHastaConvocar ≤ 7) && decide (diasHastaVotar ≤ 90)

theorem elecciones_en_97_dias (c v : Nat) (h : eleccionesAnticipadasATiempo c v = true) :
    c + v ≤ 97 := by
  simp only [eleccionesAnticipadasATiempo, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-! ## Art. 51: destitución de la Presidencia de la República -/

/-- Lo que el Art. 51 pide para destituir. -/
structure DestitucionPresidencial where
  /-- Art. 51, numeral 1: "Por arrogarse funciones que no le competan constitucionalmente"; si es
  `false`, el numeral 2, "Por grave crisis política y conmoción interna". -/
  porArrogacion : Bool
  dictamenFavorable : Bool
  /-- La sesión la convocó la Presidencia de la Asamblea por su cuenta. -/
  convocaPresidencia : Bool
  firmantes : Nat
  horasDeAnticipacion : Nat
  horasParaResolver : Nat
  votos : Nat
  miembros : Nat
  anio : Nat
  yaUsada : Bool
  deriving Repr

/-- Art. 51: por crisis, la sesión se convoca "por si o a petición de al menos la tercera parte de
los miembros de la Asamblea Nacional", y "con al menos veinticuatro horas de anticipación". Por
arrogación hace falta "previo dictamen favorable de la Corte Constitucional" y se sigue el
procedimiento del juicio político (Arts. 89 a 95, en `LoflJuicioPresidencial.lean`). -/
def tramitePrevioValido (d : DestitucionPresidencial) : Bool :=
  if d.porArrogacion then d.dictamenFavorable
  else (d.convocaPresidencia || alMenos 1 3 d.firmantes d.miembros)
    && decide (24 ≤ d.horasDeAnticipacion)

/-- Art. 51: para las dos causales, "en un plazo de setenta y dos horas de agotados los
procedimientos que correspondan, la Asamblea Nacional resolverá motivadamente", y "se requerirá el
voto favorable de la mayoría calificada de los integrantes de la Asamblea Nacional". "Esta facultad
podrá ser ejercida por una sola vez durante el período legislativo, en los tres primeros años de
este." -/
def destituyePresidencia (d : DestitucionPresidencial) : Bool :=
  tramitePrevioValido d && decide (d.horasParaResolver ≤ 72)
    && calificada d.votos d.miembros && dentroDePlazo d.anio d.yaUsada

/-- Toda destitución válida con esta ley cumple los votos y el momento del Art. 130 de la
Constitución. -/
theorem destitucion_cumple_art130 (d : DestitucionPresidencial)
    (h : destituyePresidencia d = true) :
    puedeDestituir d.votos d.miembros d.anio d.yaUsada = true := by
  simp only [destituyePresidencia, calificada, Bool.and_eq_true] at h
  simp only [puedeDestituir, Bool.and_eq_true]
  exact ⟨h.1.2, h.2⟩

/-- Los votos para destituir incluyen la tercera parte que pide la sesión. -/
theorem votos_alcanzan_para_pedir (d : DestitucionPresidencial)
    (h : destituyePresidencia d = true) : alMenos 1 3 d.votos d.miembros = true := by
  simp only [destituyePresidencia, calificada, Bool.and_eq_true] at h
  exact dos_tercios_incluye_tercio _ _ h.1.2

/-- Con 151 integrantes: 51 firmas para pedir la sesión y 101 votos para destituir. -/
example : destituyePresidencia ⟨false, false, false, 51, 24, 72, 101, 151, 3, false⟩ = true ∧
    destituyePresidencia ⟨false, false, false, 50, 24, 72, 101, 151, 3, false⟩ = false ∧
    destituyePresidencia ⟨false, false, false, 51, 24, 72, 101, 151, 4, false⟩ = false := by decide

/-- Art. 51: en el debate cada asambleísta interviene "por un tiempo máximo de diez minutos cada
uno, sin derecho a réplica". -/
def minutosDelDebate (intervienen : Nat) : Nat := intervienen * 10

/-- Si hablan los 151, el debate dura 25 horas y 10 minutos. -/
theorem debate_completo : minutosDelDebate 151 = 25 * 60 + 10 := by decide

end LeyesEcuador.FuncionLegislativa
