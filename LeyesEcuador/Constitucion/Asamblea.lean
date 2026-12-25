import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.FuncionEjecutiva

/-!
# Asamblea Nacional (Constitución, Arts. 118, 119, 121 a 124, 126, 128, 129, 130, 131, 145, 148 y 150)

Autor: Daniel Sánchez

Cuántos asambleístas elige cada provincia, quién puede ser candidato, cuánto
dura la directiva, cuántas bancadas pueden formarse, la mayoría para reformar
el reglamento, el fuero de los asambleístas, y las mayorías y plazos del
juicio político, la destitución del Presidente y la disolución de la Asamblea.
-/

namespace LeyesEcuador.Constitucion

/-! ## Mayorías -/

/-- `votos` son al menos la fracción `num / den` de `miembros`. Sin redondeo:
con 151 miembros, las dos terceras partes son 101 votos, porque 100 no llegan
a 100,67. -/
def alMenos (num den votos miembros : Nat) : Bool := miembros * num ≤ votos * den

/-- Mayoría de los integrantes: más de la mitad. -/
def mayoriaAbsoluta (votos miembros : Nat) : Bool := miembros < votos * 2

/-- Quien reúne las dos terceras partes reúne también la tercera parte. -/
theorem dos_tercios_incluye_tercio (votos miembros : Nat)
    (h : alMenos 2 3 votos miembros = true) : alMenos 1 3 votos miembros = true := by
  simp [alMenos] at *
  omega

/-- Las dos terceras partes de una Asamblea con integrantes son mayoría. -/
theorem dos_tercios_es_mayoria (votos miembros : Nat) (hm : 0 < miembros)
    (h : alMenos 2 3 votos miembros = true) : mayoriaAbsoluta votos miembros = true := by
  simp [alMenos, mayoriaAbsoluta] at *
  omega

example : alMenos 2 3 101 151 = true := by decide
example : alMenos 2 3 100 151 = false := by decide
example : alMenos 1 3 51 151 = true := by decide

/-- Mayoría absoluta de la Asamblea Nacional: la mitad más uno de sus integrantes, subida al
entero siguiente si la cuenta no es exacta. La Constitución no la define; se usa la definición
del Art. 8 de la Ley Orgánica de la Función Legislativa (I-2601). Con 151 integrantes son 77
votos, uno más que en `mayoriaAbsoluta`, que sigue siendo la regla de los demás órganos. -/
def mayoriaDeLaAsamblea (votos miembros : Nat) : Bool := miembros + 2 ≤ votos * 2

/-- Los votos de la mayoría absoluta de la Asamblea son siempre más de la mitad. -/
theorem mayoriaDeLaAsamblea_es_absoluta (votos miembros : Nat)
    (h : mayoriaDeLaAsamblea votos miembros = true) : mayoriaAbsoluta votos miembros = true := by
  simp only [mayoriaDeLaAsamblea, mayoriaAbsoluta, decide_eq_true_eq] at *
  omega

/-- En una Asamblea de cuatro integrantes o más, las dos terceras partes son mayoría absoluta. -/
theorem dos_tercios_es_mayoria_de_la_asamblea (votos miembros : Nat) (hm : 4 ≤ miembros)
    (h : alMenos 2 3 votos miembros = true) : mayoriaDeLaAsamblea votos miembros = true := by
  simp only [alMenos, mayoriaDeLaAsamblea, decide_eq_true_eq] at *
  omega

example : mayoriaDeLaAsamblea 76 151 = false := by decide
example : mayoriaDeLaAsamblea 77 151 = true := by decide

/-! ## Art. 118: integración de la Asamblea -/

/-- Art. 118: "La Función Legislativa se ejerce por la Asamblea Nacional, que
se integrará por asambleístas elegidos para un periodo de cuatro años." -/
def aniosPeriodoAsamblea : Nat := 4

/-- La Asamblea y la Presidencia (Art. 144) duran lo mismo. -/
theorem periodos_iguales : aniosPeriodoAsamblea = aniosPeriodo := rfl

/-- Art. 118, numeral 1: "Quince asambleístas elegidos en circunscripción
nacional." -/
def asambleistasNacionales : Nat := 15

/-- Art. 118, numeral 2:

> Dos asambleístas elegidos por cada provincia, y uno más por cada doscientos
> mil habitantes o fracción que supere los ciento cincuenta mil, de acuerdo al
> último censo nacional de la población.

La fracción es lo que sobra después de contar los grupos completos de
doscientos mil (I-16). -/
def asambleistasProvinciales (habitantes : Nat) : Nat :=
  2 + habitantes / 200000 + (if 150000 < habitantes % 200000 then 1 else 0)

example : asambleistasProvinciales 150000 = 2 := by decide
example : asambleistasProvinciales 150001 = 3 := by decide
example : asambleistasProvinciales 350000 = 3 := by decide
example : asambleistasProvinciales 350001 = 4 := by decide

/-- Toda provincia elige al menos dos asambleístas. -/
theorem al_menos_dos (habitantes : Nat) : 2 ≤ asambleistasProvinciales habitantes := by
  unfold asambleistasProvinciales
  omega

/-- Una provincia con más habitantes nunca elige menos asambleístas. -/
theorem mas_habitantes_mas_escanos (a b : Nat) (h : a ≤ b) :
    asambleistasProvinciales a ≤ asambleistasProvinciales b := by
  unfold asambleistasProvinciales
  split <;> split <;> omega

/-- Asambleístas nacionales y provinciales, para una lista con la población
de cada provincia. No incluye a los de regiones, distritos metropolitanos y
el exterior, que el numeral 3 deja a la ley. -/
def integrantesArt118 (poblaciones : List Nat) : Nat :=
  asambleistasNacionales + (poblaciones.map asambleistasProvinciales).sum

/-- Con `n` provincias hay al menos `15 + 2n` asambleístas. -/
theorem integrantes_minimos (poblaciones : List Nat) :
    asambleistasNacionales + 2 * poblaciones.length ≤ integrantesArt118 poblaciones := by
  unfold integrantesArt118
  induction poblaciones with
  | nil => simp
  | cons p ps ih =>
    have := al_menos_dos p
    simp only [List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-! ## Art. 119: candidaturas a la Asamblea -/

/-- Lo que el Art. 119 necesita saber de una candidatura. -/
structure CandidaturaAsamblea where
  nacionalidadEcuatoriana : Bool
  edadAlInscribirse : Nat
  enGoceDerechosPoliticos : Bool
  deriving Repr

/-- Art. 119: "Para ser asambleísta se requerirá tener nacionalidad
ecuatoriana, haber cumplido dieciocho años de edad al momento de la
inscripción de la candidatura y estar en goce de los derechos políticos." -/
def cumpleArt119 (c : CandidaturaAsamblea) : Bool :=
  c.nacionalidadEcuatoriana && 18 ≤ c.edadAlInscribirse && c.enGoceDerechosPoliticos

/-- Quien cumple los requisitos para la Presidencia (Art. 142) cumple los de
la Asamblea: ser ecuatoriano por nacimiento da la nacionalidad, y 35 años
son más de 18. -/
theorem presidenciable_cumple_119 (c : Candidatura) (h : cumpleArt142 c = true) :
    cumpleArt119
      { nacionalidadEcuatoriana := c.ecuatorianoPorNacimiento
        edadAlInscribirse := c.edadAlInscribirse
        enGoceDerechosPoliticos := c.enGoceDerechosPoliticos } = true := by
  simp only [cumpleArt142, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  simp only [cumpleArt119, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h.1.1.1, by have := h.1.1.2; omega⟩, h.1.2⟩

/-! ## Arts. 121 a 124: directiva, sesiones y bancadas -/

/-- Art. 121: la Asamblea elige a su directiva "para un período de dos años, y
podrán ser reelegidos". -/
def aniosDirectivaAsamblea : Nat := 2

/-- La directiva dura la mitad del período de la Asamblea: en cada período hay
dos elecciones de directiva. -/
theorem directiva_dos_veces_por_periodo :
    aniosPeriodoAsamblea = 2 * aniosDirectivaAsamblea := rfl

/-- Art. 122: el órgano de administración legislativa se integra "por quienes
ocupen la Presidencia y las dos Vicepresidencias, y por cuatro vocales elegidos
por la Asamblea Nacional de entre asambleístas pertenecientes a diferentes
bancadas legislativas". -/
def miembrosDirectiva : Nat := 1 + 2 + 4

/-- Los cuatro vocales salen de bancadas distintas, así que hacen falta cuatro
bancadas. El texto no dice qué pasa con menos (I-25). -/
def puedeLlenarVocales (bancadas : Nat) : Bool := 4 ≤ bancadas

example : miembrosDirectiva = 7 := rfl
example : puedeLlenarVocales 3 = false := by decide
example : puedeLlenarVocales 4 = true := by decide

/-- Art. 123: "dos recesos al año de quince días cada uno". -/
def diasDeRecesoAnual : Nat := 2 * 15

/-- Lo que queda del año para sesiones ordinarias, sin contar años bisiestos. -/
theorem sesiones_ordinarias_minimas : 365 - diasDeRecesoAnual = 335 := rfl

/-- Art. 123: los periodos extraordinarios los convoca la Presidencia "a petición
de la mayoría de los miembros de la Asamblea o de la Presidenta o Presidente de
la República". La mayoría absoluta basta por sí sola. -/
def peticionConvoca (firmantes miembros : Nat) (presidenteRepublica : Bool) : Bool :=
  mayoriaDeLaAsamblea firmantes miembros || presidenteRepublica

example : peticionConvoca 77 151 false = true := by decide
example : peticionConvoca 76 151 false = false := by decide
example : peticionConvoca 75 151 true = true := by decide

/-- Art. 124: "Los partidos o movimientos políticos que cuenten con un número de
asambleístas que represente al menos el diez por ciento de los miembros de la
Asamblea Nacional podrán formar una bancada legislativa." -/
def puedeFormarBancada (asambleistas miembros : Nat) : Bool :=
  alMenos 1 10 asambleistas miembros

/-- Con 151 integrantes, 15 son el 9,9 % y 16 son el 10,6 %: la bancada
necesita 16. -/
example : puedeFormarBancada 15 151 = false := by decide
example : puedeFormarBancada 16 151 = true := by decide

/-- Bancadas distintas, cada una con al menos el diez por ciento de los
integrantes, no pueden ser más de diez: entre todas no pasan del total. -/
theorem bancadas_a_lo_sumo_diez (miembros : Nat) (hm : 0 < miembros)
    (bancadas : List Nat) (hmin : ∀ s ∈ bancadas, puedeFormarBancada s miembros = true)
    (hsuma : bancadas.sum ≤ miembros) : bancadas.length ≤ 10 := by
  have clave : ∀ l : List Nat, (∀ s ∈ l, puedeFormarBancada s miembros = true) →
      miembros * l.length ≤ 10 * l.sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons s resto ih =>
      intro h
      have hs := h s (by simp)
      have hr := ih (fun x hx => h x (by simp [hx]))
      simp [puedeFormarBancada, alMenos] at hs
      simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
      omega
  have h1 := clave bancadas hmin
  have h2 : miembros * bancadas.length ≤ miembros * 10 := by omega
  exact Nat.le_of_mul_le_mul_left h2 hm

/-! ## Arts. 129, 130 y 148: juicio político, destitución y disolución -/

/-- Art. 129: el juicio político se pide "a solicitud de al menos una tercera
parte de sus miembros". -/
def puedeSolicitarJuicio (firmantes miembros : Nat) : Bool := alMenos 1 3 firmantes miembros

/-- Art. 129: "Para proceder a la censura y destitución se requerirá el voto
favorable de las dos terceras partes de los miembros de la Asamblea
Nacional." -/
def censura (votos miembros : Nat) : Bool := alMenos 2 3 votos miembros

/-- Los votos que alcanzan para censurar alcanzan para haber pedido el
juicio. -/
theorem censura_alcanza_solicitud (votos miembros : Nat) (h : censura votos miembros = true) :
    puedeSolicitarJuicio votos miembros = true :=
  dos_tercios_incluye_tercio votos miembros h

/-- Arts. 130 y 148: la destitución del Presidente por la Asamblea y la
disolución de la Asamblea por el Presidente se pueden usar "por una sola
vez" y solo en los tres primeros años del período. `anio` es el año del
período en curso, contado desde 1. -/
def dentroDePlazo (anio : Nat) (yaUsada : Bool) : Bool :=
  1 ≤ anio && anio ≤ 3 && !yaUsada

/-- Art. 130: destituir al Presidente requiere "el voto favorable de las dos
terceras partes de los miembros" y que la facultad no se haya usado en el
período, en sus tres primeros años. -/
def puedeDestituir (votos miembros anio : Nat) (yaUsada : Bool) : Bool :=
  alMenos 2 3 votos miembros && dentroDePlazo anio yaUsada

/-- Art. 148: "Esta facultad podrá ser ejercida por una sola vez en los tres
primeros años de su mandato." -/
def puedeDisolver (anio : Nat) (yaUsada : Bool) : Bool := dentroDePlazo anio yaUsada

/-- En el último año del período nadie puede usar la "muerte cruzada". -/
theorem sin_muerte_cruzada_ultimo_anio (votos miembros : Nat) (usada : Bool) :
    puedeDestituir votos miembros aniosPeriodoAsamblea usada = false ∧
      puedeDisolver aniosPeriodo usada = false := by
  simp [puedeDestituir, puedeDisolver, dentroDePlazo, aniosPeriodoAsamblea, aniosPeriodo]

/-- Ninguna de las dos facultades se usa dos veces en el mismo período. -/
theorem una_sola_vez (votos miembros anio : Nat) :
    puedeDestituir votos miembros anio true = false ∧ puedeDisolver anio true = false := by
  simp [puedeDestituir, puedeDisolver, dentroDePlazo]

/-! ## Arts. 126, 128 y 131: reglamento, fuero y juicio político de otras autoridades -/

/-- Art. 126: para reformar o codificar la ley que rige a la Asamblea "se
requerirá la mayoría absoluta de los miembros de la Asamblea". -/
def reformaReglamento (votos miembros : Nat) : Bool := mayoriaDeLaAsamblea votos miembros

/-- Dos tercios son más que la mitad: con ellos también se reforma el
reglamento. -/
theorem dos_tercios_reforman_reglamento (votos miembros : Nat) (hm : 4 ≤ miembros)
    (h : alMenos 2 3 votos miembros = true) : reformaReglamento votos miembros = true :=
  dos_tercios_es_mayoria_de_la_asamblea votos miembros hm h

/-- Art. 128: "Si la solicitud de la jueza o juez competente en la que pide la
autorización para el enjuiciamiento no se contesta en el plazo de treinta días,
se entenderá concedida." -/
def plazoAutorizacionFuero : Nat := 30

/-- Art. 128: "Durante los periodos de receso se suspenderá el decurso del plazo
mencionado." `diasTranscurridos` cuenta desde la solicitud y `diasDeReceso` son
los que cayeron en receso. El día treinta todavía es del plazo: la autorización
se entiende concedida desde el siguiente. -/
def autorizacionTacita (diasTranscurridos diasDeReceso : Nat) : Bool :=
  plazoAutorizacionFuero < diasTranscurridos - diasDeReceso

/-- Un día de receso no cuenta para el plazo: sea cual sea la cantidad de días
en receso, el resultado es el que daría el plazo sin ellos. -/
theorem receso_no_cuenta (dias receso : Nat) :
    autorizacionTacita (dias + receso) receso = autorizacionTacita dias 0 := by
  simp [autorizacionTacita]

example : autorizacionTacita 30 0 = false := by decide
example : autorizacionTacita 31 0 = true := by decide
example : autorizacionTacita 35 5 = false := by decide
example : autorizacionTacita 36 5 = true := by decide

/-- Art. 128: "Solo se les podrá privar de libertad en caso de delito flagrante
o sentencia ejecutoriada." -/
def puedePrivarDeLibertad (flagrante sentenciaEjecutoriada : Bool) : Bool :=
  flagrante || sentenciaEjecutoriada

/-- Art. 128: para iniciar causa penal se "requerirá autorización previa de la
Asamblea Nacional, excepto en los casos que no se encuentren relacionados con el
ejercicio de sus funciones". -/
def puedeIniciarCausa (relacionadaConElCargo autorizada : Bool) : Bool :=
  !relacionadaConElCargo || autorizada

example : puedeIniciarCausa true false = false := by decide
example : puedeIniciarCausa false false = true := by decide

/-- Art. 131: las autoridades que puede juzgar la Asamblea. -/
inductive CargoJuicio where
  /-- Ministras y ministros de Estado: censura con dos terceras partes. -/
  | ministro
  /-- Miembros de la Función Electoral y del Consejo de la Judicatura: censura
  con dos terceras partes. -/
  | electoralOJudicatura
  /-- Las demás autoridades del artículo: censura con mayoría absoluta. -/
  | otro
  deriving Repr, DecidableEq

/-- Art. 131: "Para proceder a su censura y destitución se requerirá el voto
favorable de la mayoría absoluta de los miembros de la Asamblea Nacional, con
excepción de las ministras o ministros de Estado y los miembros de la Función
Electoral y del Consejo de la Judicatura, en cuyo caso se requerirá las dos
terceras partes." -/
def votosParaCensurar : CargoJuicio → Nat → Nat → Bool
  | .otro, votos, miembros => mayoriaDeLaAsamblea votos miembros
  | _, votos, miembros => alMenos 2 3 votos miembros

/-- Art. 131: el juicio se pide "a solicitud de al menos una cuarta parte de sus
miembros". -/
def puedeSolicitarJuicioAutoridad (firmantes miembros : Nat) : Bool :=
  alMenos 1 4 firmantes miembros

/-- Art. 131: el juicio cabe "durante el ejercicio de su cargo y hasta un año
después de terminado". Un año son 365 días (I-02). -/
def juzgablePorCese (enElCargo : Bool) (diasDesdeQueCesa : Nat) : Bool :=
  enElCargo || diasDesdeQueCesa ≤ 365

/-- Censurar a un ministro exige más que censurar a cualquier otra autoridad
del artículo: lo que alcanza para el ministro alcanza también para el resto. -/
theorem ministro_mas_exigente (votos miembros : Nat) (hm : 4 ≤ miembros)
    (h : votosParaCensurar .ministro votos miembros = true) :
    votosParaCensurar .otro votos miembros = true := by
  simp only [votosParaCensurar, alMenos, mayoriaDeLaAsamblea, decide_eq_true_eq] at h ⊢
  omega

/-- Quien reúne los votos para censurar reúne también una cuarta parte para
pedir el juicio, en cualquier caso del artículo. -/
theorem censura_alcanza_solicitud_autoridad (c : CargoJuicio) (votos miembros : Nat)
    (h : votosParaCensurar c votos miembros = true) :
    puedeSolicitarJuicioAutoridad votos miembros = true := by
  cases c <;> simp only [votosParaCensurar, alMenos, mayoriaDeLaAsamblea,
    puedeSolicitarJuicioAutoridad, decide_eq_true_eq] at h ⊢ <;> omega

example : puedeSolicitarJuicioAutoridad 37 151 = false := by decide
example : puedeSolicitarJuicioAutoridad 38 151 = true := by decide
example : votosParaCensurar .ministro 100 151 = false := by decide
example : votosParaCensurar .ministro 101 151 = true := by decide
example : votosParaCensurar .otro 76 151 = false := by decide
example : votosParaCensurar .otro 77 151 = true := by decide
example : juzgablePorCese false 365 = true := by decide
example : juzgablePorCese false 366 = false := by decide

/-! ## Arts. 145 y 150: vacantes de la Presidencia y de la Vicepresidencia -/

/-- Art. 145: las causas por las que la Presidencia queda vacante. -/
inductive CausaVacante where
  /-- Por terminación del período presidencial. -/
  | terminacionPeriodo
  /-- Por renuncia voluntaria aceptada por la Asamblea Nacional. -/
  | renuncia
  /-- Por destitución, de acuerdo a lo dispuesto en la Constitución. -/
  | destitucion
  /-- Por incapacidad física o mental permanente. -/
  | incapacidad
  /-- Por abandono del cargo. -/
  | abandono
  /-- Por revocatoria del mandato. -/
  | revocatoria
  deriving Repr, DecidableEq

/-- Art. 145, numerales 4 y 5: la incapacidad y el abandono se declaran "con los
votos de las dos terceras partes de sus integrantes". La destitución remite al
Art. 130, que también exige dos tercios. -/
def requiereDosTercios : CausaVacante → Bool
  | .incapacidad => true
  | .abandono => true
  | .destitucion => true
  | _ => false

/-- Una declaración de vacante es válida si, cuando la causa lo exige, reúne dos
tercios. La renuncia no fija mayoría (I-28). -/
def declaracionValida (c : CausaVacante) (votos miembros : Nat) : Bool :=
  !requiereDosTercios c || alMenos 2 3 votos miembros

/-- Dos tercios bastan para cualquier causa que exige dos tercios. -/
theorem dos_tercios_basta_para_vacante (c : CausaVacante) (votos miembros : Nat)
    (h : alMenos 2 3 votos miembros = true) : declaracionValida c votos miembros = true := by
  simp [declaracionValida, h]

example : declaracionValida .incapacidad 100 151 = false := by decide
example : declaracionValida .incapacidad 101 151 = true := by decide
example : declaracionValida .abandono 100 151 = false := by decide

/-- Art. 150: "En caso de falta definitiva de la Vicepresidenta o Vicepresidente de
la República, la Asamblea Nacional, con el voto conforme de la mayoría de sus
integrantes, elegirá su reemplazo de una terna presentada por la Presidencia". -/
def eligeVicepresidenciaPorVoto (votos miembros : Nat) : Bool := mayoriaDeLaAsamblea votos miembros

/-- Art. 150: "Si la Asamblea Nacional omite pronunciarse en el plazo de treinta
días de notificada la petición, se entenderá elegida la primera persona que
conforme la terna." -/
def plazoTerna : Nat := 30

/-- La primera persona de la terna queda elegida por silencio: no hubo votación
y pasaron más de treinta días desde la notificación. -/
def elegidaPrimeraPorSilencio (dias : Nat) (huboVotacion : Bool) : Bool :=
  !huboVotacion && plazoTerna < dias

/-- Antes de treinta días el silencio no elige a nadie. -/
theorem sin_silencio_antes_del_plazo (dias : Nat) (h : dias ≤ 30) (hv : Bool) :
    elegidaPrimeraPorSilencio dias hv = false := by
  unfold elegidaPrimeraPorSilencio plazoTerna
  cases hv <;> simp <;> omega

/-- Si la Asamblea votó, el silencio no cuenta: la elección es la de la votación. -/
theorem votacion_impide_silencio (dias : Nat) : elegidaPrimeraPorSilencio dias true = false := by
  simp [elegidaPrimeraPorSilencio]

example : elegidaPrimeraPorSilencio 31 false = true := by decide
example : eligeVicepresidenciaPorVoto 77 151 = true := by decide

/-! ## Art. 127: prohibiciones a asambleístas -/

/-- Art. 127: los asambleístas "no podrán" desempeñar otra función pública o privada (salvo la
docencia universitaria si el horario lo permite), ofrecer, tramitar, recibir o administrar recursos
del Presupuesto General del Estado, "salvo los destinados al funcionamiento administrativo de la
Asamblea Nacional", gestionar nombramientos, percibir dietas ajenas, aceptar nombramientos
remunerados, integrar directorios estatales o celebrar contratos con el sector público. "Quien
incumpla alguna de estas prohibiciones perderá la calidad de asambleísta". -/
def perdioCalidadAsambleista (otraFuncionNoDocente recursosPGEAjenosALaAsamblea gestionaNombramientos
    dietasAjenas nombramientoRemunerado directorioEstatal contratoSectorPublico : Bool) : Bool :=
  otraFuncionNoDocente || recursosPGEAjenosALaAsamblea || gestionaNombramientos || dietasAjenas
    || nombramientoRemunerado || directorioEstatal || contratoSectorPublico

/-- Sin ninguna de las siete prohibiciones el asambleísta conserva el cargo. -/
theorem sin_prohibicion_conserva_cargo :
    perdioCalidadAsambleista false false false false false false false = false := rfl

/-- Un contrato con el sector público basta para perder el cargo. -/
theorem contrato_publico_pierde_cargo (a b c d e f : Bool) :
    perdioCalidadAsambleista a b c d e f true = true := by
  simp [perdioCalidadAsambleista]


/-! ## Art. 125: comisiones especializadas permanentes -/

/-- Art. 125: la Asamblea Nacional "integrará comisiones especializadas permanentes, en las que
participarán todos sus miembros". Los miembros son los números 0 a n-1 y cada comisión lista a
los suyos. Se pide que cada miembro esté al menos en una comisión (I-253). -/
def todosLosMiembrosEnComisiones (n : Nat) (comisiones : List (List Nat)) : Bool :=
  (List.range n).all fun m => comisiones.any fun c => c.contains m

example : todosLosMiembrosEnComisiones 3 [[0, 1], [1, 2]] = true := by decide
example : todosLosMiembrosEnComisiones 3 [[0, 1]] = false := by decide

/-- Sin comisiones no participa ningún miembro, así que con al menos un miembro la regla falla. -/
theorem sin_comisiones_no_cumple (n : Nat) (h : 0 < n) : todosLosMiembrosEnComisiones n [] = false := by
  cases n with
  | zero => omega
  | succ k => simp [todosLosMiembrosEnComisiones, List.range_succ]
end LeyesEcuador.Constitucion
