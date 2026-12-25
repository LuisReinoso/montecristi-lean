import LeyesEcuador.COA.CoaTerminosYPlazos

/-!
# Procedimiento sancionador (Código Orgánico Administrativo, Arts. 244 a 260)

Autor: Daniel Sánchez

Hasta cuándo se puede sancionar, hasta cuándo se puede cobrar o cumplir la sanción, y qué garantías
tiene la persona inculpada.

Caducidad y prescripción son cosas distintas: la caducidad cierra un procedimiento lento y deja
abrir otro; la prescripción cierra la posibilidad de sancionar el hecho.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

open CodigoTributario (Fecha sumarAnios diaSiguiente)

/-! ## Arts. 244 y 245: caducidad y prescripción de la potestad -/

/-- Gravedad de la infracción. -/
inductive Gravedad where
  | leve
  | grave
  | muyGrave
  deriving Repr, DecidableEq

/-- Art. 245: la potestad prescribe "Al año para las infracciones leves", "A los tres años para las
infracciones graves" y "A los cinco años para las infracciones muy graves". -/
def aniosDePrescripcion : Gravedad → Nat
  | .leve => 1
  | .grave => 3
  | .muyGrave => 5

/-- Clase de infracción, con la fecha que importa. -/
inductive HechoInfractor where
  | comun (comision : Fecha)
  | continuada (cese : Fecha)
  /-- La administración la conoció en esta fecha. -/
  | oculta (conocimiento : Fecha)
  deriving Repr, DecidableEq

/-- Art. 245: se cuenta "desde el día siguiente al de comisión del hecho"; en la continuada, "desde
el día siguiente al cese de los hechos constitutivos de la infracción"; en la oculta, "desde el día
siguiente a aquel en que la administración pública tenga conocimiento de los hechos". Es el día
siguiente, sea o no hábil (I-2009). -/
def inicioDeLaPrescripcion : HechoInfractor → Fecha
  | .comun f | .continuada f | .oculta f => diaSiguiente f

/-- Último día en que se puede sancionar. -/
def finDeLaPotestad (g : Gravedad) (h : HechoInfractor) : Fecha :=
  sumarAnios (inicioDeLaPrescripcion h) (aniosDePrescripcion g)

def potestadPrescrita (g : Gravedad) (h : HechoInfractor) (hoy : Fecha) : Bool :=
  !hoy.noDespues (finDeLaPotestad g h)

/-- Una infracción leve del 10 de marzo de 2025 se puede sancionar hasta el 11 de marzo de 2026. -/
example : potestadPrescrita .leve (.comun ⟨2025, 3, 10⟩) ⟨2026, 3, 11⟩ = false ∧
    potestadPrescrita .leve (.comun ⟨2025, 3, 10⟩) ⟨2026, 3, 12⟩ = true ∧
    potestadPrescrita .grave (.comun ⟨2025, 3, 10⟩) ⟨2026, 3, 12⟩ = false := by decide

/-- Si la infracción estuvo oculta, el tiempo que pasó escondida no cuenta. -/
example : potestadPrescrita .leve (.comun ⟨2020, 3, 10⟩) ⟨2026, 3, 12⟩ = true ∧
    potestadPrescrita .leve (.oculta ⟨2026, 1, 5⟩) ⟨2026, 3, 12⟩ = false := by decide

/-- Art. 244: caducado el procedimiento, "Esto no impide la iniciación de otro procedimiento mientras
no opere la prescripción." -/
def puedeIniciarseOtro (g : Gravedad) (h : HechoInfractor) (hoy : Fecha) : Bool :=
  !potestadPrescrita g h hoy

/-- La caducidad de un procedimiento por una infracción leve de hace dos años la cierra del todo; por
una grave, no. -/
example : puedeIniciarseOtro .leve (.comun ⟨2024, 3, 10⟩) ⟨2026, 3, 12⟩ = false ∧
    puedeIniciarseOtro .grave (.comun ⟨2024, 3, 10⟩) ⟨2026, 3, 12⟩ = true := by decide

/-! ## Arts. 246 y 247: prescripción de la sanción -/

/-- Art. 246: las sanciones "también prescriben por el transcurso del tiempo desde que el acto
administrativo ha causado estado". Art. 247: "El plazo de prescripción comienza a contarse desde el
día siguiente a aquel en que el acto administrativo ha causado estado." La duración es la del Art. 245, que la fija para las
infracciones "y las sanciones que por ellas se impongan". Sin ejecución de por medio. -/
def finParaEjecutarLaSancion (g : Gravedad) (causoEstado : Fecha) : Fecha :=
  sumarAnios (diaSiguiente causoEstado) (aniosDePrescripcion g)

example : finParaEjecutarLaSancion .leve ⟨2026, 3, 10⟩ = ⟨2027, 3, 11⟩ := by decide

/-- Cuenta de la prescripción de una sanción, en días. -/
structure CuentaDeLaSancion where
  /-- Duración total del plazo. -/
  plazo : Nat
  /-- Días corridos antes de iniciar la ejecución. -/
  antesDeEjecutar : Nat
  /-- Días corridos después del mes de paralización de la ejecución. -/
  trasElMesParalizado : Nat
  /-- La paralización se debe a la persona sancionada. -/
  paralizadaPorElInfractor : Bool
  deriving Repr, DecidableEq

/-- Art. 247: "El cómputo del plazo de prescripción se interrumpe por el inicio del procedimiento de
ejecución de la sanción. Si las actuaciones de ejecución se paralizan durante más de un mes, por
causa no imputable al infractor, se reanudará el cómputo del plazo de prescripción de la sanción por
el tiempo restante." Los días anteriores a la ejecución se conservan y el mes de paralización no
cuenta (I-2017). -/
def sancionPrescrita (c : CuentaDeLaSancion) : Bool :=
  decide (c.plazo <
    c.antesDeEjecutar + (if c.paralizadaPorElInfractor then 0 else c.trasElMesParalizado))

/-- Se reanuda y no vuelve a empezar: con 300 días gastados de 365, bastan 66 de abandono de la
ejecución. -/
example : sancionPrescrita ⟨365, 300, 65, false⟩ = false ∧
    sancionPrescrita ⟨365, 300, 66, false⟩ = true := by decide

/-- Quien paraliza su propia ejecución no gana tiempo. -/
theorem paralizar_no_beneficia (c : CuentaDeLaSancion) (h : c.antesDeEjecutar ≤ c.plazo)
    (hp : c.paralizadaPorElInfractor = true) : sancionPrescrita c = false := by
  simp only [sancionPrescrita, hp, ite_true, decide_eq_false_iff_not]
  omega

/-! ## Arts. 248 y 259: garantías -/

/-- Garantías del procedimiento. -/
structure Garantias where
  /-- Quien instruye es una persona distinta de quien sanciona. -/
  instructorDistinto : Bool
  huboProcedimiento : Bool
  /-- Se notificaron los hechos, las infracciones, las sanciones posibles, quién instruye y quién
  sanciona, y la norma que le da esa competencia. -/
  imputacionNotificada : Bool
  deriving Repr, DecidableEq

/-- Art. 248: hay "debida separación entre la función instructora y la sancionadora, que
corresponderá a servidores públicos distintos"; "En ningún caso se impondrá una sanción sin que se
haya tramitado el necesario procedimiento"; y se notifican los hechos, las infracciones y las
sanciones, "así como de la identidad del instructor, de la autoridad competente para imponer la
sanción y de la norma que atribuya tal competencia". -/
def respetaGarantias (g : Garantias) : Bool :=
  g.instructorDistinto && g.huboProcedimiento && g.imputacionNotificada

/-- Art. 248: la persona "mantiene su estatus jurídico de inocencia", "mientras no exista un acto
administrativo firme que resuelva lo contrario". -/
def seTienePorInocente (haySancion actoFirme : Bool) : Bool := !(haySancion && actoFirme)

/-- Con una sanción todavía impugnable, la persona sigue siendo inocente. -/
theorem inocente_mientras_impugna : seTienePorInocente true false = true := rfl

/-- Art. 259: no se sanciona dos veces "en los casos en que se aprecie identidad de sujeto, objeto y
causa". La responsabilidad administrativa corre "independientemente de la responsabilidad civil o
penal". Se compara una sanción nueva con otra administrativa anterior. -/
def prohibidaPorDobleSancion (mismoSujeto mismoObjeto mismaCausa : Bool) : Bool :=
  mismoSujeto && mismoObjeto && mismaCausa

/-! ## Arts. 252, 253 y 255 a 258: trámite -/

/-- Art. 255: la persona inculpada "dispone de un término de diez días para alegar, aportar
documentos o información que estime conveniente y solicitar la práctica de las diligencias
probatorias". -/
def terminoParaContestarElInicio : Nat := 10

/-- Art. 252: si no contesta "en el término de diez días, este se considerará como el dictamen
previsto en este Código, cuando contenga un pronunciamiento preciso acerca de la responsabilidad
imputada". `contesto` es el día de la contestación y `notificacion`, el de la notificación del
inicio. -/
def inicioValeComoDictamen (cal : COGEP.Calendario) (notificacion hoy : Nat) (contesto : Option Nat)
    (pronunciamientoPreciso : Bool) : Bool :=
  let aTiempo := fun d => decide (d ≤ notificacion) ||
    COGEP.enTermino cal terminoParaContestarElInicio notificacion d
  pronunciamientoPreciso && !aTiempo hoy && !((contesto.map aTiempo).getD false)

/-- Callar diez días hábiles ante una imputación precisa salta la etapa de dictamen. -/
example : inicioValeComoDictamen (COGEP.semanaHabil []) 0 14 none true = false ∧
    inicioValeComoDictamen (COGEP.semanaHabil []) 0 15 none true = true ∧
    inicioValeComoDictamen (COGEP.semanaHabil []) 0 15 (some 10) true = false ∧
    inicioValeComoDictamen (COGEP.semanaHabil []) 0 15 none false = false := by decide

/-- Art. 253: "El cumplimiento voluntario de la sanción por parte de la o del inculpado, en cualquier
momento anterior a la resolución, implica la terminación del procedimiento." -/
def terminaPorPagoVoluntario (cumplimiento resolucion : Nat) : Bool :=
  decide (cumplimiento < resolucion)

/-- Lo que se discute en un procedimiento sancionador. -/
inductive HechoSancionador where
  | infraccion
  | eximente
  deriving Repr, DecidableEq

/-- Art. 256: "la carga de la prueba corresponde a la administración pública, salvo en lo que
respecta a los eximentes de responsabilidad". -/
def pruebaLaAdministracion : HechoSancionador → Bool
  | .infraccion => true
  | .eximente => false

/-- Contenido del dictamen de quien instruye. -/
structure Dictamen where
  infraccionConCircunstancias : Bool
  nombreDeLaPersona : Bool
  elementosDeLaInstruccion : Bool
  disposicionLegal : Bool
  sancionPretendida : Bool
  medidasCautelares : Bool
  deriving Repr, DecidableEq

/-- Art. 257: con "elementos de convicción suficientes" el dictamen contiene "La determinación de la
infracción, con todas sus circunstancias", los nombres, "Los elementos en los que se funda la
instrucción", "La disposición legal que sanciona el acto por el que se le inculpa", "La sanción que
se pretende imponer" y "Las medidas cautelares adoptadas". Sin elementos suficientes, puede
determinar "la inexistencia de responsabilidad", y no necesita lo anterior. -/
def dictamenCompleto (haySuficientesElementos : Bool) (d : Dictamen) : Bool :=
  !haySuficientesElementos || (d.infraccionConCircunstancias && d.nombreDeLaPersona &&
    d.elementosDeLaInstruccion && d.disposicionLegal && d.sancionPretendida && d.medidasCautelares)

/-- Art. 258: si cambian los hechos, la calificación, las sanciones o las responsabilidades, quien
instruye "expedirá nuevo acto de inicio, dispondrá la reproducción íntegra de las actuaciones
efectuadas y ordenará el archivo del procedimiento que le precede". -/
def exigeNuevoInicio (cambianHechos cambiaCalificacion cambianSanciones cambianResponsables : Bool) :
    Bool :=
  cambianHechos || cambiaCalificacion || cambianSanciones || cambianResponsables

/-! ## Art. 260: resolución -/

/-- Art. 260: la resolución incluye "La determinación de la persona responsable", "La singularización
de la infracción cometida", "La valoración de la prueba practicada", "La sanción que se impone o la
declaración de inexistencia de la infracción o responsabilidad" y "Las medidas cautelares necesarias
para garantizar su eficacia". No acepta "hechos distintos a los determinados en el curso del
procedimiento". -/
structure ResolucionSancionadora where
  personaResponsable : Bool
  infraccionSingularizada : Bool
  pruebaValorada : Bool
  sancionOInexistencia : Bool
  medidasNecesarias : Bool
  hechosDistintos : Bool
  deriving Repr, DecidableEq

def ResolucionSancionadora.completa (r : ResolucionSancionadora) : Bool :=
  r.personaResponsable && r.infraccionSingularizada && r.pruebaValorada && r.sancionOInexistencia &&
    r.medidasNecesarias && !r.hechosDistintos

/-- Desde cuándo se puede ejecutar un acto. Regla general, Art. 229: los actos "deben ser ejecutados
luego de su notificación". Regla de las sanciones, Art. 260: "El acto administrativo es ejecutivo
desde que causa estado en la vía administrativa." -/
def ejecutable (esSancion notificado causoEstado : Bool) : Bool :=
  notificado && (!esSancion || causoEstado)

/-- Apelar una sanción detiene su ejecución sin pedir nada; apelar otro acto, no. -/
theorem la_sancion_espera (causoEstado : Bool) :
    ejecutable true true causoEstado = causoEstado ∧ ejecutable false true causoEstado = true := by
  cases causoEstado <;> decide

end LeyesEcuador.COA
