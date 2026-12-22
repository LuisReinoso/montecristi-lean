import LeyesEcuador.COIP.COIPCautelaresAudiencias
import LeyesEcuador.COIP.COIPAudienciasPlazos
import LeyesEcuador.COIP.Instruccion
import LeyesEcuador.COIP.Procedimientos

/-!
# Investigación previa, preparatoria de juicio, decisión y abreviado (COIP, Arts. 582 a 639)

Autor: Daniel Sánchez

Las condiciones que no son plazos en el procedimiento ordinario: la segunda notificación para rendir versión
(Art. 582), la reserva de la investigación (Art. 584), la correspondencia entre cargos, acusación y sentencia
(Arts. 603 y 619), la nulidad y el sobreseimiento (Arts. 604 a 607), la prueba tardía (Art. 617), el tiempo
determinado de la condena (Arts. 620 y 623), la prelación de la reparación (Art. 628), las condiciones de la
suspensión de la pena (Art. 631) y el resultado del procedimiento abreviado (Arts. 638 y 639).

Los plazos de estas etapas están en `Instruccion.lean` y `COIPAudienciasPlazos.lean`.
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 582 y 584: investigación previa -/

/-- Art. 582, numeral 2: a quien puede esclarecer los hechos "se notificará por cualquier medio y ante el
incumplimiento de la segunda notificación, se ordenará su comparecencia con el auxilio de la fuerza
pública." -/
def comparecenciaForzada (notificacionesIncumplidas : Nat) : Bool := decide (2 ≤ notificacionesIncumplidas)

example : comparecenciaForzada 1 = false ∧ comparecenciaForzada 2 = true := by decide

/-- Quién pide ver la investigación previa. -/
inductive PideAcceso where
  | victima
  | investigado
  | abogadoDeUnoDeEllos
  | otraPersona
  deriving Repr, DecidableEq

/-- Art. 584: las actuaciones "se mantendrán en reserva, sin perjuicio del derecho de la víctima y de las
personas a las cuales se investiga y de sus abogados a tener acceso inmediato, efectivo y suficiente a las
investigaciones, cuando lo soliciten." -/
def accedeALaInvestigacion : PideAcceso → Bool
  | .otraPersona => false
  | _ => true

/-! ## Arts. 603 y 619: congruencia -/

/-- Art. 603: "La acusación solo podrá referirse a hechos y personas incluidos en la formulación de cargos."

Los hechos se numeran; cada uno lleva el número de la persona a la que se le imputa. -/
def acusacionCongruente (cargos acusacion : List (Nat × Nat)) : Bool :=
  acusacion.all cargos.contains

/-- Art. 619, numeral 2: "La persona procesada no podrá ser declarada culpable por hechos que no consten en la
acusación." -/
def condenaCongruente (acusacion condena : List (Nat × Nat)) : Bool :=
  condena.all acusacion.contains

/-- Nadie es condenado por un hecho que no estuvo en la formulación de cargos. -/
theorem condena_dentro_de_los_cargos (cargos acusacion condena : List (Nat × Nat))
    (h₁ : acusacionCongruente cargos acusacion = true) (h₂ : condenaCongruente acusacion condena = true)
    (x : Nat × Nat) (hx : x ∈ condena) : x ∈ cargos := by
  simp only [acusacionCongruente, condenaCongruente, List.all_eq_true, List.contains_iff_mem] at h₁ h₂
  exact h₁ x (h₂ x hx)

/-! ## Arts. 604 a 607: nulidad y sobreseimiento -/

/-- Art. 604, numeral 2: "La nulidad se declarará siempre que pueda influir en la decisión del proceso o
provoque indefensión." -/
def nulidadEnPreparatoria (hayVicio influyeEnLaDecision indefension : Bool) : Bool :=
  hayVicio && (influyeEnLaDecision || indefension)

/-- Art. 604, numeral 4, literal b: "En ningún caso la o el juzgador podrá decretar la práctica de pruebas de
oficio." La prueba entra solo si la pidió una parte. -/
def pruebaSeOrdena (pideUnaParte admisible : Bool) : Bool := pideUnaParte && admisible

/-- Lo que el juez encuentra al terminar la audiencia preparatoria. -/
structure ResultadoPreparatoria where
  fiscalSeAbstiene : Bool
  penaMaximaDias : Nat
  pideConsultaElAcusador : Bool
  /-- Si el fiscal superior ratificó la abstención, cuando hubo consulta. -/
  abstencionRatificada : Bool
  hechosSonDelito : Bool
  elementosSuficientes : Bool
  causaDeJustificacion : Bool
  deriving Repr, DecidableEq

/-- Art. 605, numeral 1: "Cuando la o el fiscal se abstenga de acusar y de ser el caso, dicha decisión sea
ratificada por el superior."

Art. 605, numeral 2: "Cuando concluya que los hechos no constituyen delito o que los elementos en los que la o
el fiscal ha sustentado su acusación no son suficientes".

Art. 605, numeral 3: "Cuando encuentre que se han establecido causas de exclusión de la antijuridicidad."

La ratificación hace falta en los casos de consulta del Art. 600. -/
def debeSobreseer (p : ResultadoPreparatoria) : Bool :=
  (p.fiscalSeAbstiene &&
      (!abstencionEnConsulta p.penaMaximaDias p.pideConsultaElAcusador || p.abstencionRatificada)) ||
    !p.hechosSonDelito || !p.elementosSuficientes || p.causaDeJustificacion

/-- La abstención en un homicidio lleva directo al sobreseimiento; en un asesinato, solo si el superior la
ratifica. -/
example : debeSobreseer ⟨true, homicidio.max, false, false, true, true, false⟩ = true ∧
    debeSobreseer ⟨true, asesinato.max, false, false, true, true, false⟩ = false ∧
    debeSobreseer ⟨true, asesinato.max, false, true, true, true, false⟩ = true := by decide

/-- Art. 607: "Con el sobreseimiento, la o el juzgador revocará toda medida cautelar y de protección, y en el
caso de prisión preventiva, ordenará la inmediata libertad, sin perjuicio de que vuelva a ordenarla si el auto
de sobreseimiento es revocado."

Dice si la prisión preventiva puede seguir. -/
def prisionPuedeSeguir (sobreseido autoRevocado : Bool) : Bool := !sobreseido || autoRevocado

/-- Art. 607: "No se podrá iniciar una investigación penal por los mismos hechos." Rige mientras el auto no se
revoque en apelación. -/
def nuevaInvestigacionPermitida (mismosHechos sobreseido autoRevocado : Bool) : Bool :=
  !(mismosHechos && sobreseido) || autoRevocado

/-- La calificación de la denuncia o acusación al sobreseer. -/
inductive CalificacionDeDenuncia where
  | sinTacha
  | temeraria
  | maliciosa
  deriving Repr, DecidableEq

/-- Art. 606: "El condenado por temeridad pagará las costas judiciales, así como la reparación integral que
corresponda." En centavos. -/
def pagoPorTemeridad (costas reparacion : Nat) : CalificacionDeDenuncia → Nat
  | .temeraria => costas + reparacion
  | _ => 0

/-- Art. 606: si la denuncia o acusación se califica de maliciosa, quien obtiene el sobreseimiento "podrá iniciar
la acción penal respectiva." El delito es el del Art. 271. -/
def cabeAccionPorDenunciaMaliciosa (sobreseido : Bool) (c : CalificacionDeDenuncia) : Bool :=
  sobreseido && c == .maliciosa

/-! ## Arts. 617, 619, 620 y 623: juicio y decisión -/

/-- Art. 617: el tribunal puede recibir pruebas no ofrecidas a tiempo, "A petición de las partes", con dos
requisitos. Numeral 1: "Que quien solicite, justifique no conocer su existencia sino hasta ese momento."
Numeral 2: "Que la prueba solicitada sea relevante para el proceso." -/
def pruebaTardiaProcede (pideUnaParte noLaConocia relevante : Bool) : Bool :=
  pideUnaParte && noLaConocia && relevante

/-- Una prueba no anunciada solo llega al juicio por el Art. 617, y ni así vale si se obtuvo violando
derechos. -/
def pruebaAdmitidaEnJuicio (e : ElementoDePrueba) (tardiaProcede : Bool) : Bool :=
  valeComoPrueba { e with anunciadaEnPreparatoria := e.anunciadaEnPreparatoria || tardiaProcede }

theorem tardia_no_sana_ilicita (e : ElementoDePrueba) (t : Bool) (h : e.obtenidaConViolacion = true) :
    pruebaAdmitidaEnJuicio e t = false := by simp [pruebaAdmitidaEnJuicio, valeComoPrueba, h]

example : pruebaAdmitidaEnJuicio ⟨false, true, false, false, false⟩ false = false ∧
    pruebaAdmitidaEnJuicio ⟨false, true, false, false, false⟩ (pruebaTardiaProcede true true true) = true := by
  decide

/-- Lo que decide el tribunal. -/
inductive DecisionDelTribunal where
  | condena
  | inocencia
  | medidaDeSeguridad
  deriving Repr, DecidableEq

/-- Art. 619, numeral 6: si se excluye la culpabilidad por las causas del Código, "el juzgador dispondrá la medida
de seguridad apropiada, siempre que se ha probado la existencia de la infracción."

La culpabilidad se excluye con las causas del Art. 35. La medida de seguridad es la del trastorno mental
(Arts. 36 y 76); por error de prohibición invencible no hay perturbación que tratar y se ratifica la
inocencia (I-540). -/
def decisionDelTribunal (infraccionProbada participacionProbada : Bool) (e : ErrorDeProhibicion)
    (c : Capacidad) : DecisionDelTribunal :=
  if infraccionProbada && participacionProbada then
    if e == .invencible then .inocencia
    else if c == .anulada then .medidaDeSeguridad
    else .condena
  else .inocencia

/-- Hay condena solo si se probó la infracción y la persona es culpable en el sentido de los Arts. 34 y 35. -/
theorem condena_iff_culpable (i p : Bool) (e : ErrorDeProhibicion) (c : Capacidad) :
    decisionDelTribunal i p e c = .condena ↔ i = true ∧ p = true ∧ culpable e c = true := by
  cases i <;> cases p <;> cases e <;> cases c <;> decide

/-- Art. 619, numeral 5: al ratificar la inocencia, el tribunal dispone la libertad inmediata y "La orden de
libertad procederá inmediatamente incluso si no se ha ejecutoriado la sentencia o se han interpuesto recursos."

La ejecutoria no cambia el resultado, por eso el argumento no se usa. -/
def saleTrasLaDecision (d : DecisionDelTribunal) (_ejecutoriada : Bool) : Bool := d == .inocencia

theorem absuelto_sale_sin_ejecutoria (b : Bool) : saleTrasLaDecision .inocencia b = true := rfl

/-- Art. 620: "El tribunal deberá determinar con precisión el tiempo de la condena; de igual modo deberá
determinar el cumplimiento de las penas de restricción de los derechos de propiedad, en caso de existir."

Art. 623: "El tribunal deberá determinar con precisión el tiempo de la condena". Repite el Art. 620.

`diasDePena` y `multa` son `none` si la sentencia no los fija. -/
def condenaDeterminada (diasDePena : Option Nat) (hayPenaDePropiedad : Bool) (multa : Option Nat) : Bool :=
  diasDePena.isSome && (!hayPenaDePropiedad || multa.isSome)

/-- Una pena legal según el Art. 53 siempre tiene el tiempo que piden los Arts. 620 y 623. -/
theorem pena_legal_determinada (r : Rango) (a g : Nat) (d : Option Nat) (h : penaLegal r a g d = true) :
    condenaDeterminada d false none = true := by
  cases d with
  | none => simp [penaLegal] at h
  | some _ => rfl

/-! ## Art. 628: reparación en la sentencia -/

/-- Art. 628, numeral 3: "La obligación de reparar monetariamente a la víctima tendrá prelación frente a la multa,
comiso y a otras obligaciones de la persona responsable penalmente."

Art. 628, numeral 2: si la víctima ya fue reparada por una acción constitucional, el juez "se abstendrá de aplicar
las formas de reparación determinadas judicialmente."

Con `bienes` en centavos, lo que se paga por reparación y por multa. -/
def pagoConPrelacion (bienes reparacion multa : Nat) (yaReparada : Bool) : Nat × Nat :=
  let debida := if yaReparada then 0 else reparacion
  (min bienes debida, min (bienes - debida) multa)

/-- Solo se cobra multa cuando la reparación quedó pagada completa. -/
theorem multa_despues_de_reparar (b r m : Nat) (h : 0 < (pagoConPrelacion b r m false).2) :
    (pagoConPrelacion b r m false).1 = r := by
  simp only [pagoConPrelacion, Bool.false_eq_true, ↓reduceIte] at h ⊢
  omega

/-- Con US$ 1.000 en bienes, US$ 800 de reparación y US$ 500 de multa, la multa recibe US$ 200. -/
example : pagoConPrelacion 100000 80000 50000 false = (80000, 20000) ∧
    pagoConPrelacion 100000 80000 50000 true = (0, 50000) := by decide

/-! ## Art. 631: condiciones de la suspensión de la pena -/

/-- Las diez condiciones, en el orden del Art. 631. -/
inductive CondicionDeSuspension where
  | residirEnLugarDeterminado
  | abstenerseDeLugaresOPersonas
  /-- Art. 631, numeral 3: "No salir del país sin previa autorización de la o el juez de garantías
  penitenciarias." -/
  | noSalirSinAutorizacion
  | tratamiento
  | trabajo
  | programaEducativo
  /-- Art. 631, numeral 7: "Reparar los daños o pagar una determinada suma a la víctima a título de reparación
  integral o garantizar debidamente su pago." -/
  | repararOGarantizar
  | presentarse
  | noReincidir
  /-- Art. 631, numeral 10: "No tener instrucción fiscal por nuevo delito." -/
  | sinNuevaInstruccion
  deriving Repr, DecidableEq

def condicionesDeSuspension : List CondicionDeSuspension :=
  [.residirEnLugarDeterminado, .abstenerseDeLugaresOPersonas, .noSalirSinAutorizacion, .tratamiento,
    .trabajo, .programaEducativo, .repararOGarantizar, .presentarse, .noReincidir, .sinNuevaInstruccion]

/-- Art. 631: durante el período de suspensión la persona "cumplirá con las siguientes condiciones". Son las diez,
y el Art. 632 ejecuta la pena si falta cualquiera. -/
def estadoSegunCondiciones (incumplidas : List CondicionDeSuspension) (periodoTerminado : Bool) :
    EstadoDeLaCondena :=
  estadoTrasSuspension (condicionesDeSuspension.map (fun c => !incumplidas.contains c)) false periodoTerminado

/-- Incumplir una sola de las diez lleva a la ejecución de la pena. -/
theorem cualquier_condicion_ejecuta (c : CondicionDeSuspension) (t : Bool) :
    estadoSegunCondiciones [c] t = .seEjecuta := by
  cases c <;> cases t <;> decide

example : estadoSegunCondiciones [] true = .extinguida ∧ estadoSegunCondiciones [] false = .suspendida := by
  decide

/-! ## Arts. 638 y 639: resultado del abreviado -/

inductive ResultadoAbreviado where
  | penaAcordada (dias : Nat)
  | tramiteOrdinario
  deriving Repr, DecidableEq

/-- Art. 638: si la calificación, la pena y la reparación acordadas "son razonables y obran elementos de convicción
suficientes, dispondrá en la sentencia la aplicación de la pena acordada y la forma de reparación."

Art. 639: si el acuerdo no reúne los requisitos, vulnera derechos o se aparta de la Constitución, "lo rechazará y
ordenará que el proceso penal se sustancie en trámite ordinario." -/
def resolverAbreviado (penaMaximaDias : Nat) (excluido razonable elementosSuficientes vulneraDerechos : Bool)
    (acordada : Nat) : ResultadoAbreviado :=
  if abreviadoProcede penaMaximaDias excluido && razonable && elementosSuficientes && !vulneraDerechos then
    .penaAcordada acordada
  else .tramiteOrdinario

/-- Un acuerdo sobre un homicidio (hasta trece años) siempre vuelve al trámite ordinario. -/
theorem homicidio_sin_abreviado (e r s v : Bool) (p : Nat) :
    resolverAbreviado homicidio.max e r s v p = .tramiteOrdinario := by
  have h : abreviadoProcede homicidio.max e = false := by cases e <;> decide
  simp [resolverAbreviado, h]

/-- Art. 639: "El acuerdo no podrá ser prueba dentro del procedimiento ordinario." Se descarta como las versiones
previas del Art. 454. -/
theorem acuerdo_rechazado_no_es_prueba (a p t v : Bool) :
    valeComoPrueba ⟨a, p, t, v, true⟩ = false := by simp [valeComoPrueba]

end LeyesEcuador.COIP
