import LeyesEcuador.COIP.COIPAgravantesOportunidad

/-!
# Ámbito, conducta, justificación y participación (COIP, Arts. 10 a 42)

Autor: Daniel Sánchez

Las condiciones de la parte general que deciden si hay infracción y quién responde: dónde y con qué
fuente rige el Código (Arts. 14 y 17), qué excluye la conducta (Art. 24), la omisión de quien es
garante (Arts. 23 y 28), el error de tipo (Arts. 27 y 28.1), las causas de justificación (Arts. 29,
30, 30.1, 30.2, 32 y 33), la culpabilidad (Arts. 34 y 35), el desistimiento (Art. 40) y la
participación (Arts. 41 y 42).

Los hechos (si hubo agresión, si el error era vencible) son datos que aprecia el juez. Aquí queda
cómo se combinan y qué pena resulta, con las reglas de `Penas.lean` y `Responsabilidad.lean`.
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 10, 14 y 17: lugares autorizados, territorio y fuente de los delitos -/

/-- Art. 10: "Se prohíbe cualquier forma de privación de libertad en instalaciones o lugares no
autorizados legalmente, así como toda forma de arresto, coerción o privación de libertad derivada de
procedimientos disciplinarios administrativos." -/
def privacionPermitida (lugarAutorizado disciplinaAdministrativa : Bool) : Bool :=
  lugarAutorizado && !disciplinaAdministrativa

/-- Un arresto disciplinario es ilegal aunque se cumpla en un lugar autorizado. -/
theorem arresto_disciplinario_prohibido (l : Bool) : privacionPermitida l true = false := by
  cases l <;> rfl

/-- Dónde se cometió la infracción, según el Art. 14. -/
inductive LugarInfraccion where
  | territorioNacional
  | naveODeBanderaEcuatoriana
  | extranjero
  deriving Repr, DecidableEq

/-- Lo que se mira de una infracción cometida fuera del país. -/
structure HechoExterior where
  /-- Art. 14, numeral 2, literal a: "Cuando la infracción produzca efectos en el Ecuador o en los
  lugares sometidos a su jurisdicción." -/
  efectosEnElEcuador : Bool
  victimaEcuatoriana : Bool
  /-- Art. 14, numeral 2, literal b: la infracción contra personas ecuatorianas cuenta si "no ha sido
  juzgada en el país donde se la cometió." -/
  juzgadaDondeSeCometio : Bool
  /-- Art. 14, numeral 2, literal c: "Cuando la infracción penal es cometida por las o los servidores
  públicos mientras desempeñan sus funciones o gestiones oficiales." -/
  servidorEnFunciones : Bool
  bienDeDerechoInternacional : Bool
  /-- Art. 14, numeral 2, literal d: "siempre que no se haya iniciado su juzgamiento en otra
  jurisdicción." -/
  juzgamientoIniciadoEnOtra : Bool
  /-- Art. 14, numeral 2, literal e: "Cuando las infracciones constituyen graves violaciones a los
  derechos humanos". -/
  graveViolacion : Bool
  /-- Art. 14, numeral 4: los servidores de las Fuerzas Armadas en el extranjero, "sobre la base del
  principio de reciprocidad." -/
  militarConReciprocidad : Bool
  deriving Repr, DecidableEq

/-- Art. 14, numeral 1: "Toda infracción cometida dentro del territorio nacional."

Art. 14, numeral 3: "Las infracciones cometidas a bordo de naves o aeronaves militares o mercantes de
bandera o matrícula ecuatoriana."

Fuera de esos dos lugares basta uno de los casos del numeral 2 o el del numeral 4. -/
def rigeElCOIP (l : LugarInfraccion) (h : HechoExterior) : Bool :=
  match l with
  | .territorioNacional | .naveODeBanderaEcuatoriana => true
  | .extranjero =>
    h.efectosEnElEcuador || (h.victimaEcuatoriana && !h.juzgadaDondeSeCometio) ||
      h.servidorEnFunciones || (h.bienDeDerechoInternacional && !h.juzgamientoIniciadoEnOtra) ||
      h.graveViolacion || h.militarConReciprocidad

/-- Un robo a una persona ecuatoriana en otro país, ya juzgado allá, queda fuera del Código; si no se
juzgó, entra. El delito de un servidor público en funciones entra en los dos casos. -/
example : rigeElCOIP .extranjero ⟨false, true, true, false, false, false, false, false⟩ = false ∧
    rigeElCOIP .extranjero ⟨false, true, false, false, false, false, false, false⟩ = true ∧
    rigeElCOIP .extranjero ⟨false, true, true, true, false, false, false, false⟩ = true := by decide

/-- La norma que tipifica una conducta. -/
inductive FuenteDelTipo where
  | coip
  | ninezYAdolescencia
  | usuariosYConsumidores
  | otraNorma
  deriving Repr, DecidableEq

/-- Art. 17: "Se considerarán exclusivamente como infracciones penales las tipificadas en este
Código."

Art. 17: lo que otras normas prevén como delito o pena no tiene validez, "salvo en materia de niñez y
adolescencia, y en materia de usuarios y consumidores." -/
def tipoPenalValido : FuenteDelTipo → Bool
  | .otraNorma => false
  | _ => true

/-! ## Arts. 23, 24 y 28: conducta y omisión -/

/-- Art. 24: "No son penalmente relevantes los resultados dañosos o peligrosos resultantes de fuerza
física irresistible, movimientos reflejos o estados de plena inconciencia, debidamente comprobados." -/
inductive ExclusionDeConducta where
  | fuerzaFisicaIrresistible
  | movimientoReflejo
  | plenaInconciencia
  deriving Repr, DecidableEq

/-- La conducta es relevante salvo que se compruebe una de las tres causas del Art. 24. -/
def conductaRelevante (causa : Option ExclusionDeConducta) (comprobada : Bool) : Bool :=
  !(causa.isSome && comprobada)

/-- Art. 28: "Se encuentra en posición de garante la persona que tiene una obligación legal o
contractual de cuidado o custodia de la vida, salud, libertad e integridad personal del titular del
bien jurídico y ha provocado o incrementado precedentemente un riesgo que resulte determinante en la
afectación de un bien jurídico."

Las dos condiciones van unidas por "y": el deber sin riesgo previo no basta. -/
def esGarante (obligacionDeCuidado riesgoPrevioDeterminante : Bool) : Bool :=
  obligacionDeCuidado && riesgoPrevioDeterminante

/-- Art. 23: "No impedir un acontecimiento, cuando se tiene la obligación jurídica de impedirlo,
equivale a ocasionarlo."

Art. 28: la omisión dolosa es la de quien "deliberadamente, prefiere no evitar un resultado material
típico, cuando se encuentra en posición de garante." -/
def omisionDolosa (deliberada obligacionDeCuidado riesgoPrevioDeterminante : Bool) : Bool :=
  deliberada && esGarante obligacionDeCuidado riesgoPrevioDeterminante

/-- El médico de turno que no creó el riesgo no comete omisión dolosa por este artículo, aunque tenga
el deber de cuidado. -/
example : omisionDolosa true true false = false ∧ omisionDolosa true true true = true := by decide

/-! ## Arts. 27 y 28.1: culpa y error de tipo -/

inductive ErrorDeTipo where
  | ninguno
  | vencible
  | invencible
  deriving Repr, DecidableEq

/-- Art. 28.1: "No existe infracción penal cuando, por error o ignorancia invencibles debidamente
comprobados, se desconocen uno o varios de los elementos objetivos del tipo penal."

Art. 28.1: "Si el error es vencible, la infracción persiste y responde por la modalidad culposa del
tipo penal, si aquella existe."

Art. 27: la conducta culposa "es punible cuando se encuentra tipificada como infracción en este
código."

`culposa` es el rango de la modalidad culposa, `none` si el Código no la prevé. El resultado `none`
significa que no hay pena. -/
def penaConErrorDeTipo (dolosa : Rango) (culposa : Option Rango) : ErrorDeTipo → Option Rango
  | .ninguno => some dolosa
  | .vencible => culposa
  | .invencible => none

/-- Quien mata por un error vencible sobre los hechos responde por el homicidio culposo del Art. 145;
quien se lleva una cosa ajena creyéndola propia no responde, porque no hay hurto culposo. -/
example : penaConErrorDeTipo homicidio (some homicidioCulposo) .vencible = some homicidioCulposo ∧
    penaConErrorDeTipo (hurto false) none .vencible = none := by decide

/-- Art. 28.1: "El error invencible que recae sobre una circunstancia agravante o sobre un hecho que
califique la infracción, impide la apreciación de esta por parte de las juezas y jueces."

Cada agravante viene con un `Bool` que dice si la persona la desconocía por error invencible. -/
def agravantesApreciables (l : List (AgravanteGeneral × Bool)) : List AgravanteGeneral :=
  (l.filter (fun p => !p.2)).map (·.1)

/-- Si la única agravante se desconocía por error invencible, rige el rango del tipo. -/
theorem agravante_desconocida_no_agrava (r : Rango) (a : AgravanteGeneral) :
    penaConAgravantes r 0 (agravantesApreciables [(a, true)]) = r := by
  simp [agravantesApreciables, penaConAgravantes, agravantesVigentes, penaSegunCircunstancias]

/-! ## Arts. 29, 30, 30.1, 30.2, 32 y 33: justificación -/

/-- Los requisitos del estado de necesidad. El daño causado y el que se quiso evitar se comparan en
una misma medida. -/
structure EstadoDeNecesidad where
  /-- Art. 32, numeral 1: "Que el derecho protegido esté en real y actual peligro." -/
  peligroRealYActual : Bool
  danoCausado : Nat
  danoEvitado : Nat
  /-- Art. 32, numeral 3: "Que no haya otro medio practicable y menos perjudicial para defender el
  derecho." -/
  sinOtroMedio : Bool
  deriving Repr, DecidableEq

/-- Art. 32, numeral 2: "Que el resultado del acto de protección no sea mayor que la lesión o daño que
se quiso evitar." Un daño igual todavía justifica. -/
def EstadoDeNecesidad.justifica (e : EstadoDeNecesidad) : Bool :=
  e.peligroRealYActual && decide (e.danoCausado ≤ e.danoEvitado) && e.sinOtroMedio

/-- Los requisitos de la legítima defensa. -/
structure LegitimaDefensa where
  /-- Art. 33, numeral 1: "Agresión actual e ilegítima." -/
  agresionActualEIlegitima : Bool
  /-- Art. 33, numeral 2: "Necesidad racional de la defensa." -/
  necesidadRacional : Bool
  /-- Art. 33, numeral 3: "Falta de provocación suficiente por parte de quien actúa en defensa del
  derecho." -/
  sinProvocacion : Bool
  deriving Repr, DecidableEq

/-- Art. 33: existe legítima defensa en defensa de cualquier derecho, "siempre y cuando concurran los
siguientes requisitos". Hacen falta los tres. -/
def LegitimaDefensa.justifica (d : LegitimaDefensa) : Bool :=
  d.agresionActualEIlegitima && d.necesidadRacional && d.sinProvocacion

/-- Art. 30.1, numeral 1: "Que se realice en actos de servicio o como consecuencia del mismo".

Art. 30.1, numeral 3: "Que exista amenaza o peligro inminente de muerte o lesiones graves, para sí o
para terceros, en los casos en los que se recurra al arma de fuego con munición letal."

Vale para la Policía Nacional, las Fuerzas Armadas y el cuerpo de vigilancia penitenciaria. El
numeral 2 (los principios del uso legítimo de la fuerza) se recibe como dato. -/
def cumplimientoDelDeber (actoDeServicio principiosDeLaFuerza municionLetal peligroInminente : Bool) :
    Bool :=
  actoDeServicio && principiosDeLaFuerza && (!municionLetal || peligroInminente)

/-- El peligro inminente solo se exige con munición letal. -/
example : cumplimientoDelDeber true true false false = true ∧
    cumplimientoDelDeber true true true false = false := by decide

/-- Art. 30.2: para las entidades complementarias de seguridad ciudadana hay cumplimiento del deber
"siempre y cuando se reúnan todos los siguientes requisitos": el acto de servicio y los tres de la
defensa.

Art. 30.2, numeral 3: "Necesidad racional de la defensa de la vida propia o de la de terceros". Más
estrecho que el Art. 33, que protege cualquier derecho.

Art. 30.2, numeral 4: "Falta de provocación suficiente por parte de quien actúa en defensa de un
derecho." -/
def cumplimientoDeComplementarias (actoDeServicio defensaDeLaVida : Bool) (d : LegitimaDefensa) :
    Bool :=
  actoDeServicio && defensaDeLaVida && d.justifica

/-- Para un agente de una entidad complementaria el Art. 30.2 no agrega nada a la legítima defensa:
quien cumple sus requisitos ya estaba justificado por el Art. 33. -/
theorem complementarias_ya_en_legitima_defensa (s v : Bool) (d : LegitimaDefensa)
    (h : cumplimientoDeComplementarias s v d = true) : d.justifica = true := by
  simp only [cumplimientoDeComplementarias, Bool.and_eq_true] at h
  exact h.2

/-- El Art. 30.1 sí amplía: la policía puede quedar justificada sin que haya una agresión. -/
theorem policia_sin_agresion_previa :
    cumplimientoDelDeber true true false false = true ∧
      cumplimientoDeComplementarias true true ⟨false, true, true⟩ = false := by decide

/-- Las causas que excluyen la antijuridicidad. -/
inductive Justificacion where
  | necesidad (e : EstadoDeNecesidad)
  | defensa (d : LegitimaDefensa)
  | ordenLegitima (expresaYDeAutoridadCompetente comprobada : Bool)
  | deberLegal (cumplido comprobado : Bool)
  deriving Repr, DecidableEq

/-- Art. 30: "No existe infracción penal cuando la conducta típica se encuentra justificada por estado
de necesidad o legítima defensa."

Art. 30: "Tampoco existe infracción penal cuando se actúa en cumplimiento de una orden legítima y
expresa de autoridad competente o de un deber legal, debidamente comprobados." -/
def Justificacion.excluye : Justificacion → Bool
  | .necesidad e => e.justifica
  | .defensa d => d.justifica
  | .ordenLegitima e c => e && c
  | .deberLegal d c => d && c

/-- Art. 29: la conducta es antijurídica si llega a "amenazar o lesionar, sin justa causa, un bien
jurídico protegido por este Código." -/
def antijuridica (amenazaOLesiona : Bool) (j : Option Justificacion) : Bool :=
  amenazaOLesiona && !(j.elim false Justificacion.excluye)

/-- Romper una puerta para salvar una vida está justificado; causar un daño mayor que el evitado, no. -/
example : antijuridica true (some (.necesidad ⟨true, 1, 10, true⟩)) = false ∧
    antijuridica true (some (.necesidad ⟨true, 11, 10, true⟩)) = true := by decide

/-! ## Arts. 18, 34 y 35: culpabilidad e infracción -/

/-- Art. 34: para responder, la persona "deberá ser imputable y actuar con conocimiento de la
antijuridicidad de su conducta."

Art. 35: "No existe responsabilidad penal en los casos de error de prohibición invencible y trastorno
mental, debidamente comprobados." -/
def culpable (e : ErrorDeProhibicion) (c : Capacidad) : Bool :=
  e != .invencible && c != .anulada

/-- Las dos causas del Art. 35 son exactamente los casos en que los Arts. 35.1 y 36 dejan a la persona
sin pena. -/
theorem culpable_si_hay_pena (r : Rango) (e : ErrorDeProhibicion) (c : Capacidad) :
    culpable e c = ((penaConError r e).isSome && (penaPorCapacidad r c).isSome) := by
  cases e <;> cases c <;> rfl

/-- Art. 18: infracción penal es "la conducta típica, antijurídica y culpable cuya sanción se encuentra
prevista en este Código." -/
def hayInfraccionPenal (fuente : FuenteDelTipo) (tipica antijuridica culpable : Bool) : Bool :=
  tipoPenalValido fuente && tipica && antijuridica && culpable

/-- Con legítima defensa completa no hay infracción, sea cual sea el tipo. -/
theorem defensa_excluye_infraccion (f : FuenteDelTipo) (t a c : Bool) (d : LegitimaDefensa)
    (h : d.justifica = true) :
    hayInfraccionPenal f t (antijuridica a (some (.defensa d))) c = false := by
  simp [hayInfraccionPenal, antijuridica, Justificacion.excluye, h]

/-! ## Arts. 40, 41 y 42: desistimiento y participación -/

/-- Art. 40: "Quedará exenta de responsabilidad penal por la infracción tentada, la persona que
voluntariamente evita su consumación, al desistir de la ejecución ya iniciada o al impedir la
producción del resultado, sin perjuicio de la responsabilidad por los actos ejecutados."

Devuelve la pena por la tentativa (Art. 39) y la que corresponde a los actos ya ejecutados, si son
delito por sí mismos. -/
def penaTrasDesistir (desisteVoluntariamente : Bool) (consumado : Nat) (actosEjecutados : Option Nat) :
    Option Rango × Option Nat :=
  (if desisteVoluntariamente then none else some (penaTentativa consumado), actosEjecutados)

/-- Quien desiste de matar después de herir no responde por la tentativa, pero sí por las lesiones. -/
example : penaTrasDesistir true homicidio.min (some (anios 1)) = (none, some (anios 1)) := by decide

/-- Art. 41: "Las circunstancias o condiciones que limitan o agravan la responsabilidad penal de una
autora, de un autor o cómplice no influyen en la situación jurídica de los demás partícipes en la
infracción penal."

Cada partícipe es un par: sus atenuantes y sus agravantes. La pena se calcula por separado. -/
def penasDeParticipes (r : Rango) (l : List (Nat × Nat)) : List Rango :=
  l.map (fun p => penaSegunCircunstancias r p.1 p.2)

/-- En un delito de tres a seis años cometido entre dos, la agravante de uno no sube la pena del otro, que tiene dos atenuantes. -/
example : penasDeParticipes (rangoAnios 3 6) [(0, 1), (2, 0)] =
    [⟨anios 8, anios 8⟩, ⟨anios 2, anios 2⟩] := by decide

/-- Las modalidades de autoría del Art. 42. -/
inductive ModalidadAutoria where
  /-- Art. 42, numeral 1, literal a: "Quienes cometan la infracción de una manera directa e
  inmediata." -/
  | directa
  /-- Art. 42, numeral 1, literal b: "Quienes no impidan o procuren impedir que se evite su ejecución
  teniendo el deber jurídico de hacerlo." -/
  | omisionDelDeber
  /-- Art. 42, numeral 2, literal a: quien instiga responde "cuando se demuestre que tal acción ha
  determinado su comisión." -/
  | instigacion (determinoLaComision : Bool)
  /-- Art. 42, numeral 2, literal b: "Quienes ordenen la comisión de la infracción valiéndose de otra u
  otras personas, imputables o no". -/
  | orden
  /-- Art. 42, numeral 2, literal c: quienes "obliguen a un tercero a cometer la infracción, aunque no
  pueda calificarse como irresistible la fuerza empleada con dicho fin." -/
  | coaccion
  /-- Art. 42, numeral 2, literal d: "Quienes ejerzan un poder de mando en la organización
  delictiva." -/
  | mando
  /-- Art. 42, numeral 3: es coautor quien practica "algún acto sin el cual no habría podido perpetrarse
  la infracción." -/
  | coautoria (actoIndispensable : Bool)
  deriving Repr, DecidableEq

def ModalidadAutoria.esAutor : ModalidadAutoria → Bool
  | .instigacion d => d
  | .coautoria i => i
  | _ => true

/-- La pena de quien participa, si la del autor es `p`: el autor la recibe entera, sea cual sea la
modalidad, y quien ayudó sin un acto indispensable responde como cómplice (Art. 43). El consejo que no
determinó la comisión no tiene pena por el Art. 42. -/
def penaDeQuienParticipa (m : ModalidadAutoria) (p : Nat) : Option Rango :=
  if m.esAutor then some ⟨p, p⟩
  else match m with
    | .coautoria _ => some (penaComplice p)
    | _ => none

/-- El que ordena la muerte recibe la pena entera; el que presta una ayuda prescindible, de un tercio
a la mitad. -/
example : penaDeQuienParticipa .orden (anios 12) = some ⟨anios 12, anios 12⟩ ∧
    penaDeQuienParticipa (.coautoria false) (anios 12) = some ⟨anios 4, anios 6⟩ ∧
    penaDeQuienParticipa (.instigacion false) (anios 12) = none := by decide

end LeyesEcuador.COIP
