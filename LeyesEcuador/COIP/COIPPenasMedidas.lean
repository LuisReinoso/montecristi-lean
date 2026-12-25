import LeyesEcuador.COIP.COIPParteGeneral

/-!
# Atenuantes, persona jurídica, inhabilitación, extinción de la pena y reparación (COIP, Arts. 12 a 77)

Autor: Daniel Sánchez

Las listas cerradas y las condiciones de la parte general que cambian una pena o sus efectos: los
derechos que dependen de la condena (Art. 12), las atenuantes (Art. 45) y las agravantes específicas
(Art. 48), la responsabilidad de la persona jurídica (Arts. 49, 50 y 71), la pena determinada
(Art. 53), la interdicción (Art. 56), las penas no privativas (Arts. 60, 62 y 65), la extinción de la
pena y el perdón (Arts. 72 y 73), el internamiento (Art. 76) y los bienes que responden por la
reparación (Art. 77).

Las cuentas de la pena son las del Art. 44 (`penaSegunCircunstancias`).
-/

namespace LeyesEcuador.COIP

/-! ## Art. 12: derechos que dependen de la condena o del riesgo -/

/-- Art. 12, numeral 8: "la persona privada de libertad por medidas cautelares personales tiene derecho
al sufragio. Se suspenderá para aquellas personas que tengan sentencia condenatoria ejecutoriada." -/
def conservaElSufragio (condenaEjecutoriada : Bool) : Bool := !condenaEjecutoriada

/-- Art. 12, numeral 14: la pérdida de la visita no se usa como sanción, "salvo en aquellos casos en que
el contacto represente un riesgo para la persona privada de libertad o para la o el visitante." -/
def puedePerderLaVisita (riesgoParaElPreso riesgoParaElVisitante : Bool) : Bool :=
  riesgoParaElPreso || riesgoParaElVisitante

/-- Art. 12, numeral 15: la persona "cuando cumpla la condena, reciba amnistía o indulto o se revoque la
medida cautelar, será liberada inmediatamente, siendo necesario para ello únicamente la presentación de
la orden de excarcelación emitida por la autoridad competente." -/
def debeSerLiberada (penaPendiente : Nat) (amnistiaOIndulto medidaRevocada ordenPresentada : Bool) :
    Bool :=
  ordenPresentada && (decide (penaPendiente = 0) || amnistiaOIndulto || medidaRevocada)

/-- Con la prisión preventiva descontada (Art. 59), quien ya cumplió la pena impuesta sale con la sola
orden. -/
example : debeSerLiberada (penaPorCumplir (anios 1) (anios 1)) false false true = true := by decide

/-! ## Arts. 45 y 48: atenuantes y agravantes específicas -/

/-- Las atenuantes del Art. 45. El numeral 8 está sin texto en la copia vigente. -/
inductive Atenuante where
  /-- Art. 45, numeral 1: "Cometer infracciones penales contra la propiedad sin violencia, bajo la
  influencia de circunstancias económicas apremiantes." -/
  | apremioEconomico
  /-- Art. 45, numeral 2: "Actuar la persona infractora por temor intenso o bajo violencia." -/
  | temorOViolencia
  /-- Art. 45, numeral 3: "Intentar, en forma voluntaria anular o disminuir las consecuencias de la
  infracción o brindar auxilio y ayuda inmediatos a la víctima por parte de la persona infractora." -/
  | auxilioALaVictima
  /-- Art. 45, numeral 4: "Reparar de forma voluntaria el daño o indemnizar integralmente a la
  víctima." -/
  | reparacionVoluntaria
  /-- Art. 45, numeral 5: "Presentarse en forma voluntaria a las autoridades de justicia, pudiendo haber
  eludido su acción por fuga u ocultamiento." -/
  | presentacionVoluntaria
  /-- Art. 45, numeral 6: "Colaborar eficazmente con las autoridades en la investigación de la
  infracción." -/
  | colaboracionEficaz
  /-- Art. 45, numeral 7, literal a: la confesión de la persona jurídica, antes de la formulación de
  cargos o durante la instrucción, "siempre que no haya conocido formalmente sobre su inicio." -/
  | confesionJuridica
  /-- Art. 45, numeral 7, literal b: "Colaborar con la investigación aportando elementos y pruebas, nuevas
  y decisivas". -/
  | colaboracionJuridica
  /-- Art. 45, numeral 7, literal c: "Reparar integralmente los daños producidos por la comisión del
  delito, antes de la etapa de juicio." -/
  | reparacionJuridica
  /-- Art. 45, numeral 7, literal d: "Haber implementado, antes de la comisión del delito, sistemas de
  integridad, normas, programas y/o políticas de cumplimiento, prevención, dirección y/o supervisión". -/
  | sistemaDeIntegridad
  deriving Repr, DecidableEq

/-- Art. 45, numeral 7: las cuatro últimas son "circunstancias atenuantes de la responsabilidad penal de
las personas jurídicas"; las seis primeras, de las personas naturales. -/
def Atenuante.valePara (juridica : Bool) : Atenuante → Bool
  | .confesionJuridica | .colaboracionJuridica | .reparacionJuridica | .sistemaDeIntegridad => juridica
  | _ => !juridica

/-- Número de atenuantes distintas que valen para la persona. La misma atenuante no se cuenta dos
veces. -/
def contarAtenuantes (juridica : Bool) (l : List Atenuante) : Nat :=
  (l.eraseDups.filter (·.valePara juridica)).length

/-- La pena de una persona natural con las atenuantes del Art. 45 y las agravantes del Art. 47. -/
def penaConCircunstancias (r : Rango) (at_ : List Atenuante) (ag : List AgravanteGeneral) : Rango :=
  penaConAgravantes r (contarAtenuantes false at_) ag

/-- Quien repara y se presenta tiene dos atenuantes y baja del mínimo; repetir la misma no alcanza, y
una atenuante de persona jurídica no le sirve a la natural. -/
example : penaConCircunstancias (rangoAnios 3 5) [.reparacionVoluntaria, .presentacionVoluntaria] [] =
      ⟨anios 2, anios 2⟩ ∧
    penaConCircunstancias (rangoAnios 3 5) [.reparacionVoluntaria, .reparacionVoluntaria] [] =
      rangoAnios 3 5 ∧
    penaConCircunstancias (rangoAnios 3 5) [.reparacionVoluntaria, .sistemaDeIntegridad] [] =
      rangoAnios 3 5 := by decide

/-- El bien jurídico, para saber si rige el Art. 48. -/
inductive BienLesionado where
  | integridadSexualYReproductiva
  | integridadPersonal
  | libertadPersonal
  | otro
  deriving Repr, DecidableEq

/-- Las nueve agravantes del Art. 48, por numeral. -/
inductive AgravanteEspecifica where
  | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8 | n9
  deriving Repr, DecidableEq

/-- Art. 48: "Para las infracciones contra la integridad sexual y reproductiva, la integridad y la
libertad personal, además de las previstas en el artículo precedente, son circunstancias agravantes
específicas las siguientes". Fuera de esos tres grupos no cuentan. -/
def agravantesDelCaso (b : BienLesionado) (generales : List AgravanteGeneral)
    (especificas : List AgravanteEspecifica) : Nat :=
  agravantesVigentes generales + if b == .otro then 0 else especificas.length

/-- Art. 48, numeral 9: "Conocer a la víctima con anterioridad a la comisión de la infracción." Basta
para el máximo aumentado en un tercio en un delito contra la libertad personal; en un robo no pesa. -/
example :
    penaSegunCircunstancias (rangoAnios 5 7) 0 (agravantesDelCaso .libertadPersonal [] [.n9]) =
      ⟨anios 7 + anios 7 / 3, anios 7 + anios 7 / 3⟩ ∧
    penaSegunCircunstancias (rangoAnios 5 7) 0 (agravantesDelCaso .otro [] [.n9]) =
      rangoAnios 5 7 := by decide

/-! ## Arts. 49, 50 y 71: la persona jurídica -/

/-- Qué pasó con la persona natural que actuó por la jurídica. -/
inductive SuertePersonaNatural where
  | condenada
  | noIdentificada
  | fallecida
  | profuga
  | sobreseida
  | responsabilidadExtinguida
  deriving Repr, DecidableEq

/-- Art. 49: las personas jurídicas "de derecho privado son penalmente responsables por los delitos
cometidos para beneficio propio o de sus asociados", por quienes la controlan, administran, representan
o actúan bajo sus órdenes.

Art. 49: "No hay lugar a la determinación de la responsabilidad penal de la persona jurídica, cuando el
delito se comete por cualquiera de las personas naturales indicadas en el inciso primero, en beneficio
de un tercero ajeno a la persona jurídica."

Art. 50: la responsabilidad no se extingue "porque dichas personas han fallecido o eludido la acción de
la justicia; porque se extinga la responsabilidad penal de las personas naturales, o se dicte
sobreseimiento." Por eso la suerte de la persona natural no se usa. -/
def respondePersonaJuridica (derechoPrivado previstoEnElTipo autorVinculado beneficioPropioODeAsociados :
    Bool) (_natural : SuertePersonaNatural) : Bool :=
  derechoPrivado && previstoEnElTipo && autorVinculado && beneficioPropioODeAsociados

/-- La responsabilidad de la persona jurídica es la misma sea cual sea la suerte de la natural. -/
theorem juridica_independiente (d p a b : Bool) (n m : SuertePersonaNatural) :
    respondePersonaJuridica d p a b n = respondePersonaJuridica d p a b m := rfl

/-- Los once requisitos mínimos del sistema de integridad, en el orden del Art. 49. -/
inductive RequisitoIntegridad where
  | identificacionDeRiesgos
  | controlesConResponsables
  | supervisionContinua
  | gestionFinanciera
  | canalDeDenuncias
  | codigoDeEtica
  | capacitacion
  | investigacionInterna
  | informarAlEncargado
  | normasDisciplinarias
  | conocerAlCliente
  deriving Repr, DecidableEq

def requisitosDeIntegridad : List RequisitoIntegridad :=
  [.identificacionDeRiesgos, .controlesConResponsables, .supervisionContinua, .gestionFinanciera,
    .canalDeDenuncias, .codigoDeEtica, .capacitacion, .investigacionInterna, .informarAlEncargado,
    .normasDisciplinarias, .conocerAlCliente]

/-- Art. 49: los sistemas de integridad "deberán incorporar los siguientes requisitos mínimos". Sin los
once, y puestos antes del delito, no hay atenuante del Art. 45, numeral 7, literal d. -/
def sistemaDeIntegridadAtenua (implantados : List RequisitoIntegridad) (antesDelDelito : Bool) : Bool :=
  antesDelDelito && requisitosDeIntegridad.all implantados.contains

/-- Quitar uno solo de los once requisitos deja sin atenuante a la persona jurídica. -/
theorem un_requisito_menos (q : RequisitoIntegridad) :
    sistemaDeIntegridadAtenua (requisitosDeIntegridad.erase q) true = false ∧
      sistemaDeIntegridadAtenua requisitosDeIntegridad true = true := by
  cases q <;> decide

/-- Las penas de la persona jurídica, en el orden del Art. 71. -/
inductive PenaPersonaJuridica where
  | multa
  | comiso
  | clausura (definitiva : Bool)
  | actividadesEnBeneficioDeLaComunidad
  | remediacionAmbiental
  | disolucion
  | prohibicionDeContratar (definitiva : Bool)
  deriving Repr, DecidableEq

/-- Art. 71, numeral 6: con la disolución "no habrá lugar a ninguna modalidad de recontratación o de
reactivación de la persona jurídica."

Art. 71, numeral 3: "Clausura temporal o definitiva de sus locales o establecimientos".

Art. 71, numeral 7: "Prohibición de contratar con el Estado temporal o definitivamente, según la gravedad
de la infracción."

Dice si, cumplida la pena, la persona jurídica puede volver a contratar con el Estado. -/
def vuelveAContratar : PenaPersonaJuridica → Bool
  | .disolucion | .prohibicionDeContratar true => false
  | _ => true

/-! ## Arts. 53 y 56: pena determinada e interdicción -/

/-- Art. 53: "No se impondrán penas más severas que las determinadas en los tipos penales de este Código.
El tiempo de duración de la pena debe ser determinado. Quedan proscritas las penas indefinidas."

El tope es el máximo del tipo con el aumento que el propio Código autoriza por agravantes o
reincidencia (I-535). `dias` es `none` si la sentencia no fija el tiempo. -/
def penaLegal (r : Rango) (atenuantes agravantes : Nat) (dias : Option Nat) : Bool :=
  match dias with
  | none => false
  | some d => decide (d ≤ (penaSegunCircunstancias r atenuantes agravantes).max)

/-- Con una agravante la pena puede pasar del máximo del tipo; sin agravantes, no. -/
example : penaLegal (rangoAnios 1 3) 0 1 (some (anios 4)) = true ∧
    penaLegal (rangoAnios 1 3) 0 0 (some (anios 4)) = false ∧
    penaLegal (rangoAnios 1 3) 0 0 none = false := by decide

/-- La pena del reincidente (Art. 57) es legal en el sentido del Art. 53 si se la mide como una
agravante. -/
theorem reincidencia_cabe_en_la_legalidad (r : Rango) :
    penaLegal r 0 1 (some (penaReincidencia r)) = true := by
  simp [penaLegal, penaSegunCircunstancias, penaReincidencia]

/-- Art. 56: "La sentencia condenatoria lleva consigo la interdicción de la persona privada de libertad,
mientras dure la pena."

Art. 56: la interdicción rige desde la ejecutoria y priva "de la capacidad de disponer de sus bienes a
no ser por sucesión por causa de muerte." -/
def puedeDisponerDeSusBienes (condenaEjecutoriada penaEnCurso porCausaDeMuerte : Bool) : Bool :=
  !(condenaEjecutoriada && penaEnCurso) || porCausaDeMuerte

/-- El condenado puede testar, pero no vender; mientras la sentencia no se ejecutorie, puede las dos. -/
example : puedeDisponerDeSusBienes true true true = true ∧
    puedeDisponerDeSusBienes true true false = false ∧
    puedeDisponerDeSusBienes false true false = true := by decide

/-! ## Arts. 60, 62 y 65: penas no privativas -/

/-- Las catorce penas no privativas de libertad, en el orden del Art. 60. -/
inductive PenaNoPrivativa where
  | tratamientoOCurso
  | servicioComunitario
  | comparecenciaPeriodica
  | suspensionDeLicencia
  | prohibicionDePatriaPotestad
  | inhabilitacionProfesional
  | prohibicionDeSalir
  | perdidaDePuntos
  | restriccionDeArmas
  | prohibicionDeAproximarse
  | prohibicionDeResidir
  | expulsion
  | perdidaDeParticipacion
  | inhabilitacionParaContratar
  deriving Repr, DecidableEq

/-- Los delitos de corrupción que se repiten en varias listas del Código (Arts. 60, 77, 422.1 y
430.1). -/
inductive DelitoDeCorrupcion where
  | peculado
  | enriquecimientoIlicito
  | cohecho
  | concusion
  | traficoDeInfluencias
  | ofertaDeInfluencias
  | testaferrismo
  | sobreprecios
  | corrupcionPrivada
  | lavadoDeActivos
  | asociacionIlicita
  | delincuenciaOrganizada
  | obstruccionDeLaJusticia
  deriving Repr, DecidableEq

/-- Art. 60, numeral 14: la "Inhabilitación para contratar con el Estado que se aplicará en sentencias
condenatorias ejecutoriadas por delitos de: peculado, enriquecimiento ilícito, cohecho, concusión,
tráfico de influencias, ofertas de realizar tráfico de influencias, testaferrismo, sobreprecios en
contratación pública, actos de corrupción en el sector privado, lavado de activos, asociación ilícita y
delincuencia organizada". La obstrucción de la justicia no está en esta lista. -/
def inhabilitaParaContratar : DelitoDeCorrupcion → Bool
  | .obstruccionDeLaJusticia => false
  | _ => true

/-- Las penas no privativas que dependen de la persona o del delito.

Art. 60, numeral 8: "Pérdida de puntos en la licencia de conducir en las infracciones de tránsito."

Art. 60, numeral 12: "Expulsión y prohibición de retorno al territorio ecuatoriano para personas
extranjeras."

Las demás se pueden imponer en cualquier delito: "La o el juzgador podrá imponer una o más de estas
sanciones" (Art. 60). -/
def penaNoPrivativaAplicable (transito extranjera : Bool) (d : Option DelitoDeCorrupcion) :
    PenaNoPrivativa → Bool
  | .perdidaDePuntos => transito
  | .expulsion => extranjera
  | .inhabilitacionParaContratar => d.elim false inhabilitaParaContratar
  | _ => true

/-- Art. 62: en los delitos contra la integridad sexual y reproductiva "en el que la víctima sea una
mujer, niña, niño o adolescente", el tratamiento, capacitación, programa o curso se impone "de manera
obligatoria". -/
def tratamientoObligatorio (delitoSexual victimaMujer : Bool) (edadVictima : Nat) : Bool :=
  delitoSexual && (victimaMujer || decide (edadVictima < 18))

example : tratamientoObligatorio true false 17 = true ∧ tratamientoObligatorio true false 18 = false ∧
    tratamientoObligatorio true true 40 = true := by decide

/-- Los casos de inhabilitación del Art. 65. -/
inductive CasoInhabilitacion where
  /-- El delito tiene relación directa con la profesión o el cargo. -/
  | relacionConElOficio (plazoDelTipo : Nat)
  | sexualContraMenores (oficioEnContactoConMenores : Bool)
  | aduanaOPropiedadIntelectual (funcionarioPublico : Bool)
  /-- Abogados y contadores que usaron su profesión para un grupo de delincuencia organizada. -/
  | profesionalDelCrimenOrganizado (minimoDelTipo fijadaPorElJuez : Nat)
  deriving Repr, DecidableEq

/-- Art. 65: por relación con el oficio, la inhabilitación dura "por el tiempo determinado en cada tipo
penal."

Art. 65: en los delitos sexuales contra menores de edad dura "por el mismo tiempo de la pena privativa de
libertad una vez cumplida esta, siempre que el ejercicio de dicha profesión, oficio, empleo o cargo
público ponga a la persona en contacto directo con este grupo de atención prioritaria."

Art. 65: en los delitos aduaneros o contra la propiedad intelectual dura lo mismo que la pena, y "En el
caso de funcionarios públicos la inhabilidad corresponderá al duplo de la pena privativa de libertad."

Art. 65: a la abogada, abogado, contadora o contador que sirvió a un grupo de delincuencia organizada
se le inhabilita "por un tiempo que no podrá ser menor al mínimo de la pena prevista para el delito
cometido, contado desde el cumplimiento de la pena privativa de libertad."

Días de inhabilitación, que corren desde que termina la pena. -/
def inhabilitacion (pena : Nat) : CasoInhabilitacion → Nat
  | .relacionConElOficio t => t
  | .sexualContraMenores contacto => if contacto then pena else 0
  | .aduanaOPropiedadIntelectual funcionario => if funcionario then 2 * pena else pena
  | .profesionalDelCrimenOrganizado minimo fijada => max minimo fijada

/-- Un funcionario condenado a tres años por un delito aduanero queda fuera del cargo nueve años desde
que empieza la pena: tres presos y seis inhabilitado. -/
example : recuperaDerechos (anios 3) (inhabilitacion (anios 3) (.aduanaOPropiedadIntelectual true)) =
    anios 9 := by decide

/-! ## Arts. 72, 73 y 76: extinción de la pena, perdón e internamiento -/

/-- Los delitos por los que la Asamblea no puede dar indulto ni amnistía, y cualquier otro. -/
inductive DelitoYPerdon where
  | contraLaAdministracionPublica
  | genocidio
  | tortura
  | desaparicionForzada
  | secuestro
  | homicidioPoliticoODeConciencia
  | lesaHumanidad
  | otro
  deriving Repr, DecidableEq

/-- Art. 73: "No concederá por delitos cometidos contra la administración pública ni por genocidio,
tortura, desaparición forzada de personas, secuestro y homicidio por razones políticas o de
conciencia." -/
def perdonable : DelitoYPerdon → Bool
  | .lesaHumanidad | .otro => true
  | _ => false

inductive Perdon where
  | amnistia
  | indulto
  deriving Repr, DecidableEq

/-- Art. 73: "La Asamblea Nacional podrá conceder amnistías por delitos políticos e indultos por motivos
humanitarios, conforme con la Constitución y la Ley."

La lesa humanidad no está en la lista del Art. 73, pero el Art. 80 de la Constitución le niega la
amnistía. -/
def asambleaPuedePerdonar (p : Perdon) (d : DelitoYPerdon) (delitoPolitico motivoHumanitario : Bool) :
    Bool :=
  perdonable d &&
    match p with
    | .amnistia => delitoPolitico && d != .lesaHumanidad
    | .indulto => motivoHumanitario

/-- Ningún delito de esta lista que la Constitución declara no amnistiable (Art. 80) admite amnistía. -/
theorem amnistia_respeta_art80 (pol hum : Bool) :
    asambleaPuedePerdonar .amnistia .genocidio pol hum = !Constitucion.noAmnistiable .genocidio ∧
    asambleaPuedePerdonar .amnistia .lesaHumanidad pol hum =
      !Constitucion.noAmnistiable .lesaHumanidad ∧
    asambleaPuedePerdonar .amnistia .desaparicionForzada pol hum =
      !Constitucion.noAmnistiable .desaparicionForzada := by
  cases pol <;> cases hum <;> decide

/-- Las siete causas del Art. 72, con el dato que decide cada una. El numeral 8 está sin texto en la
copia vigente. -/
inductive CausaExtincionPena where
  | cumplimiento (diasPendientes : Nat)
  | leyPosteriorFavorable
  | muerte
  | indulto (valido : Bool)
  | revision (favorable : Bool)
  | prescripcion (c : Categoria) (declarada : Bool) (plazo dias : Nat)
  | amnistia (valida : Bool)
  deriving Repr, DecidableEq

/-- Art. 72: "La pena se extingue por cualquiera de las siguientes causas".

Art. 72, numeral 1: "Cumplimiento integral de la pena en cualquiera de sus formas."

Art. 72, numeral 5: "Recurso de revisión, cuando sea favorable." -/
def CausaExtincionPena.extingue : CausaExtincionPena → Bool
  | .cumplimiento d => decide (d = 0)
  | .leyPosteriorFavorable | .muerte => true
  | .indulto v | .amnistia v => v
  | .revision f => f
  | .prescripcion c dec p d => penaPrescrita c dec p d

/-- La pena por peculado se extingue por cumplimiento, pero nunca por prescripción ni por un perdón de
la Asamblea. -/
theorem peculado_solo_se_cumple (dec pol hum : Bool) (plazo dias : Nat) (p : Perdon) :
    (CausaExtincionPena.prescripcion .peculado dec plazo dias).extingue = false ∧
      asambleaPuedePerdonar p .contraLaAdministracionPublica pol hum = false := by
  constructor
  · simp [CausaExtincionPena.extingue, penaPrescrita, penaImprescriptible]
  · rfl

/-- Art. 76: el internamiento "se aplica a la persona inimputable por trastorno mental" y se impone
"previo informe psiquiátrico, psicológico y social, que acredite su necesidad y duración." -/
def internamientoProcede (c : Capacidad) (informePrevio : Bool) (diasFijados : Option Nat) : Bool :=
  c == .anulada && informePrevio && diasFijados.isSome

/-- Art. 76: "Una vez culminado el tiempo de duración de la medida de internamiento, la persona deberá
salir inmediatamente sin requerir de orden judicial." -/
def internamientoTerminado (diasFijados diasInternada : Nat) : Bool :=
  decide (diasFijados ≤ diasInternada)

/-- Pena e internamiento se excluyen: donde procede el internamiento no hay pena (Art. 36). -/
theorem internada_sin_pena (r : Rango) (c : Capacidad) (i : Bool) (d : Option Nat)
    (h : internamientoProcede c i d = true) : penaPorCapacidad r c = none := by
  cases c <;> simp_all [internamientoProcede, penaPorCapacidad]

/-! ## Art. 77: bienes que responden por la reparación -/

/-- Art. 77: las personas condenadas por delitos de corrupción "responderán con sus bienes hasta el monto
de la reparación integral del Estado y la sociedad."

Art. 77: el lavado de activos, la asociación ilícita y la delincuencia organizada entran cuando están
"relacionados con actos de corrupción".

Centavos de los bienes de la persona condenada que alcanza este inciso. Fuera de él la reparación sigue
debiéndose por las reglas generales (Art. 78). -/
def bienesQueResponden (d : DelitoDeCorrupcion) (relacionadoConCorrupcion : Bool)
    (bienes reparacion : Nat) : Nat :=
  match d with
  | .lavadoDeActivos | .asociacionIlicita | .delincuenciaOrganizada =>
    if relacionadoConCorrupcion then min bienes reparacion else 0
  | _ => min bienes reparacion

/-- Nunca se cobra más que la reparación ni más que los bienes. -/
theorem bienes_con_tope (d : DelitoDeCorrupcion) (c : Bool) (b m : Nat) :
    bienesQueResponden d c b m ≤ m ∧ bienesQueResponden d c b m ≤ b := by
  cases d <;> cases c <;> simp only [bienesQueResponden, Bool.false_eq_true, ↓reduceIte] <;> omega

end LeyesEcuador.COIP
