import LeyesEcuador.COIP.COIPRecursosImpugnacion
import LeyesEcuador.COIP.COIPRehabilitacionDisciplina
import LeyesEcuador.Constitucion.FuncionJudicial

/-!
# Centros, ubicación, disciplina y régimen especial (COIP, Arts. 666 a 733)

Autor: Daniel Sánchez

Dónde se cumple la privación de libertad y con qué nivel de seguridad (Arts. 668, 678, 678-A, 691, 694 y 694-A),
cuándo se sale mientras hay recursos pendientes (Art. 667.1), la separación de las personas (Art. 682), quién da la
seguridad (Art. 685), la educación obligatoria (Art. 704), las visitas (Art. 715), el catálogo de faltas y sanciones
(Arts. 722 a 725), la repatriación (Art. 728) y el régimen especial (Arts. 731 y 733).

Las sanciones de cada falta, sus plazos y las causas de revisión del traslado están en
`COIPRehabilitacionDisciplina.lean`.
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 666 y 667.1: juzgados y excarcelación -/

/-- Art. 666: "En las localidades donde exista un centro de privación de libertad habrá por lo menos un juzgado de
garantías penitenciarias." -/
def juzgadosPenitenciariosSuficientes (centros juzgados : Nat) : Bool :=
  decide (centros = 0) || decide (1 ≤ juzgados)

/-- Art. 667.1: "Mientras estén pendientes los recursos interpuestos en contra de una sentencia condenatoria, se tendrá
como pena privativa de libertad la que esté dispuesta en ese fallo." Cumplido ese tiempo, el juez dispone la libertad.

Art. 667.1: no puede hacerlo con quien "tiene otra sentencia, apremio o medida cautelar vigente por otra causa." -/
def excarcelacionProcede (diasCumplidos penaDelFallo : Nat) (otraOrdenVigente : Bool) : Bool :=
  decide (penaDelFallo ≤ diasCumplidos) && !otraOrdenVigente

/-- Art. 667.1: si al final procede una pena mayor, se cumple "descontándose el tiempo que previamente permaneció en
encarcelamiento." -/
def penaRestanteTrasRecurso (diasCumplidos penaDefinitiva : Nat) : Nat := penaDefinitiva - diasCumplidos

/-- Si el recurso no sube la pena, quien ya salió no vuelve. -/
theorem excarcelado_no_vuelve (c p d : Nat) (o : Bool) (h : excarcelacionProcede c p o = true) (hd : d ≤ p) :
    penaRestanteTrasRecurso c d = 0 := by
  simp only [excarcelacionProcede, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [penaRestanteTrasRecurso]
  omega

/-- Con un fallo de tres años cumplido se sale aunque el recurso siga; si la fiscalía obtiene cinco, quedan dos. -/
example : excarcelacionProcede (anios 3) (anios 3) false = true ∧
    penaRestanteTrasRecurso (anios 3) (anios 5) = anios 2 ∧
    excarcelacionProcede (anios 3) (anios 3) true = false := by decide

/-! ## Arts. 668 a 694-A: ubicación -/

/-- Los niveles de seguridad.

Art. 678-A: los centros "se clasifican en": "1. Centros de máxima seguridad; 2. Centros de media seguridad; y,
3. Centros de mínima seguridad."

Art. 694: "1. Máxima seguridad 2. Media seguridad 3. Mínima seguridad". Es la misma escala. -/
inductive NivelSeguridad where
  | maxima
  | media
  | minima
  deriving Repr, DecidableEq

/-- Art. 694-A: las personas se clasifican individualmente en "1. Riesgo alto; 2. Riesgo medio; y, 3. Riesgo bajo." -/
inductive NivelRiesgo where
  | alto
  | medio
  | bajo
  deriving Repr, DecidableEq

/-- Art. 668: "Las personas privadas de libertad con medida cautelar de prisión preventiva se ubicarán en centros de
privación provisional de libertad; y las personas privadas de libertad con sentencia condenatoria se ubicarán en
centros de rehabilitación social."

Art. 678, numeral 2: los de rehabilitación son para quienes tienen "una sentencia condenatoria ejecutoriada".

Art. 668.1: quien tenga condena y esté en un centro provisional se traslada "a centros de rehabilitación social para el
cumplimiento de la pena impuesta por la autoridad competente." -/
def centroQueCorresponde (condenaEjecutoriada : Bool) : Constitucion.LugarPrivacion :=
  if condenaEjecutoriada then .centroRehabilitacion else .centroDetencionProvisional

/-- El centro que asigna el COIP siempre es uno de los que permite el Art. 203 de la Constitución. -/
theorem centro_cumple_constitucion (c : Bool) :
    Constitucion.puedeEstarPrivadoEn (centroQueCorresponde c) c = true := by
  cases c <;> rfl

/-- Dice si a una persona sin condena se la puede enviar a máxima seguridad.

Art. 678, numeral 1: si la clasificación individual da un nivel de riesgo alto, "se podrá disponer su internamiento o
traslado a un centro de máxima seguridad". -/
def procesadoPuedeIrAMaxima (r : NivelRiesgo) : Bool := r == .alto

/-- Las razones para trasladar, en el orden del Art. 691. -/
inductive RazonDeTraslado where
  | seguridadOHacinamiento
  | prevenirDelitosOMotines
  | evitarReclutamiento
  /-- Art. 691, numeral 4: "Por el padecimiento de enfermedad catastrófica, que implique peligro para la vida o
  incapacidad permanente". -/
  | enfermedadCatastrofica (peligroOIncapacidad : Bool)
  /-- Art. 691, numeral 5: "Por necesidad de tratamiento psiquiátrico, previa evaluación técnica de un perito, siempre y
  cuando no se pueda brindar la atención dentro del centro de privación de libertad." -/
  | tratamientoPsiquiatrico (evaluadoPorPerito atencionEnElCentro : Bool)
  | acercamientoFamiliar
  deriving Repr, DecidableEq

/-- Art. 691: "La autoridad competente podrá disponer el traslado de la persona privada de libertad por las siguientes
razones". El acercamiento familiar no está entre las cinco. -/
def RazonDeTraslado.permite : RazonDeTraslado → Bool
  | .enfermedadCatastrofica g => g
  | .tratamientoPsiquiatrico p a => p && !a
  | .acercamientoFamiliar => false
  | _ => true

/-- Las dos razones de salud son también causas para pedir la revisión del traslado con el Art. 668.2, con los mismos
requisitos. -/
theorem razones_de_salud_coinciden (g p a : Bool) :
    (RazonDeTraslado.enfermedadCatastrofica g).permite = (CausaRevisionTraslado.enfermedadCatastrofica g).procede ∧
      (RazonDeTraslado.tratamientoPsiquiatrico p a).permite =
        (CausaRevisionTraslado.tratamientoPsiquiatrico p a).procede := ⟨rfl, rfl⟩

/-! ## Arts. 682, 685, 704 y 715: vida en el centro -/

/-- Lo que hay que saber de cada persona para separarla. -/
structure PerfilInterno where
  sentenciada : Bool
  mujer : Bool
  comportamientoViolento : Bool
  atencionPrioritaria : Bool
  delitoDeTransito : Bool
  protegida : Bool
  porContravencion : Bool
  deriving Repr, DecidableEq

/-- Art. 682, numeral 1: "Las sentenciadas a penas privativas de libertad, de las que tienen medida cautelar o apremio
personal."

Art. 682, numeral 2: "Las mujeres de los hombres."

Art. 682, numeral 7: "Las privadas de libertad por contravenciones, de las personas privadas de libertad por delitos."

Basta diferir en uno de los siete criterios para que deban estar separadas. -/
def debenSepararse (a b : PerfilInterno) : Bool :=
  a.sentenciada != b.sentenciada || a.mujer != b.mujer || a.comportamientoViolento != b.comportamientoViolento ||
    a.atencionPrioritaria != b.atencionPrioritaria || a.delitoDeTransito != b.delitoDeTransito ||
    a.protegida != b.protegida || a.porContravencion != b.porContravencion

/-- Solo pueden compartir espacio las personas iguales en los siete criterios. -/
theorem juntas_iff_mismo_perfil (a b : PerfilInterno) : debenSepararse a b = false ↔ a = b := by
  cases a; cases b
  simp [debenSepararse, and_assoc]

inductive ZonaDelCentro where
  | interna
  | perimetral
  deriving Repr, DecidableEq

inductive FuerzaDeSeguridad where
  | cuerpoPenitenciario
  | policiaNacional
  | fuerzasArmadas
  deriving Repr, DecidableEq

/-- Art. 685: la seguridad interna "en circunstancias ordinarias, es competencia del Cuerpo de Seguridad y Vigilancia
Penitenciaria que, en circunstancias de motines o graves alteraciones del orden, podrá contar con el apoyo de la Policía
Nacional."

Art. 685: "La seguridad externa o perimetral corresponde a la Policía Nacional".

Art. 685: el despliegue de las Fuerzas Armadas "procederá previa justificación técnica que visibilice que las capacidades
del Cuerpo de Seguridad y Vigilancia Penitenciaria y Policía Nacional han sido superadas."

`alteracionGrave` es el motín o la alteración grave, declarada por el órgano competente. No cubre el estado de excepción,
que se rige por su decreto. Las Fuerzas Armadas pueden entrar también a la zona interna (I-544). -/
def puedeIntervenir (z : ZonaDelCentro) (f : FuerzaDeSeguridad) (alteracionGrave capacidadesSuperadas : Bool) :
    Bool :=
  match f, z with
  | .cuerpoPenitenciario, .interna => true
  | .cuerpoPenitenciario, .perimetral => false
  | .policiaNacional, .interna => alteracionGrave
  | .policiaNacional, .perimetral => true
  | .fuerzasArmadas, _ => alteracionGrave && capacidadesSuperadas

/-- En un día normal los militares no intervienen en ninguna zona. -/
theorem militares_solo_en_alteracion (z : ZonaDelCentro) (s : Bool) :
    puedeIntervenir z .fuerzasArmadas false s = false := by cases z <;> rfl

/-- Art. 704: "Los niveles de educación inicial, básica y bachillerato son obligatorios para todas las personas privadas de
libertad que no hayan aprobado con anterioridad esos niveles." -/
def debeEstudiar (inicialAprobada basicaAprobada bachilleratoAprobado : Bool) : Bool :=
  !(inicialAprobada && basicaAprobada && bachilleratoAprobado)

inductive ModalidadDeVisita where
  | presencial
  | telematica
  deriving Repr, DecidableEq

/-- Art. 715: en máxima seguridad, con riesgo alto o en situaciones excepcionales, "las visitas podrán realizarse, por regla
general, mediante medios telemáticos o tecnológicos. Excepcionalmente, mediante resolución motivada de la autoridad
competente, podrá autorizarse visitas presenciales".

La visita telemática cabe siempre; la presencial, en esos casos, solo con resolución. -/
def visitaPermitida (nivel : NivelSeguridad) (riesgo : NivelRiesgo) (situacionExcepcional resolucionMotivada : Bool) :
    ModalidadDeVisita → Bool
  | .telematica => true
  | .presencial => !(nivel == .maxima || riesgo == .alto || situacionExcepcional) || resolucionMotivada

/-- Art. 715: las comunicaciones y visitas se pueden grabar cuando sea necesario y proporcional, pero con los defensores
"se garantizará la confidencialidad de conformidad con la ley." -/
def comunicacionPuedeGrabarse (conLaDefensa necesaria proporcional : Bool) : Bool :=
  !conLaDefensa && necesaria && proporcional

example : visitaPermitida .media .bajo false false .presencial = true ∧
    visitaPermitida .media .alto false false .presencial = false ∧
    visitaPermitida .maxima .alto false true .presencial = true := by decide

/-! ## Arts. 722 a 725: faltas y sanciones -/

/-- Cuántas conductas tiene cada catálogo: los Arts. 722, 723 y 724 tienen 10, 25 y 31 numerales.

Art. 722, numeral 10: "Faltar de palabra a servidores del Cuerpo de Seguridad y Vigilancia Penitenciaria o del Sistema
Nacional de Rehabilitación Social."

Art. 723, numeral 24: "Subir a las terrazas de los pabellones y celdas".

Art. 724, numeral 31: "Acceder, instalar, operar o facilitar el uso no autorizado de servicios, redes o equipos de
telecomunicaciones o conectividad dentro del centro de privación de libertad." -/
def numeralesDeFalta : FaltaDisciplinaria → Nat
  | .leve => 10
  | .grave => 25
  | .gravisima => 31

/-- Conductas vecinas que caen en catálogos distintos. No es la lista completa. -/
inductive ConductaInterna where
  /-- Art. 722, numeral 7: "Desobedecer las órdenes emitidas por los servidores públicos del Organismo Técnico, del Cuerpo de
  Seguridad y Vigilancia Penitenciaria o de los equipos técnicos". -/
  | desobedecerServidores
  /-- Art. 723, numeral 15: "Desobedecer órdenes y disposiciones de la autoridad del centro, que estén encuadradas en la
  Constitución, en la ley o en los reglamentos respectivos". -/
  | desobedecerAutoridadDelCentro
  /-- Art. 723, numeral 3: "Participar en peleas, riñas o reyertas". -/
  | participarEnRina
  /-- Art. 724, numeral 19: "Lastimar o herir de cualquier forma a personas privadas de libertad". -/
  | herir
  /-- Art. 723, numeral 11: "Provocar o instigar desórdenes colectivos, amotinamientos". -/
  | instigarMotin
  /-- Art. 724, numeral 11: "Organizar y/o participar en desórdenes colectivos, amotinamientos". -/
  | organizarOParticiparEnMotin
  /-- Art. 723, numeral 22: "Negarse a salir a revisiones y atenciones médicas previamente agendadas sin
  justificación". -/
  | negarseARevisionMedica
  /-- Art. 724, numeral 9: "Negarse a acudir a las diligencias judiciales o fiscales de manera injustificada". -/
  | negarseADiligenciaJudicial
  /-- Art. 723, numeral 14, y Art. 724, numeral 5: "Organizar o implementar tiendas, restaurantes, o similares para la venta o
  intercambio de bienes o servicios en el centro de privación de libertad". -/
  | implementarTienda
  deriving Repr, DecidableEq

/-- Los catálogos en que consta cada conducta. -/
def catalogosDe : ConductaInterna → List FaltaDisciplinaria
  | .desobedecerServidores => [.leve]
  | .desobedecerAutoridadDelCentro | .participarEnRina | .instigarMotin | .negarseARevisionMedica => [.grave]
  | .herir | .organizarOParticiparEnMotin | .negarseADiligenciaJudicial => [.gravisima]
  | .implementarTienda => [.grave, .gravisima]

/-- La falta que se aplica. Las tiendas constan con el mismo texto como falta grave y como gravísima: se aplica la grave, por
ser la más favorable (I-541). La lista va de menor a mayor gravedad. -/
def faltaAplicable (c : ConductaInterna) : Option FaltaDisciplinaria := (catalogosDe c).head?

/-- Poner una tienda no lleva a máxima seguridad la primera vez. -/
theorem tienda_sin_maxima_seguridad :
    (faltaAplicable .implementarTienda).map
      (fun f => (sancionesAplicables (faltaParaSancionar f none)).contains .maximaSeguridad) = some false := by
  decide

/-- La reincidencia dentro de ciento ochenta días sí la vuelve gravísima (Art. 725.1). -/
example : (faltaAplicable .implementarTienda).map (faltaParaSancionar · (some 100)) = some .gravisima := by decide

/-- Las siete sanciones, en el orden del Art. 725. Las dos de visita familiar (número y tiempo) son una sola en el
Art. 725.1.

Art. 725, numeral 3: "Restricción del número de la visita familiar y social".

Art. 725, numeral 4: "Restricción del tiempo de la visita familiar y social". -/
def sancionDelNumeral : Fin 7 → SancionDisciplinaria
  | 0 => .amonestacionEscrita
  | 1 => .restriccionComunicaciones
  | 2 | 3 => .restriccionVisitaFamiliar
  | 4 => .restriccionVisitaIntima
  | 5 => .trabajoComunitario
  | 6 => .maximaSeguridad

/-- Cada numeral del Art. 725 sirve para alguna falta del Art. 725.1. -/
theorem todo_numeral_se_aplica : ∀ n : Fin 7, ∃ f ∈ [FaltaDisciplinaria.leve, .grave, .gravisima],
    sancionDelNumeral n ∈ sancionesAplicables f := by decide

/-! ## Arts. 728, 731 y 733: repatriación y régimen especial -/

/-- Art. 728, numeral 3: "En ningún caso, se podrá modificar la duración de la pena privativa de libertad, pronunciada por la
autoridad judicial extranjera."

Lo que queda por cumplir aquí es la pena extranjera menos lo ya cumplido allá. -/
def penaTrasRepatriacion (penaExtranjera cumplidaAfuera : Nat) : Nat := penaExtranjera - cumplidaAfuera

/-- El total cumplido es la pena extranjera, sin sumar ni quitar días. -/
theorem repatriacion_no_cambia_la_pena (p c : Nat) (h : c ≤ p) : c + penaTrasRepatriacion p c = p := by
  simp only [penaTrasRepatriacion]; omega

/-- La situación de la persona en el proceso. -/
inductive SituacionProcesal where
  | condenaEjecutoriada
  | llamadaAJuicio
  | prisionPreventiva
  | apremio
  deriving Repr, DecidableEq

/-- Art. 731: el régimen es para quienes tienen una clasificación "determinada como de riesgo alto" y "representen una amenaza
grave para la seguridad penitenciaria, seguridad pública o el orden interno del centro."

Art. 731: se aplica a personas con condena ejecutoriada, "con auto de llamamiento a juicio" o que cumplen "medida cautelar de
prisión preventiva". El apremio no está en la lista. -/
def regimenEspecialProcede (r : NivelRiesgo) (amenazaGrave : Bool) (s : SituacionProcesal) : Bool :=
  r == .alto && amenazaGrave && s != .apremio

/-- Art. 733: quienes están en el régimen van "a centros de privación de libertad de máxima seguridad o pabellones de máxima
seguridad dentro de los centros".

Art. 733: sin condena ejecutoriada la ubicación "deberá estar debidamente motivada en criterios técnicos de riesgo, será
excepcional, se aplicará por el tiempo estrictamente necesario y será objeto de revisión periódica". -/
def ubicacionEspecialValida (r : NivelRiesgo) (amenazaGrave : Bool) (s : SituacionProcesal) (n : NivelSeguridad)
    (motivada temporal conRevisionPeriodica : Bool) : Bool :=
  regimenEspecialProcede r amenazaGrave s && n == .maxima &&
    (s == .condenaEjecutoriada || (motivada && temporal && conRevisionPeriodica))

/-- Nadie entra al régimen especial sin riesgo alto; por eso el procesado que entra ya podía ir a máxima seguridad según el
Art. 678. -/
theorem regimen_especial_pide_riesgo_alto (r : NivelRiesgo) (a : Bool) (s : SituacionProcesal)
    (h : regimenEspecialProcede r a s = true) : procesadoPuedeIrAMaxima r = true := by
  simp only [regimenEspecialProcede, Bool.and_eq_true] at h
  exact h.1.1

example : ubicacionEspecialValida .alto true .prisionPreventiva .maxima false true true = false ∧
    ubicacionEspecialValida .alto true .prisionPreventiva .maxima true true true = true ∧
    ubicacionEspecialValida .medio true .condenaEjecutoriada .maxima true true true = false := by decide

end LeyesEcuador.COIP
