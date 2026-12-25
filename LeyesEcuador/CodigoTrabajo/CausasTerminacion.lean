import LeyesEcuador.CodigoTrabajo.DespidoIneficaz

/-!
# Causas de terminación del contrato (Código del Trabajo, Arts. 169 a 182)

Autor: Daniel Sánchez

Las nueve causas del Art. 169, las del empleador (Art. 172) y las del
trabajador (Art. 173), lo que ninguna de las dos partes puede alegar
(Arts. 174 a 179) y los pagos que dependen de la causa (Arts. 171, 179, 182 y
191). Un mes es un mes calendario completo (I-114) y un año tiene 365 días
(I-02).

Quedan sin regla que se pueda calcular:

* Art. 178: comprobación de la enfermedad (certificado, médico del empleador
  y tercer facultativo).
* Art. 180: remite a los Arts. 172 y 173 y, para la terminación intempestiva,
  "al artículo siguiente", que es el 181, derogado en 2015. La remisión
  quedó sin destino.
* Art. 181: derogado.
* Art. 183: calificación del visto bueno por el inspector del trabajo, que es
  un procedimiento.

El Art. 174, numeral 3, remite al descanso "que, con motivo del parto, señala
el artículo 153". El Art. 153 no fija ese descanso: el que fija las doce
semanas es el Art. 152. El modelo usa las doce semanas del Art. 152.
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 169: causas de terminación -/

/-- Las causas por las que "El contrato individual de trabajo termina" según
el Art. 169. -/
inductive CausaTerminacion where
  /-- Numeral 1: "Por las causas legalmente previstas en el contrato". -/
  | previstaEnElContrato
  /-- Numeral 2: "Por acuerdo de las partes". -/
  | acuerdoDeLasPartes
  /-- Numeral 3: "Por la conclusión de la obra, período de labor o servicios
  objeto del contrato". -/
  | conclusionDeLaObra
  /-- Numeral 4: "Por muerte o incapacidad del empleador o extinción de la
  persona jurídica contratante, si no hubiere representante legal o sucesor
  que continúe la empresa o negocio". -/
  | muerteOIncapacidadDelEmpleador
  /-- Numeral 5: "Por muerte del trabajador o incapacidad permanente y total
  para el trabajo". -/
  | muerteOIncapacidadDelTrabajador
  /-- Numeral 6: "Por caso fortuito o fuerza mayor que imposibiliten el
  trabajo". -/
  | casoFortuitoOFuerzaMayor
  /-- Numeral 7: "Por voluntad del empleador en los casos del artículo 172 de
  este Código". -/
  | voluntadDelEmpleador
  /-- Numeral 8: "Por voluntad del trabajador según el artículo 173 de este
  Código". -/
  | voluntadDelTrabajador
  /-- Numeral 9: "Por desahucio presentado por el trabajador". -/
  | desahucioDelTrabajador
  deriving Repr, DecidableEq

/-- Arts. 184 y 185: la bonificación por desahucio se paga cuando la
relación termina por desahucio (numeral 9) y "en los casos en que la relación
laboral termine por acuerdo entre las partes" (numeral 2). También cuando el
trabajador se separa por una causa del Art. 173 (numeral 8; Art. 191, I-117) y al
concluir la obra o servicio determinado del Art. 16.1 (numeral 3): "siendo
procedente el pago de la bonificación por desahucio conforme lo establecido en el
artículo 185". -/
def generaBonificacionDesahucio (contratoDelArt161 : Bool) : CausaTerminacion → Bool
  | .acuerdoDeLasPartes | .desahucioDelTrabajador | .voluntadDelTrabajador => true
  | .conclusionDeLaObra => contratoDelArt161
  | _ => false

/-- La bonificación del Art. 185 que corresponde según la causa. -/
def bonificacionPorCausa (contratoDelArt161 : Bool) (c : CausaTerminacion)
    (remuneracion : Centavos) (diasServicio : Nat) : Centavos :=
  if generaBonificacionDesahucio contratoDelArt161 c then
    bonificacionDesahucio remuneracion diasServicio
  else 0

/-- Las causas que dan la bonificación. -/
theorem bonificacion_segun_la_causa (o : Bool) (c : CausaTerminacion) :
    generaBonificacionDesahucio o c = true ↔
      (c = .acuerdoDeLasPartes ∨ c = .desahucioDelTrabajador ∨ c = .voluntadDelTrabajador
        ∨ (o = true ∧ c = .conclusionDeLaObra)) := by
  cases o <;> cases c <;> simp [generaBonificacionDesahucio]

/-- Al concluir una obra que no es del Art. 16.1 no se paga nada de este artículo. -/
theorem sin_bonificacion_si_no_hay_causa (r : Centavos) (d : Nat) :
    bonificacionPorCausa false .conclusionDeLaObra r d = 0 := by
  simp [bonificacionPorCausa, generaBonificacionDesahucio]

/-- Con el salario básico de 2026 (US$ 482), un acuerdo de terminación tras
cuatro años da la misma bonificación que un desahucio. -/
example : bonificacionPorCausa false .acuerdoDeLasPartes (usd 482) (4 * 365) =
    bonificacionPorCausa false .desahucioDelTrabajador (usd 482) (4 * 365) := by decide

/-! ## Art. 170: terminación sin desahucio -/

/-- Art. 170: "la terminación de la relación laboral operará sin necesidad de
desahucio ni otra formalidad; bastará que se produzca la conclusión efectiva
de la obra, del período de labor o servicios objeto del contrato, que así lo
hayan estipulado las partes por escrito, y que se otorgue el respectivo
finiquito ante la autoridad del trabajo." Las tres condiciones juntas. -/
def terminaSinDesahucio (concluyoEfectivamente estipuladoPorEscrito finiquitoOtorgado : Bool) :
    Bool :=
  concluyoEfectivamente && estipuladoPorEscrito && finiquitoOtorgado

/-- Falta una condición: se necesita el desahucio. -/
example : terminaSinDesahucio true true false = false := by decide

/-! ## Art. 171: cesión de la empresa -/

/-- Art. 171: "En el caso de que el trabajador opte por continuar con la
relación laboral, no habrá lugar al pago de indemnizaciones." Lo que se debe
si el trabajador no continúa es la indemnización que corresponda. -/
def indemnizacionPorCesion (trabajadorContinua : Bool) (indemnizacion : Centavos) :
    Centavos :=
  if trabajadorContinua then 0 else indemnizacion

/-- Quien continúa no cobra indemnización. -/
theorem continuar_no_cobra (i : Centavos) : indemnizacionPorCesion true i = 0 := by
  simp [indemnizacionPorCesion]

/-! ## Art. 172: causas del empleador -/

/-- Las causas del Art. 172 por las que "El empleador podrá dar por terminado
el contrato de trabajo, previo visto bueno". -/
inductive CausaDelEmpleador where
  /-- Numeral 1: faltas repetidas de puntualidad o asistencia, o abandono. -/
  | faltasOAbandono
  /-- Numeral 2: "Por indisciplina o desobediencia graves a los reglamentos
  internos legalmente aprobados". -/
  | indisciplinaGrave
  /-- Numeral 3: "Por falta de probidad o por conducta inmoral del
  trabajador". -/
  | faltaDeProbidad
  /-- Numeral 4: "Por injurias graves irrogadas al empleador". -/
  | injuriasGraves
  /-- Numeral 5: "Por ineptitud manifiesta del trabajador". -/
  | ineptitudManifiesta
  /-- Numeral 6: "Por denuncia injustificada contra el empleador respecto de
  sus obligaciones en el Seguro Social". -/
  | denunciaInjustificada
  /-- Numeral 7: no acatar medidas de seguridad, prevención e higiene. -/
  | incumplimientoDeSeguridad
  /-- Numeral 8: "Por el cometimiento de violencia y acoso laboral". -/
  | violenciaYAcoso
  deriving Repr, DecidableEq

/-- Art. 172, numeral 1: "Por faltas repetidas e injustificadas de
puntualidad o de asistencia al trabajo o por abandono de éste por un tiempo
mayor de tres días consecutivos, sin causa justa y siempre que dichas
causales se hayan producido dentro de un período mensual de labor". El
abandono se configura con más de tres días consecutivos, es decir, con
cuatro o más (I-114). -/
def abandonoConfigura (diasConsecutivos : Nat) (sinCausaJusta dentroDelMes : Bool) : Bool :=
  decide (3 < diasConsecutivos) && sinCausaJusta && dentroDelMes

/-- Tres días de ausencia no son abandono; cuatro, sí. -/
example : abandonoConfigura 3 true true = false := by decide

example : abandonoConfigura 4 true true = true := by decide

/-- Art. 172, numeral 6: "si fuere justificada la denuncia, quedará asegurada
la estabilidad del trabajador, por dos años, en trabajos permanentes". Días
de estabilidad. -/
def estabilidadPorDenunciaDias (denunciaJustificada trabajoPermanente : Bool) : Nat :=
  if denunciaJustificada && trabajoPermanente then 2 * 365 else 0

/-- La estabilidad es de dos años o ninguna. -/
theorem estabilidad_dos_anios_o_nada (j p : Bool) :
    estabilidadPorDenunciaDias j p = 0 ∨ estabilidadPorDenunciaDias j p = 730 := by
  simp only [estabilidadPorDenunciaDias]
  split <;> simp

/-! ## Art. 173: causas del trabajador -/

/-- Las causas del Art. 173 por las que "El trabajador podrá dar por terminado
el contrato de trabajo, y previo visto bueno". -/
inductive CausaDelTrabajador where
  /-- Numeral 1: "Por injurias graves inferidas por el empleador, sus
  familiares o representantes al trabajador". -/
  | injuriasGraves
  /-- Numeral 2: "Por disminución o por falta de pago o de puntualidad en el
  abono de la remuneración pactada". -/
  | faltaDePagoODisminucion
  /-- Numeral 3: "Por exigir el empleador que el trabajador ejecute una labor
  distinta de la convenida". -/
  | laborDistinta
  /-- Numeral 4: "En casos de sufrir de violencia y acoso laboral". -/
  | violenciaYAcoso
  deriving Repr, DecidableEq

/-- Art. 173: "En caso de que las injurias sean discriminatorias la
indemnización será igual a la establecida en el segundo inciso del artículo
195.3 de este Código". Y: "La indemnización será la establecida en el segundo
inciso del artículo 195.3 de este Código." Ese inciso del Art. 195.3 paga un
año de remuneración "además de la general que corresponda por despido
intempestivo". El modelo aplica esa indemnización a las injurias
discriminatorias y a la violencia y acoso (numeral 4); en los demás casos
paga la general del Art. 188 (I-116). -/
def indemnizacionPorSeparacionDelTrabajador (c : CausaDelTrabajador)
    (injuriasDiscriminatorias : Bool) (remuneracion : Centavos) (diasServicio : Nat) :
    Centavos :=
  match c with
  | .injuriasGraves =>
    if injuriasDiscriminatorias then indemnizacionPorNoContinuar remuneracion diasServicio
    else indemnizacionDespido remuneracion diasServicio
  | .faltaDePagoODisminucion => indemnizacionDespido remuneracion diasServicio
  | .laborDistinta => indemnizacionDespido remuneracion diasServicio
  | .violenciaYAcoso => indemnizacionPorNoContinuar remuneracion diasServicio

/-- Art. 191: "Tendrá derecho a las indemnizaciones fijadas en los artículos
187 y 188 de este Código y a las bonificaciones establecidas en este
capítulo, el trabajador que se separe a consecuencia de una de las causas
determinadas en el artículo 173 de este Código." El Art. 187 ya no fija
indemnizaciones desde 2015 (declara ineficaz el despido de dirigentes
sindicales), así que el modelo suma la indemnización del Art. 188 (con la
mejora del Art. 195.3 donde corresponde) y la bonificación del Art. 185
(I-117). -/
def liquidacionPorSeparacionDelTrabajador (c : CausaDelTrabajador)
    (injuriasDiscriminatorias : Bool) (remuneracion : Centavos) (diasServicio : Nat) :
    Centavos :=
  indemnizacionPorSeparacionDelTrabajador c injuriasDiscriminatorias remuneracion
      diasServicio +
    bonificacionDesahucio remuneracion diasServicio

/-- Separarse por una causa del Art. 173 nunca paga menos que un despido
intempestivo. -/
theorem separacion_ge_despido (c : CausaDelTrabajador) (d : Bool) (r : Centavos)
    (dias : Nat) :
    liquidacionDespido r dias ≤ liquidacionPorSeparacionDelTrabajador c d r dias := by
  have h : indemnizacionDespido r dias ≤ indemnizacionPorNoContinuar r dias := by
    simp only [indemnizacionPorNoContinuar, Centavos]
    omega
  have hi : indemnizacionDespido r dias ≤
      indemnizacionPorSeparacionDelTrabajador c d r dias := by
    cases c with
    | injuriasGraves =>
      by_cases hd : d = true
      · simp [indemnizacionPorSeparacionDelTrabajador, hd, h]
      · simp [indemnizacionPorSeparacionDelTrabajador, hd]
    | faltaDePagoODisminucion => simp [indemnizacionPorSeparacionDelTrabajador]
    | laborDistinta => simp [indemnizacionPorSeparacionDelTrabajador]
    | violenciaYAcoso => simpa [indemnizacionPorSeparacionDelTrabajador] using h
  simp only [liquidacionPorSeparacionDelTrabajador, liquidacionDespido, Centavos] at *
  omega

/-- La violencia y el acoso pagan igual que quien decide no continuar tras un
despido ineficaz: doce meses más la indemnización general. -/
theorem acoso_paga_como_ineficacia (d : Bool) (r : Centavos) (dias : Nat) :
    indemnizacionPorSeparacionDelTrabajador .violenciaYAcoso d r dias =
      indemnizacionPorNoContinuar r dias := rfl

/-- Un trabajador con US$ 482 y cuatro años de servicio que se separa por falta
de pago recibe cuatro meses de indemnización más la bonificación de desahucio;
por acoso recibe además doce meses. -/
example : liquidacionPorSeparacionDelTrabajador .faltaDePagoODisminucion false
    (usd 482) (4 * 365) = liquidacionDespido (usd 482) (4 * 365) := by decide

example : liquidacionPorSeparacionDelTrabajador .violenciaYAcoso false (usd 482)
    (4 * 365) = liquidacionDespido (usd 482) (4 * 365) + usd (12 * 482) := by decide

/-! ## Art. 174: lo que el empleador no puede alegar -/

/-- Art. 174, numeral 1: el empleador no puede dar por terminado el contrato
"Por incapacidad temporal para el trabajo proveniente de enfermedad no
profesional del trabajador, mientras no exceda de un año." Lo dispuesto "no
comprende a las excepciones puntualizadas en el artículo 14 de este Código ni
al accidente que sufriera el trabajador a consecuencia de encontrarse en
estado de embriaguez debidamente comprobado, o a consecuencia de reyertas
provocadas por él". -/
def terminacionProhibidaPorEnfermedad (diasDeIncapacidad : Nat)
    (contratoDelArt14 accidentePorEmbriaguezOReyerta : Bool) : Bool :=
  decide (diasDeIncapacidad ≤ 365) && !contratoDelArt14 && !accidentePorEmbriaguezOReyerta

/-- Art. 175: "El empleador no podrá despedir intempestivamente al trabajador
durante el tiempo que éste padeciere de enfermedad no profesional que lo
inhabilite para el trabajo, mientras aquélla no exceda de un año." Es la
regla del Art. 174, numeral 1, sin excepciones. -/
def despidoIntempestivoProhibidoPorEnfermedad (diasDeIncapacidad : Nat) : Bool :=
  decide (diasDeIncapacidad ≤ 365)

/-- Los Arts. 174, numeral 1, y 175 fijan el mismo año. -/
theorem art175_igual_art174_numeral_1 (d : Nat) :
    despidoIntempestivoProhibidoPorEnfermedad d =
      terminacionProhibidaPorEnfermedad d false false := by
  simp [despidoIntempestivoProhibidoPorEnfermedad, terminacionProhibidaPorEnfermedad]

/-- Art. 174, numeral 2: "Si la ausencia se prolongare por un mes o más,
contado desde la fecha en que se haya obtenido su licencia militar o cesado
en el cargo público, se entenderá terminado el contrato, salvo el caso de
enfermedad prevista en el numeral anterior." Meses de ausencia tras la
licencia. -/
def terminadoPorAusenciaTrasElServicio (mesesDeAusencia : Nat) (porEnfermedad : Bool) :
    Bool :=
  decide (1 ≤ mesesDeAusencia) && !porEnfermedad

/-- Art. 174, numeral 3: no se puede terminar el contrato "Por ausencia de la
trabajadora fundada en el descanso que, con motivo del parto, señala el
artículo 153 de este Código". El descanso es la licencia del Art. 152. -/
def terminacionProhibidaPorElParto (nacimientoMultiple : Bool) (diasDeAusencia : Nat) :
    Bool :=
  decide (diasDeAusencia ≤ licenciaMaternidadDias nacimientoMultiple)

/-- Con nacimientos múltiples la protección es más larga. -/
theorem parto_multiple_protege_mas {d : Nat}
    (h : terminacionProhibidaPorElParto false d = true) :
    terminacionProhibidaPorElParto true d = true := by
  simp only [terminacionProhibidaPorElParto, licenciaMaternidadDias,
    decide_eq_true_eq] at *
  simp at *
  omega

/-! ## Art. 176 y Art. 179: reintegro tras la enfermedad -/

/-- Art. 176: "El trabajador está obligado a regresar al trabajo dentro de los
treinta días siguientes a la fecha en que recuperó su salud y quedó en
situación de realizar las labores propias de su cargo." Si no vuelve, o si
"ha estado prestando servicios no ocasionales a otro empleador, durante el
tiempo considerado de enfermedad no profesional", pierde el derecho al
reintegro y a la indemnización del Art. 179. -/
def conservaElDerechoAlReintegro (diasDesdeLaRecuperacion : Nat)
    (sirvioAOtroEmpleador : Bool) : Bool :=
  decide (diasDesdeLaRecuperacion ≤ 30) && !sirvioAOtroEmpleador

/-- Art. 179: "estará obligado a pagarle la indemnización de seis meses de
remuneración, aparte de los demás derechos que le correspondan." Es lo que
paga el empleador que se niega a recibir al trabajador sano, si este conserva
el derecho del Art. 176. -/
def indemnizacionPorNoRecibir (conservaElDerecho : Bool) (remuneracion : Centavos) :
    Centavos :=
  if conservaElDerecho then 6 * remuneracion else 0

/-- Quien vuelve tarde no cobra la indemnización. -/
theorem volver_tarde_pierde_indemnizacion {d : Nat} (h : 30 < d) (otro : Bool)
    (r : Centavos) :
    indemnizacionPorNoRecibir (conservaElDerechoAlReintegro d otro) r = 0 := by
  have hf : conservaElDerechoAlReintegro d otro = false := by
    have : ¬ d ≤ 30 := by omega
    simp [conservaElDerechoAlReintegro, this]
  simp [indemnizacionPorNoRecibir, hf]

/-- Quien vuelve al día treinta y no trabajó para otro cobra seis meses. -/
example : indemnizacionPorNoRecibir (conservaElDerechoAlReintegro 30 false) (usd 482) =
    usd (6 * 482) := by decide

/-! ## Art. 177: aviso de la enfermedad -/

/-- Art. 177: "El trabajador que adoleciere de enfermedad no profesional
deberá comunicar este particular, por escrito, al empleador y a la
inspección del trabajo respectiva, dentro de los tres primeros días de la
enfermedad. Si no cumpliere esta obligación se presumirá que no existe la
enfermedad." El aviso a tiempo solo evita esa presunción; la enfermedad se
comprueba con un certificado médico (Art. 178). -/
def sePresumeQueNoExisteLaEnfermedad (avisoAlEmpleador avisoALaInspeccion : Bool)
    (diaDeLaComunicacion : Nat) : Bool :=
  !(avisoAlEmpleador && avisoALaInspeccion && decide (diaDeLaComunicacion ≤ 3))

example : sePresumeQueNoExisteLaEnfermedad true true 3 = false := by decide
example : sePresumeQueNoExisteLaEnfermedad true false 3 = true := by decide

/-! ## Art. 182: pasaje de regreso -/

/-- Art. 182: "Terminado un contrato de trabajo por cualquier causa, el
trabajador que hubiere tenido que trasladarse desde el lugar de su residencia
habitual al de su trabajo, tendrá derecho a que el empleador le suministre el
dinero necesario para el regreso, salvo el caso contemplado en el numeral 4
del artículo 172 de este Código." La causa del empleador es `none` si la
terminación no fue por una causa del Art. 172. -/
def empleadorDebeElRegreso (trasladado : Bool) (causaDelEmpleador : Option CausaDelEmpleador) :
    Bool :=
  trasladado && decide (causaDelEmpleador ≠ some .injuriasGraves)

/-- Si el trabajador no se trasladó, no hay pasaje. -/
theorem sin_traslado_no_hay_regreso (c : Option CausaDelEmpleador) :
    empleadorDebeElRegreso false c = false := by
  simp [empleadorDebeElRegreso]

/-- Solo las injurias graves al empleador liberan del pasaje. -/
theorem regreso_salvo_injurias (c : CausaDelEmpleador) :
    empleadorDebeElRegreso true (some c) = false ↔ c = .injuriasGraves := by
  cases c <;> simp [empleadorDebeElRegreso]

end LeyesEcuador.CodigoTrabajo
