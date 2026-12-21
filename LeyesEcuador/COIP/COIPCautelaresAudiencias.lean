import LeyesEcuador.COIP.COIPTecnicasTestimonio

/-!
# Medidas cautelares, aprehensión, caución, bienes y publicidad (COIP, Arts. 520 a 567)

Autor: Daniel Sánchez

Quién puede ordenar cada medida y cuándo es obligatoria (Arts. 520, 522 y 525), quién puede aprehender
(Arts. 526 y 528), cuándo se identifica en público a la persona aprehendida (Art. 529.1), la boleta de
detención (Art. 531), la caución (Arts. 538, 543 y 548), las medidas sobre bienes y contratos
(Arts. 550.1, 552, 553 y 555), qué consta por escrito (Art. 560) y qué audiencias son reservadas
(Arts. 562 y 567).

Los requisitos y los plazos de la prisión preventiva están en `MedidasCautelares.lean`; las causas que
impiden la caución, en `COIPCaucionProteccion.lean`.
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 520, 522 y 525: reglas y modalidades -/

inductive ClaseDeMedida where
  | cautelar
  | proteccion
  deriving Repr, DecidableEq

/-- Art. 520, numeral 1: "Las medidas cautelares y de protección podrán ordenarse en delitos. En caso de
contravenciones se aplicarán únicamente medidas de protección."

Art. 520, numeral 2: "En delitos, la o el juzgador dispondrá únicamente a solicitud fundamentada de la o el
fiscal, una o varias medidas cautelares. En contravenciones, las medidas de protección podrá disponerlas de
oficio o a petición de parte." -/
def medidaPuedeOrdenarse (m : ClaseDeMedida) (i : Infraccion) (pideElFiscal : Bool) : Bool :=
  match m, i with
  | .cautelar, .delito => pideElFiscal
  | .cautelar, .contravencion => false
  | .proteccion, _ => true

/-- En una contravención no cabe ninguna medida cautelar, y por eso tampoco la prisión preventiva
(Art. 539, numeral 2). -/
theorem contravencion_sin_cautelar (p : PedidoPrisionPreventiva) (f : Bool)
    (h : p.infraccion = .contravencion) :
    medidaPuedeOrdenarse .cautelar p.infraccion f = false ∧ prisionPreventivaImprocedente p = true := by
  simp [medidaPuedeOrdenarse, prisionPreventivaImprocedente, h]

/-- Los delitos en que la medida deja de ser facultativa. -/
inductive DelitoConMedidaObligatoria where
  | sexualContraMenores
  | femicidioUOtraMuertePorGenero
  | otro
  deriving Repr, DecidableEq

/-- Art. 520, numeral 9: en los delitos contra la integridad sexual y reproductiva de niños, niñas y
adolescentes "se dictará medidas de protección, de manera obligatoria e inmediata."

Art. 520, numeral 10: en los casos de femicidio y otras muertes violentas por razones de género "se dictará
medidas cautelares y de protección, de manera obligatoria e inmediata." -/
def medidaObligatoria : ClaseDeMedida → DelitoConMedidaObligatoria → Bool
  | .proteccion, .sexualContraMenores => true
  | _, .femicidioUOtraMuertePorGenero => true
  | _, _ => false

/-- Las seis medidas cautelares personales, en el orden del Art. 522. -/
inductive MedidaPersonal where
  | prohibicionDeAusentarse
  | presentacionPeriodica
  | arrestoDomiciliario
  | dispositivoElectronico
  | detencion
  | prisionPreventiva
  deriving Repr, DecidableEq

inductive UsoDelDispositivo where
  | obligatorio
  | facultativo
  | noPrevisto
  deriving Repr, DecidableEq

/-- Art. 522: "La o el juzgador, en los casos de los numerales 1, 2 y 3 de este artículo, podrá ordenar,
además, el uso de un dispositivo de vigilancia electrónica."

Art. 525: en el arresto domiciliario "obligatoriamente deberá disponer el uso del dispositivo de vigilancia
electrónica."

Para el arresto domiciliario rige el Art. 525, que es la regla especial (I-539). -/
def usoDelDispositivo : MedidaPersonal → UsoDelDispositivo
  | .prohibicionDeAusentarse | .presentacionPeriodica => .facultativo
  | .arrestoDomiciliario | .dispositivoElectronico => .obligatorio
  | .detencion | .prisionPreventiva => .noPrevisto

/-! ## Arts. 526, 528, 529.1 y 531: aprehensión y detención -/

/-- La situación de la persona que se quiere aprehender. -/
inductive SituacionDelAprehendido where
  | flagranteDeAccionPublica
  | flagranteDeAccionPrivada
  | fugadaDelCentro
  | profugaConOrdenOCondena
  | sospechosa
  deriving Repr, DecidableEq

/-- Art. 526: "Cualquier persona podrá aprehender a quien sea sorprendido en delito flagrante de ejercicio
público y entregarlo de inmediato a la Policía Nacional."

Art. 528, numeral 1: cualquier persona puede aprehender "Al que fugue del establecimiento de rehabilitación
social en el que se halle cumpliendo su condena, detenido o con prisión preventiva."

Art. 528, numeral 2: y a la persona "en contra de quien se ha dictado orden de prisión preventiva o al
condenado que está prófugo." -/
def particularPuedeAprehender : SituacionDelAprehendido → Bool
  | .flagranteDeAccionPublica | .fugadaDelCentro | .profugaConOrdenOCondena => true
  | _ => false

/-- Art. 531: la boleta de detención lleva, numeral 1, "Motivación de la detención"; numeral 2, "El lugar y la
fecha en que se la expide"; y numeral 3, "La firma de la o el juzgador competente." Faltando uno, no cumple. -/
def boletaDeDetencionValida (motivada lugarYFecha firmaDelJuez : Bool) : Bool :=
  motivada && lugarYFecha && firmaDelJuez

/-- Art. 528: "Nadie podrá ser aprehendido sino por los agentes a quienes la ley impone el deber de hacerlo,
salvo el caso de flagrancia".

Art. 526: los agentes "deberán aprehender a quienes sorprendan en delito flagrante". Al solo sospechoso lo
aprehenden con boleta válida (Arts. 530 y 531). -/
def aprehensionValida (esAgente boletaValida : Bool) (s : SituacionDelAprehendido) : Bool :=
  if esAgente then s != .sospechosa || boletaValida else particularPuedeAprehender s

/-- Todo lo que puede aprehender un particular lo puede aprehender un agente. -/
theorem agente_puede_mas (b : Bool) (s : SituacionDelAprehendido)
    (h : aprehensionValida false b s = true) : aprehensionValida true b s = true := by
  revert h; cases b <;> cases s <;> decide

/-- Una calumnia (acción privada) no permite que un vecino aprehenda a quien la dice, y sin boleta nadie
detiene a un simple sospechoso. -/
example : aprehensionValida false false .flagranteDeAccionPrivada = false ∧
    aprehensionValida true false .sospechosa = false ∧
    aprehensionValida true true .sospechosa = true := by decide

/-- Los requisitos para mostrar en público a la persona aprehendida. Los cuatro últimos son las condiciones de
la sentencia 28-23-IN/26 de la Corte Constitucional. -/
structure IdentificacionPublica where
  delitoDeLaLista : Bool
  legalidadCalificada : Bool
  pideLaFiscalia : Bool
  decisionMotivadaDelJuez : Bool
  finLegitimoConcreto : Bool
  sinSugerirCulpabilidad : Bool
  deriving Repr, DecidableEq

/-- Art. 529.1: la persona aprehendida por los delitos de la lista "podrá ser identificada físicamente ante la
comunidad y ante los medios de comunicación, única y exclusivamente en su calidad de aprehendido y siempre y
cuando se haya calificado la legalidad de la aprehensión por delito flagrante."

Desde la sentencia 28-23-IN/26 el texto solo vale con las cuatro condiciones que fijó la Corte. -/
def identificacionPermitida (i : IdentificacionPublica) : Bool :=
  i.delitoDeLaLista && i.legalidadCalificada && i.pideLaFiscalia && i.decisionMotivadaDelJuez &&
    i.finLegitimoConcreto && i.sinSugerirCulpabilidad

/-- Cumplir solo el texto del artículo ya no basta. -/
example : identificacionPermitida ⟨true, true, false, false, false, true⟩ = false ∧
    identificacionPermitida ⟨true, true, true, true, true, true⟩ = true := by decide

/-! ## Arts. 538, 543 y 548: caución -/

/-- Art. 538: "Se suspenderá la prisión preventiva cuando la persona procesada rinda caución."

Art. 543: la caución "suspenderá los efectos de la prisión preventiva."

Solo cuenta la caución que el Art. 544 admite. -/
def prisionSuspendidaPorCaucion (p : PedidoCaucion) (rendida : Bool) : Bool :=
  caucionAdmisible p && rendida

/-- En un delito de más de cinco años, pagar la caución no suspende la prisión preventiva. -/
theorem delito_de_reclusion_sin_suspension (p : PedidoCaucion) (rendida : Bool)
    (h : anios 5 < p.penaMaximaDias) : prisionSuspendidaPorCaucion p rendida = false := by
  have h' : ¬p.penaMaximaDias ≤ anios 5 := by omega
  simp [prisionSuspendidaPorCaucion, caucionAdmisible, h']

/-- Las seis causas para cancelar la caución. -/
inductive CausaCancelacion where
  /-- Art. 548, numeral 1: "Cuando la persona que actúa como garante lo pida y presente a la persona
  procesada." -/
  | pedidoDelGarante (presentaAlProcesado : Bool)
  | sobreseimientoOAbsolucion
  | muerte
  /-- Art. 548, numeral 4: "Cuando quede ejecutoriada la sentencia que imponga una pena no privativa de
  libertad y se repare de manera integral a la víctima." -/
  | penaNoPrivativa (ejecutoriada reparada : Bool)
  | revocatoriaDeLaPrision
  | prescripcionDeLaAccion
  deriving Repr, DecidableEq

/-- Art. 548: el juez "cancelará la caución y ordenará su devolución en los siguientes casos". -/
def CausaCancelacion.procede : CausaCancelacion → Bool
  | .pedidoDelGarante p => p
  | .penaNoPrivativa e r => e && r
  | _ => true

/-- Con pena no privativa pero sin reparar a la víctima, la caución sigue. -/
example : (CausaCancelacion.penaNoPrivativa true false).procede = false ∧
    (CausaCancelacion.sobreseimientoOAbsolucion).procede = true := by decide

/-! ## Arts. 550.1, 552, 553 y 555: contratos y bienes -/

/-- Art. 550.1: en el peculado, "Cuando tratándose del presunto delito de peculado se hayan evadido los
procedimientos pertinentes de contratación pública", el fiscal puede pedir la suspensión del contrato y de los
pagos, "previo informe favorable y urgente de la Contraloría General del Estado". -/
def suspensionDelContratoProcede (peculado evadioLaContratacion informeFavorable pideElFiscal : Bool) :
    Bool :=
  peculado && evadioLaContratacion && informeFavorable && pideElFiscal

/-- Art. 552: en el terrorismo y su financiación el juez ordena las medidas "verificando si la persona o entidad
se encuentra en la lista aquí señalada y ordenará la inmovilización o congelamiento". La lista es la del Consejo
de Seguridad de las Naciones Unidas.

Art. 553, numeral 1: la inmovilización se levanta "Cuando la persona o entidad ya no se encuentra designada por
el Consejo de Seguridad de las Naciones Unidas".

Art. 553, numeral 2: y "Para garantizar los derechos de terceros de buena fe".

Dice si un bien queda inmovilizado. -/
def bienInmovilizado (enLaListaONU deTerceroDeBuenaFe : Bool) : Bool :=
  enLaListaONU && !deTerceroDeBuenaFe

/-- Art. 553, numeral 3: sin levantar la medida, el juez "podrá permitir el acceso o uso de los bienes o activos
inmovilizados de manera preventiva para gastos básicos o extraordinarios". -/
def accesoABienes (enLaListaONU deTerceroDeBuenaFe gastoBasicoOExtraordinario autorizado : Bool) : Bool :=
  !bienInmovilizado enLaListaONU deTerceroDeBuenaFe || (gastoBasicoOExtraordinario && autorizado)

/-- Salir de la lista devuelve el acceso sin más condiciones. -/
theorem fuera_de_la_lista_libera (t g a : Bool) : accesoABienes false t g a = true := by
  simp [accesoABienes, bienInmovilizado]

/-- Art. 555: cuando la persona procesada va a juicio, el juez dispone la prohibición de enajenar y la
retención de las cuentas "por una cantidad equivalente al valor de la multa y a la reparación integral de la
víctima." En centavos. -/
def montoRetenido (multa reparacion : Nat) : Nat := multa + reparacion

/-- Lo retenido alcanza para pagar completas la reparación y la multa. -/
theorem retencion_cubre_todo (m r : Nat) : montoRetenido m r - r = m := by
  simp only [montoRetenido]; omega

/-- Un delito de uno a tres años con el salario básico de US$ 482: la multa máxima del Art. 70 son diez
salarios (US$ 4.820); con US$ 1.000 de reparación se retienen US$ 5.820. -/
example : (escalaDe (rangoAnios 1 3)).map
    (fun e => montoRetenido (multa e 48200).max 100000) = some 582000 := by decide

/-! ## Arts. 560, 562, 566 y 567: escritura y publicidad -/

/-- Los actos del proceso, para saber cuáles constan por escrito. -/
inductive ActoDelProceso where
  | denunciaOAcusacionParticular
  | constanciaDeInvestigacion
  | actaDeAudiencia
  | sentencia
  /-- Art. 560, numeral 4: "Los autos definitivos siempre que no se dicten en audiencias y las
  sentencias." -/
  | autoDefinitivo (dictadoEnAudiencia : Bool)
  | interposicionDeRecurso
  | alegato
  deriving Repr, DecidableEq

/-- Art. 560: el proceso es oral, pero "Deberán constar o reducir a escrito" los actos de sus cinco
numerales. -/
def constaPorEscrito : ActoDelProceso → Bool
  | .autoDefinitivo enAudiencia => !enAudiencia
  | .alegato => false
  | _ => true

/-- La materia de una audiencia, según el Art. 562. -/
inductive MateriaDeAudiencia where
  | delitoSexual
  | violenciaIntrafamiliar
  | contraLaEstructuraDelEstado
  | otra
  deriving Repr, DecidableEq

/-- Art. 562: "Las audiencias son públicas en todas las etapas procesales."

Art. 562: "Son reservadas las audiencias sobre delitos contra la integridad sexual y reproductiva, violencia
contra la mujer o miembros del núcleo familiar y contra la estructura del Estado constitucional." -/
def audienciaReservadaPorLey : MateriaDeAudiencia → Bool
  | .otra => false
  | _ => true

/-- Las tres causas del Art. 567 para restringir la publicidad. -/
structure CausasDeRestriccion where
  /-- Art. 567, numeral 1: "Se expone a daño psicológico a las niñas, niños o adolescentes que intervienen en
  el proceso." -/
  danoAMenores : Bool
  /-- Art. 567, numeral 2: "Se amenaza la imparcialidad o está en peligro la o el juzgador, víctimas, testigos,
  peritos y otros participantes en el proceso." -/
  peligroParaParticipantes : Bool
  /-- El delito es de los del numeral 3 (delincuencia organizada, terrorismo, trata y los demás). -/
  delitoDelNumeral3 : Bool
  deriving Repr, DecidableEq

/-- Art. 566: "La o el juzgador podrá ordenar a petición de parte, una o más de las siguientes medidas de
restricción", entre ellas cerrar la audiencia al público y a la prensa.

Art. 567: y solo de manera excepcional, "siempre que no atenten contra los derechos de los sujetos procesales y
atendiendo al principio de necesidad", por una de las tres causas. -/
def restriccionProcede (c : CausasDeRestriccion) (pideUnaParte necesaria respetaDerechos : Bool) : Bool :=
  pideUnaParte && necesaria && respetaDerechos &&
    (c.danoAMenores || c.peligroParaParticipantes || c.delitoDelNumeral3)

/-- Si el público puede entrar a la audiencia. -/
def audienciaAbiertaAlPublico (m : MateriaDeAudiencia) (cierreOrdenado : Bool) : Bool :=
  !audienciaReservadaPorLey m && !cierreOrdenado

/-- Un robo se juzga en público salvo que se ordene cerrar la audiencia; una violación, nunca. -/
example : audienciaAbiertaAlPublico .otra false = true ∧ audienciaAbiertaAlPublico .otra
      (restriccionProcede ⟨false, true, false⟩ true true true) = false ∧
    audienciaAbiertaAlPublico .delitoSexual false = false := by decide

end LeyesEcuador.COIP
