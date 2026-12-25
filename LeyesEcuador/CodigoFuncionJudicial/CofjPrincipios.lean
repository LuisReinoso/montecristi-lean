import LeyesEcuador.CodigoTributario.PlazosTributarios
import LeyesEcuador.Constitucion.FuncionJudicial
import LeyesEcuador.LOGJCC.ControlAbstracto

/-!
# Principios con consecuencia y responsabilidad del Estado (Código Orgánico de la Función Judicial, Arts. 4, 9, 12, 13, 16, 17, 19, 23, 23.1, 27, 32, 33 y 34)

Autor: Daniel Sánchez

El Código abre con una lista de principios. Este módulo toma los que tienen una condición o un
plazo: la consulta de norma y el efecto de su silencio, las costas de quien litiga con abuso, la
publicidad, la dedicación exclusiva, la mediación vedada en violencia intrafamiliar, y las acciones
contra el Estado y contra los jueces por el daño que causa la mala justicia.

Los plazos de meses y años se cuentan de fecha a fecha, sin prórroga por día inhábil (I-2501).
-/

namespace LeyesEcuador.CodigoFuncionJudicial

open CodigoTributario (Fecha sumarAnios sumarMeses)

/-- Una fecha está dentro de un plazo de `n` años que empezó en `inicio` si no pasa del día que
lleva la misma fecha `n` años después (I-2501). -/
def dentroDeAnios (inicio : Fecha) (n : Nat) (acto : Fecha) : Bool :=
  inicio.noDespues acto && acto.noDespues (sumarAnios inicio n)

/-- Lo mismo para un plazo de `n` meses (I-2501). -/
def dentroDeMeses (inicio : Fecha) (n : Nat) (acto : Fecha) : Bool :=
  inicio.noDespues acto && acto.noDespues (sumarMeses inicio n)

/-! ## Art. 4: la consulta de norma -/

/-- Art. 4: el juez, "sólo si tiene duda razonable y motivada de que una norma jurídica es contraria
a la Constitución o a los instrumentos internacionales de derechos humanos que establezcan derechos
más favorables que los reconocidos en la Constitución", suspende la causa y consulta. "No se
suspenderá la tramitación de la causa, si la norma jurídica impugnada por la jueza o juez es
resuelta en sentencia." -/
def suspendeYConsulta (dudaRazonableYMotivada normaResueltaEnSentencia : Bool) : Bool :=
  dudaRazonableYMotivada && !normaResueltaEnSentencia

/-- Art. 4: la Corte Constitucional resuelve "en un plazo no mayor a cuarenta y cinco días". "Si
transcurrido el plazo previsto la Corte no se pronuncia, el proceso seguirá sustanciándose." -/
def causaContinua (diasDesdeLaConsulta : Nat) (corteSePronuncio : Bool) : Bool :=
  corteSePronuncio || decide (45 < diasDesdeLaConsulta)

/-- Con el silencio de la Corte, la causa sigue el mismo día en que lo dice el Art. 142 de la
LOGJCC y en que el Art. 428 de la Constitución abre la acción del perjudicado. -/
theorem silencio_como_logjcc_y_constitucion (d : Nat) :
    causaContinua d false = LOGJCC.procesoSigueSinRespuesta d false ∧
      causaContinua d false = Constitucion.puedeAccionarPerjudicado d false := by
  rw [LOGJCC.consulta_como_la_constitucion]
  exact ⟨rfl, rfl⟩

example : causaContinua 45 false = false ∧ causaContinua 46 false = true := by decide

/-- Art. 4: si la Corte resuelve después del plazo, "la resolución no tendrá efecto retroactivo,
pero quedará a salvo la acción extraordinaria de protección por parte de quien hubiere sido
perjudicado". -/
def resolucionAlcanzaLoActuado (diaDeLaResolucion : Nat) : Bool := decide (diaDeLaResolucion ≤ 45)

/-- Art. 4: "El tiempo de suspensión de la causa no se computará para efectos de la prescripción de
la acción o del proceso." Días que cuentan para la prescripción. -/
def diasParaPrescripcion (diasTranscurridos diasDeSuspension : Nat) : Nat :=
  diasTranscurridos - diasDeSuspension

/-- Una consulta que agota los cuarenta y cinco días no acerca la prescripción: quien estaba a
tiempo antes de consultar lo sigue estando después. -/
theorem consulta_no_prescribe (corridos limite susp : Nat) (h : corridos ≤ limite) :
    diasParaPrescripcion (corridos + susp) susp ≤ limite := by
  simp only [diasParaPrescripcion]; omega

/-! ## Arts. 9 y 13: audiencias privadas y publicidad -/

/-- Art. 9: "no se permitirá la realización de audiencias o reuniones privadas o fuera de las etapas
procesales correspondientes, entre la jueza o el juez y las partes o sus defensores, salvo que se
notifique a la otra parte". El aviso es el del Art. 103, numeral 14, con cuarenta y ocho horas por
lo menos (`CofjCarrera.lean`). -/
def reunionPermitida (enLaEtapaProcesal privada notificadaALaOtraParte : Bool) : Bool :=
  (enLaEtapaProcesal && !privada) || notificadaALaOtraParte

/-- Una reunión privada necesita el aviso, aunque ocurra en la etapa que corresponde. -/
theorem privada_exige_aviso (e n : Bool) : reunionPermitida e true n = n := by
  cases e <;> cases n <;> rfl

/-- Art. 13: "Las actuaciones o diligencias judiciales serán públicas, salvo los casos en que la ley
prescriba que sean reservadas." "Solo podrán realizarse grabaciones oficiales de diligencias y
audiencias que permitan la constancia procesal de las mismas. En ningún caso las audiencias podrán
ser grabadas por medios de comunicación social". -/
def puedeGrabarAudiencia (grabacionOficial medioDeComunicacion : Bool) : Bool :=
  grabacionOficial && !medioDeComunicacion

/-- Que la audiencia sea pública no autoriza a la prensa a grabarla. -/
theorem publica_pero_sin_camaras :
    Constitucion.juicioEsPublico false = true ∧ ∀ o, puedeGrabarAudiencia o true = false := by
  refine ⟨rfl, ?_⟩; intro o; cases o <;> rfl

/-! ## Art. 12: gratuidad y costas -/

/-- Lo que paga quien pierde una causa por la que litigó con abuso, en centavos. -/
structure Costas where
  costasProcesales : Nat
  /-- Honorarios de la defensa de la parte afectada. -/
  honorariosDefensa : Nat
  /-- Gastos en que incurrió el Estado por esa conducta. -/
  gastosDelEstado : Nat
  deriving Repr, DecidableEq

/-- Art. 12: quien haya litigado de forma abusiva, maliciosa o temeraria "pagará las costas
procesales en que se hubiere incurrido, sin que en este caso se admita exención alguna." "Las costas
procesales incluirán los honorarios de la defensa profesional de la parte afectada por esta
conducta." Y "será condenado, además, a pagar al Estado los gastos en que hubiere incurrido por esta
causa." La regla no rige en "los servicios de índole administrativa que preste la Función Judicial,
ni a los servicios notariales." Fuera de esos casos las costas las regula la ley procesal, y aquí
son cero. -/
def costasPorAbuso (abusivoMaliciosoOTemerario servicioAdministrativoONotarial : Bool)
    (c : Costas) : Nat :=
  if abusivoMaliciosoOTemerario && !servicioAdministrativoONotarial then
    c.costasProcesales + c.honorariosDefensa + c.gastosDelEstado
  else 0

/-- Al litigante abusivo no se le descuenta nada: paga por lo menos los honorarios de su
contraparte. -/
theorem abuso_paga_honorarios (c : Costas) : c.honorariosDefensa ≤ costasPorAbuso true false c := by
  simp only [costasPorAbuso, Bool.not_false, Bool.and_self, ite_true]; omega

/-! ## Art. 16: dedicación exclusiva -/

/-- Otra ocupación de quien ocupa un cargo judicial permanente o de período. -/
inductive OtraOcupacion where
  | abogaciaLibre
  | otroCargo
  | docenciaUniversitaria
  | direccionUniversitaria
  | otroCargoTitularJudicial
  deriving Repr, DecidableEq

/-- Art. 16: el servicio judicial "es incompatible con el desempeño libre de la profesión de abogado
o de otro cargo público o privado, con excepción de la docencia universitaria, que la podrán ejercer
únicamente fuera de horario de trabajo." Dirigir una universidad "está prohibida por no constituir
ejercicio de la docencia universitaria. Tampoco se podrá desempeñar varios cargos titulares en la
Función Judicial." -/
def compatibleConCargoJudicial (o : OtraOcupacion) (fueraDeHorario : Bool) : Bool :=
  decide (o = .docenciaUniversitaria) && fueraDeHorario

/-- El Código sigue el Art. 174 de la Constitución: solo la docencia, y fuera de horario. -/
theorem dedicacion_como_constitucion (o : OtraOcupacion) (f : Bool) :
    compatibleConCargoJudicial o f =
      Constitucion.puedeTenerOtroEmpleo (decide (o = .docenciaUniversitaria)) f := rfl

/-- Ser rector no cuenta como docencia, ni siquiera fuera de horario. -/
theorem rectorado_prohibido (f : Bool) : compatibleConCargoJudicial .direccionUniversitaria f = false := by
  cases f <;> rfl

/-- Art. 16: los jueces no pueden "participar como candidatos en procesos de elección popular, salvo
que hayan renunciado a sus funciones seis meses antes de la fecha señalada para la elección". -/
def juezPuedeSerCandidato (renuncia : Option Fecha) (eleccion : Fecha) : Bool :=
  match renuncia with
  | none => false
  | some r => (sumarMeses r 6).noDespues eleccion

/-- Si la elección fuera el 14 de febrero de 2027, bastaría renunciar el 14 de agosto de 2026; el 15 ya
sería tarde. -/
example : juezPuedeSerCandidato (some ⟨2026, 8, 14⟩) ⟨2027, 2, 14⟩ = true ∧
    juezPuedeSerCandidato (some ⟨2026, 8, 15⟩) ⟨2027, 2, 14⟩ = false := by decide

/-- Quien sigue siendo juez no es candidato, como dice el Art. 174 de la Constitución. -/
theorem juez_en_funciones_no_es_candidato (e : Fecha) :
    juezPuedeSerCandidato none e = Constitucion.puedeSerCandidatoJuez true := rfl

/-! ## Arts. 17, 19, 23, 23.1 y 27: qué puede y qué debe resolver el juez -/

/-- Art. 17: el arbitraje y la mediación son parte del servicio de justicia, pero "En los casos de
violencia intrafamiliar, por su naturaleza, no se aplicará la mediación y arbitraje." La materia
transigible es la condición del Art. 190 de la Constitución. -/
def cabeMediacion (materiaTransigible violenciaIntrafamiliar : Bool) : Bool :=
  materiaTransigible && !violenciaIntrafamiliar

theorem violencia_sin_mediacion (m : Bool) : cabeMediacion m true = false := by cases m <;> rfl

/-- Arts. 19 y 27: los jueces resolverán "de conformidad con lo fijado por las partes como objeto del
proceso" y "atendiendo a los elementos aportados por las partes." En garantías jurisdiccionales, si
constatan una vulneración "que no fuera expresamente invocada por los afectados, las juezas y jueces
podrán pronunciarse sobre tal cuestión". -/
def puedePronunciarseSobre (invocadoPorLasPartes garantiaJurisdiccional vulneracionConstatada : Bool) :
    Bool :=
  invocadoPorLasPartes || (garantiaJurisdiccional && vulneracionConstatada)

/-- En un proceso ordinario lo no pedido no se resuelve, aunque el juez lo advierta. -/
theorem ordinario_no_va_mas_alla (v : Bool) : puedePronunciarseSobre false false v = false := rfl

/-- Art. 27: "No se exigirá prueba de los hechos públicos y notorios, debiendo la jueza o juez
declararlos en el proceso cuando los tome en cuenta para fundamentar su resolución." -/
def hechoPuedeFundarElFallo (probado notorio declaradoEnElProceso : Bool) : Bool :=
  probado || (notorio && declaradoEnElProceso)

theorem notorio_no_declarado_no_sirve : hechoPuedeFundarElFallo false true false = false := rfl

/-- Art. 23: "La desestimación por vicios de forma únicamente podrá producirse cuando los mismos
hayan ocasionado nulidad insanable o provocado indefensión en el proceso." -/
def desestimaPorForma (vicio nulidadInsanable indefension : Bool) : Bool :=
  vicio && (nulidadInsanable || indefension)

theorem vicio_inocuo_no_desestima : desestimaPorForma true false false = false := rfl

/-- Art. 23.1, agregado el 2 de octubre de 2026: "En todas las actuaciones de la administración de
justicia que involucren a niñas, niños y adolescentes se garantizará la aplicación obligatoria del
principio del interés superior del niño". No distingue materias ni la calidad en que participa. -/
def interesSuperiorObligatorio (involucraNinezOAdolescencia : Bool) : Bool :=
  involucraNinezOAdolescencia

/-! ## Arts. 32 a 34: el Estado y el juez responden por la mala justicia -/

/-- Causas por las que se demanda al Estado, según el Art. 32. -/
inductive CausaDeResponsabilidad where
  | errorJudicial
  | retardoOInadecuadaAdministracion
  | violacionDeTutelaJudicial
  | violacionDelDebidoProceso
  deriving Repr, DecidableEq

/-- Art. 32: "Las acciones por retardo injustificado o inadecuada administración de justicia,
violación del derecho a la tutela judicial efectiva, y por violaciones de los principios y reglas
del debido proceso requerirán declaración judicial previa." La lista omite el error judicial, que se
declara en el mismo juicio (I-2502). -/
def exigeDeclaracionPrevia : CausaDeResponsabilidad → Bool
  | .errorJudicial => false
  | _ => true

/-- Art. 32: "Estas reclamaciones caducarán en el plazo de cuatro años contados desde que se realizó
el último acto considerado como violatorio del derecho del perjudicado." -/
def accionContraElEstadoProcede (causa : CausaDeResponsabilidad) (declaracionPrevia : Bool)
    (ultimoActo demanda : Fecha) : Bool :=
  (declaracionPrevia || !exigeDeclaracionPrevia causa) && dentroDeAnios ultimoActo 4 demanda

/-- El plazo corre desde el último acto, no desde la declaración previa: quien la obtiene pasados
cuatro años ya no puede demandar. -/
theorem declaracion_tardia_no_revive (c : CausaDeResponsabilidad) :
    accionContraElEstadoProcede c true ⟨2022, 3, 10⟩ ⟨2026, 3, 11⟩ = false := by
  cases c <;> decide

example : accionContraElEstadoProcede .errorJudicial false ⟨2022, 3, 10⟩ ⟨2026, 3, 10⟩ = true ∧
    accionContraElEstadoProcede .violacionDelDebidoProceso false ⟨2022, 3, 10⟩ ⟨2026, 3, 10⟩ = false := by
  decide

/-- Art. 32: también hay reparación "cuando alguien haya sufrido prisión preventiva arbitraria y
haya sido luego sobreseído o absuelto mediante providencia ejecutoriada", y cuando la condena se
reforma o revoca "en virtud de un recurso de revisión". Las dos partes de la primera causa van
juntas: la absolución sola no basta. -/
def reparaPorPena (condenaRevocadaEnRevision prisionPreventivaArbitraria sobreseidoOAbsueltoEnFirme : Bool) :
    Bool :=
  condenaRevocadaEnRevision || (prisionPreventivaArbitraria && sobreseidoOAbsueltoEnFirme)

theorem absolucion_sola_no_repara : reparaPorPena false false true = false := rfl

/-- Art. 33: "De haber varios responsables, todos quedarán solidariamente obligados al reembolso del
monto total pagado más los intereses legales desde la fecha del pago y las costas judiciales." Lo que
se puede cobrar a cada responsable es el total, no una cuota. -/
def reembolsoExigibleACadaUno (_responsables pagado intereses costas : Nat) : Nat :=
  pagado + intereses + costas

theorem solidaridad_no_divide (n m p i c : Nat) :
    reembolsoExigibleACadaUno n p i c = reembolsoExigibleACadaUno m p i c := rfl

/-- Art. 33: el servidor aporta prueba de que los actos "no se debieron a dolo o negligencia suya,
sino a caso fortuito o a fuerza mayor. No se admitirá como causa de justificación el error
inexcusable ni la existencia de orden superior jerárquica." La sentencia 10-09-IN/22 condiciona el
artículo: la carga de la prueba es de la institución que repite. -/
def debeReembolsar (institucionPruebaDoloONegligencia casoFortuitoOFuerzaMayor
    _errorInexcusable _ordenSuperior : Bool) : Bool :=
  institucionPruebaDoloONegligencia && !casoFortuitoOFuerzaMayor

/-- Desde la sentencia 10-09-IN/22, si la institución no prueba nada, no hay reembolso. -/
theorem sin_prueba_no_hay_reembolso (f e o : Bool) : debeReembolsar false f e o = false := rfl

/-- Obedecer una orden no libera. -/
theorem orden_superior_no_libera (f e : Bool) : debeReembolsar true f e true = debeReembolsar true f e false :=
  rfl

/-- Art. 34: la demanda de daños contra jueces, fiscales y defensores va "ante la jueza o juez de lo
civil del domicilio de la parte demandada", y "la acción prescribirá en 4 años desde que se consumó
el daño." -/
def accionContraElJuezViva (danoConsumado demanda : Fecha) : Bool := dentroDeAnios danoConsumado 4 demanda

/-- La acción contra el Estado y la acción contra el juez duran lo mismo, pero parten de hechos
distintos: si el daño se consuma después del último acto, la acción contra el juez vence más tarde.
Aquí el acto es de enero y el daño de junio de 2022. -/
example : accionContraElEstadoProcede .errorJudicial false ⟨2022, 1, 5⟩ ⟨2026, 4, 1⟩ = false ∧
    accionContraElJuezViva ⟨2022, 6, 1⟩ ⟨2026, 4, 1⟩ = true := by decide

end LeyesEcuador.CodigoFuncionJudicial
