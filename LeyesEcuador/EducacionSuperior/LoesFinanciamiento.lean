import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.Educacion

/-!
# Patrimonio y financiamiento (Ley Orgánica de Educación Superior, Arts. 19 a 22, 28, 30 a 32, 34, 36 a 44)

Autor: Daniel Sánchez

A qué cuenta va cada ingreso, cuándo la Función Ejecutiva puede retener rentas,
qué obligaciones tienen las universidades particulares que reciben fondos del
Estado, cuánto se destina a investigación, qué tributos no se pagan y a dónde
va el patrimonio de una institución extinguida.

El mínimo de 6 % del Art. 36 se mide contra el presupuesto entero (I-2413). Si
una particular con fondos públicos no gasta todo en becas, reintegra el saldo;
si incumple una obligación, restituye toda la asignación del año (I-2414). La
actividad ajena al proceso académico pierde la exoneración aunque la haga la
misma institución (I-2415).

Los Arts. 42 y 43 rigen con las condiciones de la sentencia 12-11-IN/20
(R.O.-S. 90, 23-X-2020). Los montos van en centavos.

Fuente: Ley Orgánica de Educación Superior, texto consolidado de Lexis con
última reforma del 14-VIII-2026. El numeral 3 del Art. 30 lo sustituyó la ley
del R.O.-8S. 347, 14-VIII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.EducacionSuperior

/-! ## Art. 19: recintos -/

/-- Art. 19: los recintos "son inviolables y no podrán ser allanados sino en los
casos y términos en que puede serlo el domicilio de una persona". Es la regla
del Art. 355 de la Constitución. -/
def allanamientoDelRecinto (autorizacion ordenJudicial delitoFlagrante : Bool) : Bool :=
  Constitucion.allanamientoUniversitarioPermitido autorizacion ordenJudicial delitoFlagrante

/-! ## Arts. 20 y 21: ingresos y cuentas -/

/-- Literales del Art. 20 que son dinero. El literal a (bienes muebles e
inmuebles) no se acredita en cuentas. -/
inductive IngresoArt20 where
  | b_fopedeupo
  | c_recursosParaInstitutos
  | d_presupuestoGeneral
  | e_gratuidad
  | f_matriculasYAranceles
  | g_actividadesProductivas
  | h_herenciasYDonaciones
  | i_autogenerados
  | j_propiedadIntelectual
  | k_saldosComprometidos
  | l_conveniosConElGobierno
  | m_cooperacionInternacional
  | n_otros
  deriving DecidableEq, Repr

inductive CuentaDeDestino where
  | cuentaUnicaDelTesoro
  | cuentaPropiaEnElBancoCentral
  deriving DecidableEq, Repr

/-- Art. 21: los fondos de los "literales b), c), d), e), k), l) y n) del
artículo anterior" de las públicas "serán acreditados en las correspondientes
subcuentas de la Cuenta Única del Tesoro Nacional". Los de "los literales f,
g), h), i), j) y m) del artículo anterior serán acreditados y administrados en
cuentas recolectoras o cuentas corrientes, de cada institución de educación
superior, creadas en el Banco Central del Ecuador". -/
def cuentaDelIngreso : IngresoArt20 → CuentaDeDestino
  | .b_fopedeupo | .c_recursosParaInstitutos | .d_presupuestoGeneral | .e_gratuidad
  | .k_saldosComprometidos | .l_conveniosConElGobierno | .n_otros => .cuentaUnicaDelTesoro
  | .f_matriculasYAranceles | .g_actividadesProductivas | .h_herenciasYDonaciones
  | .i_autogenerados | .j_propiedadIntelectual | .m_cooperacionInternacional =>
      .cuentaPropiaEnElBancoCentral

/-- Art. 21: el ente rector de las finanzas "emitirá su autorización en el plazo
de quince días contados a partir de la solicitud"; "en caso contrario, las
instituciones podrán solicitar de manera directa la apertura de la respectiva
cuenta al Banco Central". Días de calendario desde la solicitud. -/
def puedePedirCuentaDirectamente (diasDesdeLaSolicitud : Nat) (autorizada : Bool) : Bool :=
  !autorizada && decide (15 < diasDesdeLaSolicitud)

example : puedePedirCuentaDirectamente 15 false = false ∧
    puedePedirCuentaDirectamente 16 false = true := by decide

/-- Arts. 20 y 21: los saldos comprometidos y no devengados se incorporan al
presupuesto siguiente "de manera obligatoria, automática e inmediata al inicio
del período fiscal", "sin que ello afecte sus asignaciones futuras". -/
def presupuestoSiguiente (asignacion saldoComprometidoEnEjecucion : Centavos) : Centavos :=
  asignacion + saldoComprometidoEnEjecucion

/-! ## Art. 22: privación de rentas -/

/-- Art. 22: "La Función Ejecutiva no podrá privar de sus rentas o asignaciones
presupuestarias, o retardar las transferencias a ninguna institución del
sistema, salvo en los casos previstos en esta Ley." -/
def puedeRetenerRentas (casoPrevistoEnLaLey : Bool) : Bool := casoPrevistoEnLaLey

/-- El Art. 355 de la Constitución da la misma prohibición sin la salvedad: en
los casos previstos en la ley, la LOES permite lo que ese texto no exceptúa. -/
theorem salvedad_que_la_constitucion_no_trae :
    puedeRetenerRentas true = true ∧
      Constitucion.ejecutivoPuedeIntervenirUniversidad .privarDeRentas = false ∧
      Constitucion.ejecutivoPuedeIntervenirUniversidad .retardarTransferencias = false := by
  decide

/-! ## Art. 30: particulares con fondos públicos -/

/-- Art. 30: las particulares que ya recibían rentas del Estado pueden seguir
recibiéndolas "si cumplen todas y cada una de las siguientes obligaciones". -/
structure ObligacionesConFondosPublicos where
  recibiaRentasAlEntrarEnVigenciaLaConstitucion : Bool
  acreditada : Bool
  bajoControlDeLaContraloria : Bool
  /-- "Destinar los recursos recibidos exclusivamente al otorgamiento de becas
  totales o parciales a estudiantes de escasos recursos económicos, en estudios
  de tercer nivel desde el inicio de la carrera". -/
  recursosSoloParaBecas : Bool
  eximeALosBecadosTotales : Bool
  cobraSoloLaDiferenciaALosParciales : Bool
  respetaEscalasRemunerativas : Bool
  deriving DecidableEq, Repr

def puedeSeguirRecibiendoRentas (o : ObligacionesConFondosPublicos) : Bool :=
  o.recibiaRentasAlEntrarEnVigenciaLaConstitucion && o.acreditada &&
    o.bajoControlDeLaContraloria && o.recursosSoloParaBecas && o.eximeALosBecadosTotales &&
    o.cobraSoloLaDiferenciaALosParciales && o.respetaEscalasRemunerativas

/-- Una universidad particular que no recibía rentas al entrar en vigencia la
Constitución no puede empezar a recibirlas por esta vía. -/
theorem no_hay_particulares_nuevas_con_rentas (o : ObligacionesConFondosPublicos)
    (h : o.recibiaRentasAlEntrarEnVigenciaLaConstitucion = false) :
    puedeSeguirRecibiendoRentas o = false := by simp [puedeSeguirRecibiendoRentas, h]

/-- Art. 30, numeral 5: "Los estudiantes matriculados con beca parcial pagarán
como máximo la diferencia entre el valor de la beca total y la beca parcial".
El numeral 4 exime al becado total "de cualquier pago de arancel y
matrícula". -/
def pagoMaximoDelBecado (becaTotal becaRecibida : Nat) : Nat := becaTotal - becaRecibida

/-- Beca y pago no suman más que la beca total, y el becado total no paga. -/
theorem beca_mas_pago (t b : Nat) (h : b ≤ t) :
    b + pagoMaximoDelBecado t b = t ∧ pagoMaximoDelBecado t t = 0 := by
  unfold pagoMaximoDelBecado
  omega

/-- Art. 30: las que no usen todo en becas "deberán reintegrar al Estado los
saldos no utilizados". Si se comprueba el incumplimiento de las obligaciones,
"deberán restituir al Estado, las asignaciones y rentas transferidas en el
correspondiente año fiscal, sin afectar a los estudiantes becados" (I-2414). -/
def devolucionAlEstado (transferido usadoEnBecas : Centavos) (incumplimientoComprobado : Bool) :
    Centavos :=
  if incumplimientoComprobado then transferido else transferido - usadoEnBecas

/-- Incumplir nunca sale más barato que dejar saldos. -/
theorem incumplir_devuelve_mas (t u : Centavos) :
    devolucionAlEstado t u false ≤ devolucionAlEstado t u true := by
  simp [devolucionAlEstado]

/-! ## Arts. 32, 34 y 36 -/

/-- Qué quiere hacer una institución con un bien recibido en donación o legado. -/
inductive DestinoDelBienDonado where
  | venderParaMantenerOIncrementarElPatrimonio
  | venderParaOtroFin
  | donarAOtraInstitucionDeEducacionSuperior
  | donarAOtraPersona
  deriving DecidableEq, Repr

/-- Art. 31: los bienes donados o legados "podrán ser enajenados exclusivamente
para mantener o incrementar el patrimonio de la institución beneficiaria de la
donación, o podrán ser donados a otras instituciones de educación superior
públicas o particulares". -/
def disposicionDelBienDonadoValida : DestinoDelBienDonado → Bool
  | .venderParaMantenerOIncrementarElPatrimonio => true
  | .donarAOtraInstitucionDeEducacionSuperior => true
  | _ => false

/-- Art. 32: las particulares "estarán exentas del uso obligatorio de programas
informáticos con software libre". Las públicas, para acceder a software con
licencia, "deberán justificar y sustentar la adquisición ante el órgano
colegiado superior". -/
def puedeUsarSoftwareConLicencia (publica aprobadoPorElColegiado : Bool) : Bool :=
  !publica || aprobadoPorElColegiado

/-- Art. 34: en las públicas "El endeudamiento únicamente puede ser usado para
programas y proyectos de inversión, para infraestructura y equipamiento, con
criterios de mejoramiento de la calidad." La limitación no está en el inciso de
las particulares. -/
def endeudamientoPermitido (publica cumpleConstitucionYLey esParaInversion : Bool) : Bool :=
  cumpleConstitucionYLey && (!publica || esParaInversion)

/-- Art. 36: la asignación para investigación, infraestructura tecnológica,
publicaciones, becas doctorales y patentes "será de al menos el 6% de sus
respectivos presupuestos" (I-2413). Rige en universidades y escuelas
politécnicas, públicas y particulares. -/
def asignacionParaInvestigacionValida (asignado presupuesto : Centavos) : Bool :=
  Constitucion.alMenos 6 100 asignado presupuesto

/-- Con un presupuesto de diez millones de dólares, el mínimo son seiscientos
mil. -/
example : asignacionParaInvestigacionValida (usd 600000) (usd 10000000) = true ∧
    asignacionParaInvestigacionValida (usd 600000 - 1) (usd 10000000) = false := by decide

/-! ## Arts. 28, 37 a 39: tributos -/

/-- Art. 37, literal a: las instituciones "están exentas del pago de toda clase
de impuestos y contribuciones fiscales, municipales, especiales o
adicionales". Art. 39: las actividades económicas "que sean ajenas al proceso
académico y a la gestión universitaria, no se beneficiarán del régimen de
exoneraciones o exenciones tributarias" (I-2415). -/
def exentaDeImpuestos (actividadEconomica ajenaAlProcesoAcademicoYALaGestion : Bool) : Bool :=
  !(actividadEconomica && ajenaAlProcesoAcademicoYALaGestion)

/-- Art. 37, literal c: el evento cultural o deportivo en locales propios "estará
exento de todo impuesto siempre y cuando sea en beneficio exclusivo de la
institución que lo organiza". -/
def eventoExento (enSusLocales beneficioExclusivo : Bool) : Bool :=
  enSusLocales && beneficioExclusivo

/-- Art. 38: exoneración de derechos aduaneros "siempre que justifiquen su
utilidad directa para la investigación o actividades académicas". -/
def importacionExonerada (utilidadDirectaJustificada : Bool) : Bool := utilidadDirectaJustificada

/-- Art. 28: las públicas tienen las exoneraciones de las demás instituciones
públicas "siempre y cuando esos ingresos sean destinados exclusivamente y de
manera comprobada a los servicios antes referidos". -/
def ingresosComplementariosExonerados (publica destinoExclusivoYComprobado : Bool) : Bool :=
  publica && destinoExclusivoYComprobado

/-! ## Arts. 40 y 41: bienes -/

/-- Financiamiento de una institución de educación superior. -/
inductive Financiamiento where
  | publica
  | particularConRentasDelEstado
  | particularSinFondosPublicos
  deriving DecidableEq, Repr

/-- Art. 40: las públicas y las particulares que reciben rentas del Estado "sólo
podrán hacer donaciones, a favor del sector público". -/
def donacionPermitida (f : Financiamiento) (aFavorDelSectorPublico : Bool) : Bool :=
  f == .particularSinFondosPublicos || aFavorDelSectorPublico

/-- Reparto del patrimonio de una institución extinguida, en centavos. -/
structure DestinoDelPatrimonio where
  paraLasPublicas : Nat
  segunElEstatuto : Nat
  deriving DecidableEq, Repr

/-- Art. 41: el patrimonio de una pública extinguida se destina a "fortalecer a
las instituciones de educación superior públicas". Si era particular con rentas
del Estado, "el monto equivalente al total de la asignación estatal" va a las
públicas y el resto sigue la regla de las que no reciben fondos: "su patrimonio
será destinado a fortalecer a la educación superior pública o particular, de
acuerdo a lo establecido en sus estatutos". El patrimonio se da después de
pagar las obligaciones laborales, legales y académicas. -/
def destinoDelPatrimonio (f : Financiamiento) (patrimonio asignacionEstatal : Nat) :
    DestinoDelPatrimonio :=
  match f with
  | .publica => ⟨patrimonio, 0⟩
  | .particularConRentasDelEstado =>
      ⟨min patrimonio asignacionEstatal, patrimonio - asignacionEstatal⟩
  | .particularSinFondosPublicos => ⟨0, patrimonio⟩

/-- El reparto agota el patrimonio en los tres casos: nada vuelve a los
promotores ni a los donantes. La sentencia 6-15-IN/20 desestimó la demanda de
quienes habían donado bienes y pedían recuperarlos. -/
theorem nada_vuelve_a_los_promotores (f : Financiamiento) (p a : Nat) :
    (destinoDelPatrimonio f p a).paraLasPublicas + (destinoDelPatrimonio f p a).segunElEstatuto
      = p := by
  cases f <;> simp only [destinoDelPatrimonio] <;> omega

/-! ## Arts. 42 a 44: información y coactiva -/

inductive DatoRemunerativo where
  | escala
  | remuneracionIndividual
  deriving DecidableEq, Repr

/-- Art. 43: las instituciones "obligatoriamente deberán publicar en su portal
electrónico las remuneraciones de sus autoridades, profesores, investigadores,
servidores y trabajadores". La sentencia 12-11-IN/20 condiciona la norma: en
las particulares basta publicar las escalas, "sin necesidad de incluir
información sobre la remuneración individualizada de todo el personal". -/
def publicacionObligatoria (publica : Bool) : DatoRemunerativo → Bool
  | .escala => true
  | .remuneracionIndividual => publica

/-- Art. 42: las instituciones envían cada año sus presupuestos y liquidaciones
"Para fines informativos y estadísticos". La sentencia 12-11-IN/20 precisa que
las normas "no facultan a los organismos de control a revisar la forma en la
cual las IES deciden ejecutar sus presupuestos". Usos permitidos de esa
información. -/
def usoPermitidoDelPresupuesto (esInformativoOEstadistico verificaFinSinLucro : Bool) : Bool :=
  esInformativoOEstadistico || verificaFinSinLucro

/-- Art. 44: "Las instituciones de educación superior públicas y los organismos
públicos que rigen el Sistema de Educación Superior, tienen derecho a ejercer
jurisdicción coactiva". Una universidad particular no la tiene, ni siquiera por
las rentas que recibe del Estado. -/
def ejerceCoactiva (f : Financiamiento) : Bool := f == .publica

theorem particular_no_ejerce_coactiva :
    ejerceCoactiva .particularConRentasDelEstado = false := by decide

end LeyesEcuador.EducacionSuperior
