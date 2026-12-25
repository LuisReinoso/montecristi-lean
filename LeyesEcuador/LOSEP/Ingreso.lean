import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.ServicioPublico

/-!
# Ingreso y reingreso al servicio público (LOSEP, Arts. 5, 9, 14 a 18, 20 y 86)

Autor: Daniel Sánchez

Requisitos para ingresar, inhabilidad por mora, condiciones para volver al
sector público después de una indemnización o de una destitución, y plazos
para posesionarse y registrar el nombramiento. Los requisitos que dependen de
un juicio (pleno ejercicio de derechos, preparación académica) se reciben como
datos. Un año tiene 365 días (I-02).

El requisito del concurso (Art. 5, literal h) es la misma regla del Art. 228
de la Constitución, y la declaración patrimonial (literal g) es la del
Art. 231: los dos se prueban contra `ServicioPublico.lean`.
-/

namespace LeyesEcuador.LOSEP

open Constitucion

/-! ## Art. 5: requisitos para el ingreso -/

/-- Lo que se comprueba de quien aspira a ingresar al servicio público. -/
structure Aspirante where
  /-- Años cumplidos. -/
  edad : Nat
  /-- Literal a: pleno ejercicio de los derechos. -/
  plenoEjercicioDeDerechos : Bool
  /-- Literal b: interdicción civil, concurso de acreedores o insolvencia
  fraudulenta declarada. -/
  interdiccionOConcurso : Bool
  /-- Literal c: alguna causal de prohibición para cargos públicos. -/
  prohibidoParaCargosPublicos : Bool
  /-- Literal d: preparación académica y competencias exigibles. -/
  cumplePreparacion : Bool
  /-- Literal e: sufragó, o tenía excusa, o no estaba obligado. -/
  sufragoOExcusado : Bool
  /-- Literal f: inhabilidad especial por mora (Art. 9). -/
  inhabilitadoPorMora : Bool
  /-- Literal g: presentó la declaración patrimonial juramentada. -/
  presentoDeclaracionPatrimonial : Bool
  /-- Literal h: ganó el concurso de méritos y oposición. -/
  ganoConcurso : Bool
  deriving Repr, DecidableEq

/-- Art. 5, literal h: "Haber sido declarado triunfador en el concurso de
méritos y oposición, salvo en los casos de las servidoras y servidores
públicos de elección popular o de libre nombramiento y remoción". -/
def cumpleLiteralH (cargo : TipoDeCargo) (ganoConcurso : Bool) : Bool :=
  ganoConcurso || !requiereConcurso cargo

/-- El literal h de la LOSEP es la regla del Art. 228 de la Constitución: se
cumple justamente cuando la Constitución no manda destituir a la autoridad
nominadora. -/
theorem literal_h_conforme_art228 (cargo : TipoDeCargo) (g : Bool) :
    cumpleLiteralH cargo g = !destituirALaNominadora cargo g := by
  cases cargo <;> cases g <;> rfl

/-- Art. 5, literal a: "Ser mayor de 18 años y estar en el pleno ejercicio de
los derechos previstos por la Constitución de la República". "Mayor de 18
años" se lee como "ha cumplido 18 años" (I-901). Los literales b a h, y el
literal i, que remite a "Los demás requisitos señalados en la Constitución de
la República y la Ley", se reciben como datos. -/
def cumpleRequisitosDeIngreso (cargo : TipoDeCargo) (a : Aspirante) : Bool :=
  decide (18 ≤ a.edad) && a.plenoEjercicioDeDerechos && !a.interdiccionOConcurso &&
    !a.prohibidoParaCargosPublicos && a.cumplePreparacion && a.sufragoOExcusado &&
    !a.inhabilitadoPorMora && a.presentoDeclaracionPatrimonial &&
    cumpleLiteralH cargo a.ganoConcurso

/-- Nadie menor de 18 años ingresa al servicio público. -/
theorem menor_no_ingresa (cargo : TipoDeCargo) (a : Aspirante) (h : a.edad < 18) :
    cumpleRequisitosDeIngreso cargo a = false := by
  have : decide (18 ≤ a.edad) = false := by simp only [decide_eq_false_iff_not]; omega
  simp [cumpleRequisitosDeIngreso, this]

/-- Quien ingresa presentó la declaración patrimonial, así que puede
posesionarse según el Art. 231 de la Constitución. -/
theorem ingreso_permite_posesion (cargo : TipoDeCargo) (a : Aspirante)
    (h : cumpleRequisitosDeIngreso cargo a = true) :
    puedePosesionarse a.presentoDeclaracionPatrimonial = true := by
  simp only [cumpleRequisitosDeIngreso, Bool.and_eq_true] at h
  simp [puedePosesionarse, h.1.2]

/-- Nadie ingresa a un puesto de carrera sin ganar el concurso. -/
theorem carrera_sin_concurso_no_ingresa (a : Aspirante) (h : a.ganoConcurso = false) :
    cumpleRequisitosDeIngreso .carrera a = false := by
  simp [cumpleRequisitosDeIngreso, cumpleLiteralH, requiereConcurso, h]

/-- Un aspirante de 25 años que cumple todo ingresa a la carrera. -/
example : cumpleRequisitosDeIngreso .carrera
    ⟨25, true, false, false, true, true, false, true, true⟩ = true := by decide

/-- Art. 5: las personas extranjeras residentes "Para ocupar puestos de
carrera, deberán tener una residencia en el país de al menos 5 años y haber
cumplido el respectivo concurso de méritos y oposición." Años completos de
residencia. -/
def extranjeroPuedeOcuparCarrera (aniosDeResidencia : Nat) (ganoConcurso : Bool) : Bool :=
  decide (5 ≤ aniosDeResidencia) && ganoConcurso

example : extranjeroPuedeOcuparCarrera 5 true = true := by decide
example : extranjeroPuedeOcuparCarrera 4 true = false := by decide

/-! ## Art. 9: inhabilidad especial por mora -/

/-- Art. 9: la mora con "entidades de derecho privado financiadas con el
cincuenta por ciento (50%) o más con recursos públicos" inhabilita. -/
def entidadCuentaParaLaMora (porcentajeDeRecursosPublicos : Nat) : Bool :=
  decide (50 ≤ porcentajeDeRecursosPublicos)

/-- Art. 9: también quienes "sean deudores del Estado por contribución o
servicio que tenga un año de ser exigible". Días desde que la deuda es
exigible. -/
def deudaPorContribucionInhabilita (diasDesdeQueEsExigible : Nat) : Bool :=
  decide (365 ≤ diasDesdeQueEsExigible)

/-- Art. 9: "Se exceptúan los nombramientos expedidos o contratos celebrados a
favor de personas que se encuentran en mora" si "se hace constar en la
declaración patrimonial juramentada de inicio de gestión, el detalle de la
deuda y del convenio o facilidades de pago suscrito entre el deudor y el
acreedor." Y: "No podrá aducirse inhabilidad especial por mora en ejercicio
de funciones". -/
def inhabilidadPorMora (enMora convenioDeclarado yaEnFunciones : Bool) : Bool :=
  enMora && !convenioDeclarado && !yaEnFunciones

/-- Un convenio de pago declarado levanta la inhabilidad. -/
theorem convenio_levanta_mora (m f : Bool) : inhabilidadPorMora m true f = false := by
  simp [inhabilidadPorMora]

/-- Quien ya ejerce funciones no puede ser removido por mora. -/
theorem mora_no_remueve (m c : Bool) : inhabilidadPorMora m c true = false := by
  simp [inhabilidadPorMora]

/-! ## Art. 14: reingreso después de una indemnización -/

/-- Art. 14: quien fue indemnizado por supresión "podrá reingresar al sector
público solamente si devuelve el monto de la indemnización recibida, menos el
valor resultante de la última remuneración que percibió multiplicado por el
número de meses que no prestó servicios en el sector público". Meses
completos (I-902). Si la resta es negativa no hay nada que devolver. -/
def devolucionPorSupresion (indemnizacion ultimaRemuneracion : Centavos)
    (mesesSinServicio : Nat) : Centavos :=
  indemnizacion - ultimaRemuneracion * mesesSinServicio

/-- Nunca se devuelve más de lo recibido. -/
theorem devolucion_le_indemnizacion (i r : Centavos) (m : Nat) :
    devolucionPorSupresion i r m ≤ i := Nat.sub_le _ _

/-- Cada mes fuera del sector público reduce lo que hay que devolver. -/
theorem devolucion_antitona (i r : Centavos) {m₁ m₂ : Nat} (h : m₁ ≤ m₂) :
    devolucionPorSupresion i r m₂ ≤ devolucionPorSupresion i r m₁ :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left r h) i

/-- Pasados tantos meses como remuneraciones cubre la indemnización, el
reingreso es gratuito. -/
theorem devolucion_se_agota (i r : Centavos) (m : Nat) (h : i ≤ r * m) :
    devolucionPorSupresion i r m = 0 := Nat.sub_eq_zero_of_le h

/-- Una indemnización de US$ 23.500 y una remuneración de US$ 1.000: tras
diez meses se devuelven US$ 13.500. -/
example : devolucionPorSupresion (usd 23500) (usd 1000) 10 = usd 13500 := by decide

/-- Cómo terminó la relación anterior y por qué se cobró. -/
inductive Separacion where
  /-- Indemnización por supresión del puesto. -/
  | supresion
  /-- "retiro voluntario, venta de renuncia y otras figuras similares". -/
  | retiroVoluntario
  /-- "compra de renuncia con indemnización". -/
  | compraDeRenuncia
  /-- Compra de renuncia que la institución impuso, figura que la Corte Constitucional
  expulsó (sentencia 26-18-IN/20). -/
  | compraDeRenunciaObligatoria
  /-- Renuncia voluntaria sin indemnización. -/
  | renunciaSinIndemnizacion
  deriving Repr, DecidableEq

/-- Cuánto debe devolver quien reingresa a un puesto de carrera.

Art. 14: quien recibió compensación por retiro voluntario reingresa "si
devolviere el valor de la indemnización percibida", y en la compra de
renuncia "para reingresar al sector público, a cualquier puesto, deberá devolver en
forma previa la totalidad de la indemnización percibida". Y: "Las ex servidoras o los ex servidores que habiendo renunciado
voluntariamente no recibieron indemnización alguna podrán reingresar al
sector público."

Art. 14: no devuelve nada quien reingresa "únicamente a cargos de
nombramiento provisional y a cargos o funciones de libre nombramiento y
remoción establecidos en esta ley", ni quien vuelve a la docencia
universitaria o la investigación. El modelo aplica esa exención también a la compra de
renuncia. Si la compra fue obligatoria no se devuelve nada en ningún puesto (I-917). -/
def devolucionParaReingresar (s : Separacion) (puestoExento : Bool)
    (indemnizacion ultimaRemuneracion : Centavos) (mesesSinServicio : Nat) : Centavos :=
  if puestoExento then 0 else
  match s with
  | .supresion => devolucionPorSupresion indemnizacion ultimaRemuneracion mesesSinServicio
  | .retiroVoluntario => indemnizacion
  | .compraDeRenuncia => indemnizacion
  | .compraDeRenunciaObligatoria => 0
  | .renunciaSinIndemnizacion => 0

/-- Sea cual sea la causa, nadie devuelve más de lo que recibió. -/
theorem devolucion_acotada (s : Separacion) (e : Bool) (i r : Centavos) (m : Nat) :
    devolucionParaReingresar s e i r m ≤ i := by
  unfold devolucionParaReingresar
  split
  · exact Nat.zero_le _
  · cases s
    · exact devolucion_le_indemnizacion i r m
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.zero_le _
    · exact Nat.zero_le _

/-- La supresión es la única separación indemnizada en que el tiempo fuera
del sector público rebaja la devolución. -/
example : devolucionParaReingresar .compraDeRenuncia false (usd 23500) (usd 1000) 10 =
    usd 23500 := by decide

/-! ## Art. 15: reingreso del destituido -/

/-- Art. 15: "La servidora o servidor público legalmente destituido no podrá
reingresar al sector público en un período de dos años, contados desde la
fecha de su destitución, pero su reingreso no podrá darse a la institución
del Estado, de la que fue destituido." Dos años son 730 días (I-02). -/
def destituidoPuedeReingresar (diasDesdeLaDestitucion : Nat) (mismaInstitucion : Bool) : Bool :=
  decide (2 * 365 ≤ diasDesdeLaDestitucion) && !mismaInstitucion

/-- A la institución que lo destituyó no vuelve nunca. -/
theorem nunca_a_la_misma (d : Nat) : destituidoPuedeReingresar d true = false := by
  simp [destituidoPuedeReingresar]

example : destituidoPuedeReingresar 729 false = false := by decide
example : destituidoPuedeReingresar 730 false = true := by decide

/-! ## Arts. 16 y 18: posesión y registro -/

/-- Art. 16: "El término para posesionarse del cargo público será de quince
días, contados a partir de la notificación y en caso de no hacerlo,
caducarán." El término se cuenta en días hábiles; el modelo recibe los días
ya contados (I-903). -/
def nombramientoCaducado (diasDesdeLaNotificacion : Nat) (seposesiono : Bool) : Bool :=
  !seposesiono && decide (15 < diasDesdeLaNotificacion)

example : nombramientoCaducado 15 false = false := by decide
example : nombramientoCaducado 16 false = true := by decide

/-- Art. 18: "Los nombramientos deberán ser registrados dentro del plazo de
quince días, en la Unidad de Administración de Talento Humano de la
respectiva entidad." Si no, el responsable "será sancionado
administrativamente". -/
def responsableDelRegistroSancionable (diasHastaElRegistro : Nat) : Bool :=
  decide (15 < diasHastaElRegistro)

/-! ## Art. 17: nombramientos provisionales y de prueba -/

/-- Art. 17, literal b.5: quien ingresa "se encuentra sujeto a evaluación
durante un periodo de tres meses, superado el cual, o, en caso de no haberse
practicado, se otorgará el nombramiento definitivo; si no superare la prueba
respectiva, cesará en el puesto." Resultado de la prueba: `none` si no se
evaluó. -/
def nombramientoDefinitivoTrasPrueba (mesesDePrueba : Nat) (resultado : Option Bool) :
    Bool :=
  decide (3 ≤ mesesDePrueba) && resultado.getD true

/-- Sin evaluación, pasados los tres meses, el nombramiento es definitivo. -/
theorem sin_evaluacion_definitivo {m : Nat} (h : 3 ≤ m) :
    nombramientoDefinitivoTrasPrueba m none = true := by
  simp [nombramientoDefinitivoTrasPrueba]; omega

/-- Art. 17, literal b.5: los ascendidos "serán evaluados dentro de un periodo
máximo de seis meses". -/
def evaluacionDeAscensoEnPlazo (mesesDesdeElAscenso : Nat) : Bool :=
  decide (mesesDesdeElAscenso ≤ 6)

/-- Art. 17, literal b.2: el nombramiento para reemplazar a quien está en
licencia sin remuneración "no podrá exceder el tiempo determinado para la
señalada licencia". -/
def duracionProvisionalValida (diasDelNombramiento diasDeLaLicencia : Nat) : Bool :=
  decide (diasDelNombramiento ≤ diasDeLaLicencia)

/-! ## Arts. 20 y 86: registro y carrera -/

/-- Art. 20: el responsable del registro "no inscribirá nombramientos o
contratos de las personas que no cumplan los requisitos previstos en esta
Ley". -/
def puedeInscribirse (cargo : TipoDeCargo) (a : Aspirante) : Bool :=
  cumpleRequisitosDeIngreso cargo a

/-- Art. 86: para la carrera, además de los requisitos generales, se
requiere "Haber sido declarado ganador del concurso de méritos y oposición,
lo que debe constar en el acta respectiva" y "Haber sido posesionado en el
cargo." -/
def ingresaALaCarrera (a : Aspirante) (cumpleRequisitosDelPuesto posesionado : Bool) : Bool :=
  cumpleRequisitosDeIngreso .carrera a && cumpleRequisitosDelPuesto && a.ganoConcurso &&
    posesionado

/-- Quien ingresa a la carrera puede inscribirse como cualquier servidor de
carrera. -/
theorem carrera_inscribible (a : Aspirante) (r p : Bool)
    (h : ingresaALaCarrera a r p = true) : puedeInscribirse .carrera a = true := by
  simp only [ingresaALaCarrera, Bool.and_eq_true] at h
  simp [puedeInscribirse, h.1.1.1]

end LeyesEcuador.LOSEP
