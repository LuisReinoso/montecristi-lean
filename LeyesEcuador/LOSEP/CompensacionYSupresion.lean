import LeyesEcuador.Basico

/-!
# Compensación por jubilación, supresión de puestos y edad de retiro (LOSEP, Arts. 60, 81, 89, 119 y 129)

Autor: Daniel Sánchez

El Art. 129 fija el beneficio por jubilación en salarios básicos unificados
por año de servicio, con un tope. La Disposición General Primera iguala a ese
monto la indemnización por supresión de partidas, y el Art. 119 manda pagar
lo mismo por muerte o incapacidad total y permanente. Las disposiciones
generales no van en el ledger; aquí se usan sin citarlas.

El salario básico es un dato. El Art. 129 lo fija al 1 de enero de 2015; los
ejemplos usan US$ 354, el valor de ese año (I-908). Los años de servicio son
años completos (I-02).
-/

namespace LeyesEcuador.LOSEP

/-! ## Art. 129: beneficio por jubilación -/

/-- Art. 129: quienes se acojan a la jubilación "tendrán derecho a recibir por
una sola vez cinco salarios básicos unificados del trabajador privado por
cada año de servicio contados a partir del quinto año y hasta un monto máximo
de ciento cincuenta salarios básicos unificados del trabajador privado en
total". Salarios básicos que corresponden. El modelo exige cinco años y
cuenta todos los años de servicio (I-909). -/
def salariosPorJubilacion (aniosDeServicio : Nat) : Nat :=
  if aniosDeServicio < 5 then 0 else min (5 * aniosDeServicio) 150

/-- La otra lectura del Art. 129: solo cuentan los años desde el quinto
(I-909). -/
def salariosPorJubilacionDesdeElQuinto (aniosDeServicio : Nat) : Nat :=
  if aniosDeServicio < 5 then 0 else min (5 * (aniosDeServicio - 4)) 150

/-- Art. 129: el monto se calcula "de conformidad con el salario básico
unificado vigente al 1 de enero del 2015". -/
def compensacionPorJubilacion (salarioBasico2015 : Centavos) (aniosDeServicio : Nat) :
    Centavos :=
  salariosPorJubilacion aniosDeServicio * salarioBasico2015

/-- Nunca se pagan más de ciento cincuenta salarios básicos. -/
theorem jubilacion_tope (n : Nat) : salariosPorJubilacion n ≤ 150 := by
  simp only [salariosPorJubilacion]; split <;> omega

/-- Más años de servicio nunca dan menos. -/
theorem jubilacion_monotona {a b : Nat} (h : a ≤ b) :
    salariosPorJubilacion a ≤ salariosPorJubilacion b := by
  simp only [salariosPorJubilacion]; split <;> split <;> omega

/-- Con treinta años se llega al tope. -/
theorem tope_a_los_treinta {n : Nat} (h : 30 ≤ n) : salariosPorJubilacion n = 150 := by
  simp only [salariosPorJubilacion]; split <;> omega

/-- Las dos lecturas difieren en veinte salarios básicos hasta que la primera
llega al tope, y nunca en más. -/
theorem lecturas_difieren_en_veinte (n : Nat) :
    salariosPorJubilacionDesdeElQuinto n ≤ salariosPorJubilacion n ∧
      salariosPorJubilacion n ≤ salariosPorJubilacionDesdeElQuinto n + 20 := by
  simp only [salariosPorJubilacion, salariosPorJubilacionDesdeElQuinto]
  split <;> omega

/-- Con la segunda lectura, el tope llega a los treinta y cuatro años. -/
example : salariosPorJubilacionDesdeElQuinto 33 = 145 := by decide
example : salariosPorJubilacionDesdeElQuinto 34 = 150 := by decide

/-- Con cuatro años no hay beneficio; con cinco, veinticinco salarios
básicos (US$ 8.850 con el salario de 2015). -/
example : salariosPorJubilacion 4 = 0 := by decide
example : compensacionPorJubilacion (usd 354) 5 = usd 8850 := by decide

/-- El tope con el salario de 2015 es US$ 53.100. -/
example : compensacionPorJubilacion (usd 354) 40 = usd 53100 := by decide

/-- Art. 129: "En caso de reingreso al sector público, el jubilado que ya
recibió este beneficio, no tendrá derecho a recibirlo nuevamente." -/
def compensacionAlJubilarse (yaLaRecibio : Bool) (salarioBasico2015 : Centavos)
    (aniosDeServicio : Nat) : Centavos :=
  if yaLaRecibio then 0 else compensacionPorJubilacion salarioBasico2015 aniosDeServicio

/-- Art. 129: "Los jubilados y quienes reciban pensiones de retiro solamente
podrán reingresar al sector público en caso de ocupar puestos de libre
nombramiento y remoción y aquellos comprendidos dentro de la escala del nivel
jerárquico superior, así como puestos de docencia universitaria e
investigación científica." -/
def jubiladoPuedeReingresar (libreNombramientoOJerarquicoSuperior docenciaOInvestigacion : Bool) :
    Bool :=
  libreNombramientoOJerarquicoSuperior || docenciaOInvestigacion

/-! ## Supresión de puestos y Art. 119 -/

/-- Indemnización por supresión de partidas. La Disposición General Primera
la iguala al monto del Art. 129. -/
def indemnizacionPorSupresion (salarioBasico2015 : Centavos) (aniosDeServicio : Nat) :
    Centavos :=
  compensacionPorJubilacion salarioBasico2015 aniosDeServicio

/-- Art. 119: "De suscitarse el fallecimiento o incapacidad total permanente,
la servidora o servidor o sus herederos en su caso, serán indemnizados de
acuerdo con los límites y cálculos establecidos para el caso de la supresión
de puestos." -/
def indemnizacionPorFallecimientoOIncapacidad (salarioBasico2015 : Centavos)
    (aniosDeServicio : Nat) : Centavos :=
  indemnizacionPorSupresion salarioBasico2015 aniosDeServicio

/-- Supresión, jubilación y fallecimiento se pagan con la misma regla. -/
theorem tres_indemnizaciones_iguales (s : Centavos) (n : Nat) :
    indemnizacionPorSupresion s n = compensacionPorJubilacion s n ∧
      indemnizacionPorFallecimientoOIncapacidad s n = compensacionPorJubilacion s n :=
  ⟨rfl, rfl⟩

/-- Art. 60: "Para la supresión de puestos no se considerarán los puestos que
ocupen las personas con discapacidad severa o quienes tengan a su cuidado y
responsabilidad un hijo, cónyuge, conviviente en unión de hecho o progenitor
con un grado severo de discapacidad". Tampoco "los puestos que ocupen las
mujeres embarazadas, aquellas que se encuentren gozando de su licencia de
maternidad o del permiso para cuidados del recién nacido". -/
structure Ocupante where
  discapacidadSevera : Bool
  cuidaAFamiliarConDiscapacidadSevera : Bool
  embarazada : Bool
  enLicenciaDeMaternidad : Bool
  enPermisoDeLactancia : Bool
  deriving Repr, DecidableEq

/-- El puesto puede suprimirse si quien lo ocupa no está protegido. -/
def puestoSuprimible (o : Ocupante) : Bool :=
  !(o.discapacidadSevera || o.cuidaAFamiliarConDiscapacidadSevera || o.embarazada ||
    o.enLicenciaDeMaternidad || o.enPermisoDeLactancia)

/-- Una servidora embarazada no pierde su puesto por supresión. -/
theorem embarazada_protegida (o : Ocupante) (h : o.embarazada = true) :
    puestoSuprimible o = false := by
  simp [puestoSuprimible, h]

/-- Art. 60: "La supresión de puesto implica la eliminación de la partida
respectiva y la prohibición de crearla nuevamente durante dos años, salvo
casos debidamente justificados mediante el respectivo informe técnico".
Dos años son 730 días (I-02). -/
def partidaPuedeCrearseDeNuevo (diasDesdeLaSupresion : Nat) (informeTecnico : Bool) : Bool :=
  decide (2 * 365 ≤ diasDesdeLaSupresion) || informeTecnico

/-- Art. 60: "La entidad que suprima partidas, no podrá celebrar contratos
ocasionales en el ejercicio fiscal en curso, en puestos de la misma
denominación." -/
def ocasionalPermitidoTrasSupresion (mismoEjercicioFiscal mismaDenominacion : Bool) : Bool :=
  !(mismoEjercicioFiscal && mismaDenominacion)

/-- Art. 89, literal b: los servidores de carrera tienen "Derecho preferente,
a que en caso de supresión de su actual puesto, sea trasladado a puestos
vacantes de naturaleza similar." Qué recibe un servidor de carrera cuyo
puesto se suprime. -/
inductive EfectoDeLaSupresion where
  | traslado
  | indemnizacion
  deriving Repr, DecidableEq

def efectoDeLaSupresion (hayVacanteSimilar : Bool) : EfectoDeLaSupresion :=
  if hayVacanteSimilar then .traslado else .indemnizacion

/-- Art. 89, literal a: los servidores de carrera "Solo serán destituidos por
las causas determinadas en esta Ley y luego del correspondiente sumario
administrativo". -/
def destitucionValida (causaLegal sumario : Bool) : Bool := causaLegal && sumario

/-! ## Art. 81: edad -/

/-- Art. 81: cumplidos "los sesenta y cinco (65) años de edad, habrán llegado
al tope máximo de su carrera en el servicio público, independientemente del
grado en el cual se encuentren ubicados, sin que puedan ascender." -/
def puedeAscenderPorEdad (edad : Nat) : Bool := decide (edad < 65)

/-- Art. 81: a quienes desde esa edad "cumplan los requisitos establecidos en
las leyes de la seguridad social para la jubilación y requieran retirarse
voluntariamente del servicio público, se les podrá aceptar su petición". -/
def puedePedirRetiroVoluntario (edad : Nat) (requisitosDeJubilacion : Bool) : Bool :=
  decide (65 ≤ edad) && requisitosDeJubilacion

/-- Art. 81: "Las servidoras y servidores, a los setenta (70) años de edad,
que cumplan los requisitos establecidos en las leyes de la seguridad social
para la jubilación, obligatoriamente tendrán que retirarse del servicio
público y cesarán en su puesto." -/
def retiroObligatorio (edad : Nat) (requisitosDeJubilacion : Bool) : Bool :=
  decide (70 ≤ edad) && requisitosDeJubilacion

/-- Art. 81, último inciso: "Será excepcional la jubilación obligatoria por razones de edad, en las
Instituciones del Sistema de Educación Superior". Lo agregó la ley del R.O.-7S. 38, 14-V-2025. Ahí la
regla de los setenta años solo opera si hay un caso excepcional, que la ley no define y se recibe como
dato. A los docentes, además, los protege el Art. 70 de la Ley de Educación Superior (I-2403). -/
def retiroObligatorioSegunInstitucion (edad : Nat)
    (requisitosDeJubilacion educacionSuperior casoExcepcional : Bool) : Bool :=
  retiroObligatorio edad requisitosDeJubilacion && (!educacionSuperior || casoExcepcional)

/-- Con setenta años y requisitos, el servidor de un ministerio debe retirarse y el de una universidad,
no, salvo un caso excepcional. -/
example : retiroObligatorioSegunInstitucion 70 true false false = true ∧
    retiroObligatorioSegunInstitucion 70 true true false = false ∧
    retiroObligatorioSegunInstitucion 70 true true true = true := by decide

/-- Quien debe retirarse por edad ya podía pedir el retiro voluntario y ya no
podía ascender. -/
theorem obligatorio_implica_voluntario (e : Nat) (r : Bool)
    (h : retiroObligatorio e r = true) :
    puedePedirRetiroVoluntario e r = true ∧ puedeAscenderPorEdad e = false := by
  simp only [retiroObligatorio, puedePedirRetiroVoluntario, puedeAscenderPorEdad,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  obtain ⟨h1, h2⟩ := h
  exact ⟨⟨by omega, h2⟩, by omega⟩

/-- Sin los requisitos de la seguridad social, nadie se retira
obligatoriamente, tenga la edad que tenga. -/
theorem sin_requisitos_no_hay_retiro (e : Nat) : retiroObligatorio e false = false := by
  simp [retiroObligatorio]

end LeyesEcuador.LOSEP
