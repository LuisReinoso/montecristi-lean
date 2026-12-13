import LeyesEcuador.CodigoTrabajo.Maternidad
import LeyesEcuador.CodigoTrabajo.Vacaciones
import LeyesEcuador.LOSEP.Nepotismo

/-!
# Licencias, vacaciones y permisos (LOSEP, Arts. 27 a 29 y 32 a 34)

Autor: Daniel Sánchez

Licencias con y sin remuneración, vacaciones anuales y permisos de las
servidoras y servidores públicos. Los días de licencia son días corridos, una
semana tiene siete días (como en `Maternidad.lean`) y un mes de vacaciones
tiene treinta días.

Varias licencias repiten el Art. 152 del Código del Trabajo: maternidad,
paternidad, adopción y cesantía se prueban iguales a las de
`Maternidad.lean`. Las vacaciones de la LOSEP (treinta días) se comparan con
las del Art. 69 del Código.
-/

namespace LeyesEcuador.LOSEP

/-! ## Art. 27: licencias con remuneración -/

/-- Art. 27, literal a: licencia "Por enfermedad que determine imposibilidad
física o psicológica, debidamente comprobada, para la realización de sus
labores, hasta por tres meses; e, igual período podrá aplicarse para su
rehabilitación". Meses de licencia por enfermedad y por rehabilitación. -/
def licenciaPorEnfermedadValida (mesesDeEnfermedad mesesDeRehabilitacion : Nat) : Bool :=
  decide (mesesDeEnfermedad ≤ 3) && decide (mesesDeRehabilitacion ≤ 3)

/-- Con la rehabilitación, la licencia por enfermedad no pasa de seis meses. -/
theorem enfermedad_hasta_seis_meses (e r : Nat) (h : licenciaPorEnfermedadValida e r = true) :
    e + r ≤ 6 := by
  simp only [licenciaPorEnfermedadValida, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Art. 27, literal c: "Por maternidad, toda servidora pública tiene derecho
a una licencia con remuneración de doce (12) semanas por el nacimiento de su
hija o hijo; en caso de nacimiento múltiple el plazo se extenderá por diez
días adicionales." -/
def licenciaMaternidad (nacimientoMultiple : Bool) : Nat :=
  12 * 7 + (if nacimientoMultiple then 10 else 0)

/-- La licencia de maternidad de una servidora pública es la de una
trabajadora privada (Art. 152 del Código del Trabajo). -/
theorem maternidad_igual_codigo (m : Bool) :
    licenciaMaternidad m = CodigoTrabajo.licenciaMaternidadDias m := rfl

/-- Art. 27, literal d: "Por paternidad, el servidor público tiene derecho a
licencia con remuneración por el plazo de quince (15) días contados desde el
nacimiento de su hija o hijo cuando el parto es normal; en los casos de
nacimiento múltiple o por cesárea se ampliará por cinco días más".

Literal e: "En los casos de nacimientos prematuros o en condiciones de
cuidado especial, se prolongará la licencia por paternidad con remuneración
por ocho días más; y, cuando hayan nacido con una enfermedad degenerativa,
terminal o irreversible o con un grado de discapacidad severa, el padre podrá
tener licencia con remuneración por veinte y cinco días". Los veinticinco
días se leen como total, igual que en el Código del Trabajo (I-105). -/
def licenciaPaternidad (n : CodigoTrabajo.NacimientoDelHijo) : Nat :=
  let base := 15 + (if n.multiple || n.cesarea then 5 else 0) +
    (if n.prematuroOCuidadoEspecial then 8 else 0)
  if n.enfermedadGraveODiscapacidadSevera then max base 25 else base

/-- La licencia de paternidad es la del Art. 152 del Código del Trabajo. -/
theorem paternidad_igual_codigo (n : CodigoTrabajo.NacimientoDelHijo) :
    licenciaPaternidad n = CodigoTrabajo.licenciaPaternidadDias n := rfl

/-- Art. 27, literal g: "Los padres adoptivos tendrán derecho a una licencia
adopción por treinta (30) días a partir del egresamiento de la persona de la
entidad encargada del acogimiento institucional". -/
def licenciaAdopcion : Nat := 30

theorem adopcion_igual_codigo : licenciaAdopcion = CodigoTrabajo.licenciaAdopcionDias := rfl

/-- Art. 27, literal h: "La servidora o servidor público tendrá derecho a
veinte y cinco días de licencia con remuneración para atender los casos de
hija(s) o hijo(s) hospitalizados o con patologías degenerativas, licencia que
podrá ser tomada en forma conjunta, continua o alternada." Cada tramo es una
parte de los veinticinco días (I-107). -/
def licenciaHijoHospitalizadoValida (tramos : List Nat) : Bool :=
  decide (tramos.sum ≤ 25)

theorem hijo_hospitalizado_igual_codigo (tramos : List Nat) :
    licenciaHijoHospitalizadoValida tramos =
      CodigoTrabajo.licenciaHijoHospitalizadoValida tramos := rfl

/-- Por qué se pide la licencia por calamidad doméstica. -/
inductive Calamidad where
  /-- Fallecimiento, accidente o enfermedad grave de una persona con este
  vínculo. -/
  | dePariente (v : Vinculo)
  /-- Siniestro que afecta gravemente la propiedad o los bienes. -/
  | siniestro
  deriving Repr, DecidableEq

/-- Art. 27, literal i: calamidad doméstica de "los parientes hasta el
segundo grado de consanguinidad o segundo de afinidad". "Para el caso del
cónyuge o conviviente en unión de hecho legalmente reconocida, del padre,
madre o hijos" se concede licencia "hasta por ocho días, al igual que para el
caso de siniestros que afecten gravemente la propiedad o los bienes de la
servidora o servidor. Para el resto de parientes contemplados en este
literal, se concederá la licencia hasta por tres días". Padres e hijos son el
primer grado de consanguinidad. -/
def maximoPorCalamidad : Calamidad → Nat
  | .siniestro => 8
  | .dePariente .conyuge => 8
  | .dePariente .unionDeHecho => 8
  | .dePariente (.consanguinidad 1) => 8
  | .dePariente v => if parienteHasta 2 2 v then 3 else 0

/-- Un hermano (segundo grado) da tres días; un suegro (primero de afinidad),
también tres; un primo (cuarto grado), ninguno. -/
example : maximoPorCalamidad (.dePariente (.consanguinidad 2)) = 3 := by decide
example : maximoPorCalamidad (.dePariente (.afinidad 1)) = 3 := by decide
example : maximoPorCalamidad (.dePariente (.consanguinidad 4)) = 0 := by decide
example : maximoPorCalamidad (.dePariente (.consanguinidad 1)) = 8 := by decide

/-- La licencia por calamidad nunca pasa de ocho días. -/
theorem calamidad_le_ocho (c : Calamidad) : maximoPorCalamidad c ≤ 8 := by
  unfold maximoPorCalamidad
  split
  all_goals first
    | decide
    | (split <;> decide)

/-- Art. 27, literal i: "en caso de requerir tiempo adicional, se lo
contabilizará con cargo a vacaciones". Días que se descuentan de
vacaciones. -/
def calamidadConCargoAVacaciones (c : Calamidad) (diasUsados : Nat) : Nat :=
  diasUsados - maximoPorCalamidad c

/-- Art. 27, literal j: "Por matrimonio, tres días en total." -/
def licenciaMatrimonio : Nat := 3

/-! ## Art. 28: licencias sin remuneración -/

/-- Art. 28, literal a: "la Jefa o el Jefe de una oficina, podrá conceder
licencia sin remuneración hasta por quince días calendario; y, con
aprobación de la autoridad nominadora respectiva o su delegada o delegado,
hasta por sesenta días, durante cada año de servicio". Días ya concedidos en
el año de servicio, más los que se piden. -/
def licenciaSinRemuneracionAutorizable (diasEnElAnio : Nat) (apruebaLaAutoridad : Bool) : Bool :=
  if apruebaLaAutoridad then decide (diasEnElAnio ≤ 60) else decide (diasEnElAnio ≤ 15)

/-- Lo que puede conceder el jefe también lo puede aprobar la autoridad. -/
theorem jefe_dentro_de_autoridad (d : Nat) (h : licenciaSinRemuneracionAutorizable d false = true) :
    licenciaSinRemuneracionAutorizable d true = true := by
  simp only [licenciaSinRemuneracionAutorizable, decide_eq_true_eq, Bool.false_eq_true,
    ↓reduceIte] at *
  omega

/-- Art. 28, literal b: licencia para estudios de posgrado "siempre que la
servidora o servidor hubiere cumplido al menos dos años de servicio en la
institución donde trabaja". Días de servicio (I-02). -/
def licenciaParaPosgrado (diasEnLaInstitucion : Nat) (autorizada : Bool) : Bool :=
  autorizada && decide (2 * 365 ≤ diasEnLaInstitucion)

/-- Art. 28, literal f: "tendrán derecho a una licencia opcional y voluntaria
sin remuneración, hasta por doce (12) meses adicionales, para atender al
cuidado de los hijos, dentro de los primeros quince (15) meses de vida del
niño o niña." Meses de vida del hijo al terminar la licencia. -/
def licenciaCuidadoHijosValida (mesesSolicitados mesesDeVidaAlTerminar : Nat) : Bool :=
  decide (mesesSolicitados ≤ 12) && decide (mesesDeVidaAlTerminar ≤ 15)

/-- La licencia para el cuidado de los hijos de la LOSEP es más corta que la
del Art. 152.1 del Código del Trabajo (quince meses): toda licencia válida en
la LOSEP lo es también en el Código. -/
theorem cuidado_hijos_dentro_del_codigo (m v : Nat) (h : licenciaCuidadoHijosValida m v = true) :
    CodigoTrabajo.licenciaSinRemuneracionValida m = true := by
  simp only [licenciaCuidadoHijosValida, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [CodigoTrabajo.licenciaSinRemuneracionValida, decide_eq_true_eq]
  omega

/-- Trece meses caben en el Código del Trabajo, no en la LOSEP. -/
example : licenciaCuidadoHijosValida 13 14 = false ∧
    CodigoTrabajo.licenciaSinRemuneracionValida 13 = true := ⟨rfl, rfl⟩

/-- Art. 28, literal f: los padres "podrán solicitar dentro de los 3 días
posteriores a la terminación de la licencia o permiso de paternidad o
maternidad los fondos de cesantía que tuvieren acumulados, los mismos que
serán entregados el día sesenta y uno (61) contados a partir de la
presentación de la solicitud". Son los plazos del Art. 152.1 del Código del
Trabajo (I-106). -/
def cesantiaEnPlazo (diasTrasLaLicencia : Nat) : Bool := decide (diasTrasLaLicencia ≤ 3)

def diaDeEntregaDeCesantia (diaDeLaSolicitud : Nat) : Nat := diaDeLaSolicitud + 61

theorem cesantia_igual_codigo (d s : Nat) :
    cesantiaEnPlazo d = CodigoTrabajo.cesantiaSolicitadaEnPlazo d ∧
      diaDeEntregaDeCesantia s = CodigoTrabajo.diaDeEntregaDeCesantia s := ⟨rfl, rfl⟩

/-! ## Art. 29: vacaciones -/

/-- Art. 29: "Toda servidora o servidor público tendrá derecho a disfrutar de
treinta días de vacaciones anuales pagadas después de once meses de servicio
continuo." Días de vacaciones ganados tras `meses` de servicio continuo en el
período. -/
def diasDeVacaciones (mesesDeServicioContinuo : Nat) : Nat :=
  if 11 ≤ mesesDeServicioContinuo then 30 else 0

/-- Un servidor adulto nunca tiene menos vacaciones que un trabajador del
Código del Trabajo (Art. 69), aun con quince días de antigüedad: el Código
llega a treinta días como máximo. -/
theorem vacaciones_ge_codigo (edad anios : Nat) (h : 18 ≤ edad) :
    CodigoTrabajo.diasVacaciones edad anios ≤ diasDeVacaciones 11 := by
  simpa [diasDeVacaciones] using CodigoTrabajo.vacaciones_maximas edad anios h

/-- Con menos de cinco años de servicio, el servidor público tiene el doble
que el trabajador privado adulto. -/
theorem vacaciones_doble_al_inicio (edad anios : Nat) (he : 18 ≤ edad) (ha : anios ≤ 5) :
    diasDeVacaciones 11 = 2 * CodigoTrabajo.diasVacaciones edad anios := by
  have h16 : ¬ edad < 16 := by omega
  have h18 : ¬ edad < 18 := by omega
  simp only [diasDeVacaciones, CodigoTrabajo.diasVacaciones, CodigoTrabajo.vacacionesBase,
    CodigoTrabajo.vacacionesAntiguedad, h16, h18, ↓reduceIte, Nat.le_refl]
  omega

/-- Art. 29: "Las vacaciones podrán ser acumuladas hasta por sesenta días."
Art. 32: las licencias no son acumulables "con excepción de las vacaciones
que podrán acumularse hasta por dos períodos". Días acumulados que se
conservan (I-906). -/
def vacacionesAcumuladas (diasNoGozados : Nat) : Nat := min diasNoGozados 60

/-- El tope de sesenta días del Art. 29 es el de dos períodos del Art. 32. -/
theorem sesenta_dias_son_dos_periodos : 60 = 2 * diasDeVacaciones 11 := rfl

/-- Art. 29: "Este derecho no podrá ser compensado en dinero, salvo en el
caso de cesación de funciones en que se liquidarán las vacaciones no gozadas
de acuerdo al valor percibido o que debió percibir por su última vacación."
Un día no gozado vale la treintava parte de lo que se pagó por la última
vacación de treinta días (I-906). -/
def liquidacionDeVacaciones (cesa : Bool) (valorUltimaVacacion : Centavos)
    (diasNoGozados : Nat) : Centavos :=
  if cesa then valorUltimaVacacion * vacacionesAcumuladas diasNoGozados / 30 else 0

/-- Mientras no cese, nada se paga en dinero. -/
theorem sin_cesacion_sin_dinero (v : Centavos) (d : Nat) :
    liquidacionDeVacaciones false v d = 0 := rfl

/-- Al cesar, se pagan como máximo dos vacaciones. -/
theorem liquidacion_le_dos_vacaciones (v : Centavos) (d : Nat) :
    liquidacionDeVacaciones true v d ≤ 2 * v := by
  simp only [liquidacionDeVacaciones, ↓reduceIte, vacacionesAcumuladas]
  apply Nat.div_le_of_le_mul
  have : min d 60 ≤ 60 := Nat.min_le_right _ _
  have := Nat.mul_le_mul_left v this
  omega

/-- Sesenta días no gozados con una última vacación de US$ 1.200 se liquidan
en US$ 2.400. -/
example : liquidacionDeVacaciones true (usd 1200) 75 = usd 2400 := by decide

/-! ## Art. 33: permisos -/

/-- Art. 33: "La autoridad nominadora concederá permisos hasta por tres horas
diarias para estudios regulares, siempre y cuando se acredite matrícula y
regular asistencia a clases." Y: "No se concederán estos permisos, a las o
los servidores que laboren en jornada especial." -/
def permisoDeEstudiosValido (horasDiarias : Nat) (matriculaYAsistencia jornadaEspecial : Bool) :
    Bool :=
  decide (horasDiarias ≤ 3) && matriculaYAsistencia && !jornadaEspecial

/-- Art. 33: "Las servidoras públicas tendrán permiso para el cuidado del
recién nacido por dos horas diarias, durante durante quince (15) meses
contados a partir de que haya concluido su licencia de maternidad." Horas de
permiso del día según los meses desde el fin de la licencia. -/
def permisoDeLactancia (mesesDesdeLaLicencia : Nat) : Nat :=
  if mesesDesdeLaLicencia < 15 then 2 else 0

/-- Art. 33: "tendrán derecho a permiso de dos horas diarias para el cuidado
de familiares, dentro del cuarto grado de consanguinidad y segundo de
afinidad, que estén bajo su protección y tengan discapacidades severas o
enfermedades catastróficas debidamente certificadas." -/
def permisoCuidadoDeFamiliares (v : Vinculo) (discapacidadSeveraOCatastrofica : Bool) : Nat :=
  if parienteHasta 4 2 v && discapacidadSeveraOCatastrofica then 2 else 0

/-- Los familiares que dan derecho a este permiso son los mismos grados de
parentesco del nepotismo (Art. 6), sin el cónyuge. -/
theorem cuidado_dentro_de_nepotismo (v : Vinculo) (h : permisoCuidadoDeFamiliares v true = 2) :
    vinculoDeNepotismo v = true := by
  apply asesor_en_la_general
  simp only [permisoCuidadoDeFamiliares, Bool.and_true] at h
  split at h
  · assumption
  · contradiction

/-- Art. 33: "Los permisos previstos en este artículo se considerarán sin
cargo a vacaciones ni reducción de las remuneraciones." -/
def descuentoPorPermiso (_horas : Nat) : Centavos := 0

/-! ## Art. 34: permisos imputables a vacaciones -/

/-- Art. 34: "Podrán concederse permisos imputables a vacaciones, siempre que
éstos no excedan los días de vacación a los que la servidora o servidor tenga
derecho al momento de la solicitud." -/
def permisoImputableValido (diasPedidos diasDisponibles : Nat) : Bool :=
  decide (diasPedidos ≤ diasDisponibles)

/-- Con la acumulación máxima, se pueden imputar hasta sesenta días. -/
example : permisoImputableValido 60 (vacacionesAcumuladas 90) = true := by decide
example : permisoImputableValido 61 (vacacionesAcumuladas 90) = false := by decide

end LeyesEcuador.LOSEP
