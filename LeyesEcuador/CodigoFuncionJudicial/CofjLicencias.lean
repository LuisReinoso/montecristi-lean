import LeyesEcuador.CodigoFuncionJudicial.CofjPrincipios
import LeyesEcuador.LOSEP.JornadaYHorasExtra
import LeyesEcuador.LOSEP.Licencias

/-!
# Receso, vacaciones, licencias y jornada (Código Orgánico de la Función Judicial, Arts. 96, 97, 98, 99 y 100)

Autor: Daniel Sánchez

Los juzgados cierran dos veces al año, y ese cierre es a la vez vacación y suspensión de los plazos.
Este módulo escribe el calendario del receso, a quién no se aplica, y las licencias con y sin sueldo.

Las licencias del Código se comparan con las de la Ley Orgánica del Servicio Público. Las de
paternidad, adopción y lactancia quedaron más cortas: la LOSEP se reformó y el Código no (I-2509).
-/

namespace LeyesEcuador.CodigoFuncionJudicial

open CodigoTributario (Fecha)

/-! ## Art. 96: receso y vacaciones -/

/-- Regiones para el primer receso. -/
inductive Region where
  | sierra
  | amazonia
  | litoral
  | insular
  deriving Repr, DecidableEq

/-- Art. 96: dos períodos de quince días. "El primero, en las regiones Sierra y Amazonia del 1 al 15
de agosto y, en las regiones Litoral e Insular del 17 al 31 de marzo; y, el segundo, en todo el país,
del 23 de diciembre al 6 de enero del siguiente año." El Consejo puede cambiar las fechas por caso
fortuito o fuerza mayor, y ese caso queda fuera de la función. -/
def enReceso (r : Region) (f : Fecha) : Bool :=
  (match r with
    | .sierra | .amazonia => decide (f.mes = 8 ∧ 1 ≤ f.dia ∧ f.dia ≤ 15)
    | .litoral | .insular => decide (f.mes = 3 ∧ 17 ≤ f.dia ∧ f.dia ≤ 31)) ||
  decide ((f.mes = 12 ∧ 23 ≤ f.dia) ∨ (f.mes = 1 ∧ f.dia ≤ 6))

/-- Días de receso que caen en un mes. -/
def diasDeRecesoEnElMes (r : Region) (anio mes : Nat) : Nat :=
  ((List.range 31).filter fun d => enReceso r ⟨anio, mes, d + 1⟩).length

/-- Cada período tiene quince días: agosto en la Sierra, marzo en el Litoral, y nueve de diciembre
con seis de enero en todo el país. -/
theorem quince_dias_cada_uno :
    diasDeRecesoEnElMes .sierra 2026 8 = 15 ∧ diasDeRecesoEnElMes .litoral 2026 3 = 15 ∧
      diasDeRecesoEnElMes .sierra 2026 12 + diasDeRecesoEnElMes .sierra 2027 1 = 15 := by decide

/-- El 5 de agosto cierra Quito y no Guayaquil; el 25 de diciembre cierran las dos. -/
example : enReceso .sierra ⟨2026, 8, 5⟩ = true ∧ enReceso .litoral ⟨2026, 8, 5⟩ = false ∧
    enReceso .sierra ⟨2026, 12, 25⟩ = true ∧ enReceso .litoral ⟨2026, 12, 25⟩ = true := by decide

/-- Fuera de fin de año, nunca cierran a la vez la Sierra y el Litoral. -/
theorem sierra_y_litoral_solo_en_fin_de_anio (f : Fecha)
    (hs : enReceso .sierra f = true) (hl : enReceso .litoral f = true) : f.mes = 12 ∨ f.mes = 1 := by
  simp only [enReceso, Bool.or_eq_true, decide_eq_true_eq] at hs hl
  omega

/-- Judicaturas que el Art. 96 deja fuera del receso, y las demás. -/
inductive Judicatura where
  | garantiasPenales
  | familiaMujerNinezYAdolescencia
  | otra
  deriving Repr, DecidableEq

/-- Art. 96: "No se sujetarán a estos recesos quienes laboran en los juzgados, tribunales y salas de
garantías penales generales y especializadas; y, los juzgados de la familia, mujer niñez y
adolescencia." Las salas de familia de las cortes no están en la lista (I-2508). -/
def sujetaAlReceso : Judicatura → Bool
  | .otra => true
  | _ => false

/-- Art. 96: "El receso judicial suspende los plazos y términos dentro de los procesos en trámite, con
el fin de no vulnerar garantía alguna." Suspende tanto términos como plazos, y solo donde hay
receso. -/
def plazoSuspendido (j : Judicatura) (r : Region) (f : Fecha) : Bool :=
  sujetaAlReceso j && enReceso r f

/-- Un proceso penal corre el 25 de diciembre; uno civil, no. -/
example : plazoSuspendido .garantiasPenales .sierra ⟨2026, 12, 25⟩ = false ∧
    plazoSuspendido .otra .sierra ⟨2026, 12, 25⟩ = true := by decide

/-- Art. 96: quienes no tienen receso "tendrán treinta días de vacaciones anuales después de once meses
de servicio continuo que, de forma excepcional, podrán ser acumuladas hasta por sesenta días." -/
def vacacionesSinReceso (mesesDeServicioContinuo : Nat) : Nat :=
  if 11 ≤ mesesDeServicioContinuo then 30 else 0

/-- Son las mismas vacaciones de cualquier servidor público, y el mismo tope de acumulación. -/
theorem vacaciones_como_losep (m : Nat) : vacacionesSinReceso m = LOSEP.diasDeVacaciones m := by
  simp [vacacionesSinReceso, LOSEP.diasDeVacaciones]

/-- Con o sin receso, el descanso anual es de treinta días. -/
theorem receso_suma_vacaciones : 15 + 15 = vacacionesSinReceso 11 := rfl

/-- Art. 96: "No serán compensadas las vacaciones en dinero sino cuando la servidora o el servidor
judicial cese en sus funciones sin haberlas gozado", y el pago es "en la parte proporcional que
corresponda." -/
def pagoDeVacaciones (cesa : Bool) (diasNoGozados valorDelDia : Nat) : Nat :=
  if cesa then diasNoGozados * valorDelDia else 0

/-! ## Art. 97: licencias con remuneración -/

/-- Art. 97, numeral 1: "Por enfermedad, hasta por sesenta días en cada año calendario". Art. 98,
numeral 1, sin remuneración: "Por enfermedad que pase del límite de licencia con remuneración, hasta
por ciento ochenta días en el año calendario". Los ciento ochenta se suman a los sesenta (I-2510). -/
def licenciaPorEnfermedad (diasEnfermo : Nat) : Nat × Nat :=
  (min diasEnfermo 60, min (diasEnfermo - 60) 180)

/-- En un año, la enfermedad cubre como máximo doscientos cuarenta días, y no hay días sin sueldo
mientras queden días pagados. -/
theorem enfermedad_primero_pagada (d : Nat) :
    (licenciaPorEnfermedad d).1 + (licenciaPorEnfermedad d).2 ≤ 240 ∧
      (0 < (licenciaPorEnfermedad d).2 → (licenciaPorEnfermedad d).1 = 60) := by
  simp only [licenciaPorEnfermedad]; omega

/-- Art. 97, numeral 2: calamidad "hasta por ocho días. Entiéndase por calamidad doméstica del servidor
judicial, el fallecimiento, la enfermedad grave de su cónyuge o sus parientes hasta el segundo grado
de consanguinidad, y los siniestros que afecten gravemente al patrimonio del servidor judicial". No
nombra la unión de hecho ni la afinidad; la unión de hecho se iguala al matrimonio por el Art. 68 de
la Constitución (I-2511). -/
def maximoPorCalamidad : LOSEP.Calamidad → Nat
  | .siniestro => 8
  | .dePariente .conyuge => 8
  | .dePariente .unionDeHecho => 8
  | .dePariente (.consanguinidad g) => if 1 ≤ g ∧ g ≤ 2 then 8 else 0
  | .dePariente _ => 0

/-- Por un hermano la Función Judicial da ocho días y la LOSEP tres; por un suegro, ninguno y tres. -/
theorem calamidad_mas_dias_menos_parientes :
    maximoPorCalamidad (.dePariente (.consanguinidad 2)) = 8 ∧
      LOSEP.maximoPorCalamidad (.dePariente (.consanguinidad 2)) = 3 ∧
      maximoPorCalamidad (.dePariente (.afinidad 1)) = 0 ∧
      LOSEP.maximoPorCalamidad (.dePariente (.afinidad 1)) = 3 := by decide

/-- Art. 97, numeral 3: "dos semanas anteriores y diez posteriores al nacimiento de su hija o hijo,
acumulables; en caso de nacimientos múltiples, el plazo se extiende por diez días adicionales." -/
def licenciaMaternidad (multiple : Bool) : Nat := (2 + 10) * 7 + (if multiple then 10 else 0)

theorem maternidad_como_losep (m : Bool) : licenciaMaternidad m = LOSEP.licenciaMaternidad m := by
  cases m <;> rfl

/-- Art. 97, numeral 4: licencia "por paternidad por diez días contados desde el nacimiento de su hija
o hijo cuando el parto es normal; en los casos de nacimientos múltiples o por cesárea se amplía por
cinco días más". Numeral 5: si nació prematuro o en cuidado especial, "se prolongará la licencia por
paternidad por ocho días más", y con una enfermedad degenerativa, terminal o irreversible, o una
discapacidad severa, "el padre podrá tener licencia por veinticinco días". Los veinticinco se leen
como total, igual que en la LOSEP (I-2512). -/
def licenciaPaternidad (n : CodigoTrabajo.NacimientoDelHijo) : Nat :=
  let base := 10 + (if n.multiple || n.cesarea then 5 else 0) +
    (if n.prematuroOCuidadoEspecial then 8 else 0)
  if n.enfermedadGraveODiscapacidadSevera then max base 25 else base

/-- El padre que trabaja en la Función Judicial nunca tiene más días que el resto de servidores
públicos. -/
theorem paternidad_menor_que_losep (n : CodigoTrabajo.NacimientoDelHijo) :
    licenciaPaternidad n ≤ LOSEP.licenciaPaternidad n := by
  simp only [licenciaPaternidad, LOSEP.licenciaPaternidad]
  split <;> omega

/-- Sin enfermedad grave del hijo, tiene exactamente cinco días menos. -/
theorem cinco_dias_menos (n : CodigoTrabajo.NacimientoDelHijo)
    (h : n.enfermedadGraveODiscapacidadSevera = false) :
    licenciaPaternidad n + 5 = LOSEP.licenciaPaternidad n := by
  simp only [licenciaPaternidad, LOSEP.licenciaPaternidad, h, Bool.false_eq_true, ite_false]
  omega

/-- Art. 97, numeral 6: si la madre muere, el padre usa "la totalidad o, en su caso, de la parte que
reste del período de licencia que le hubiere correspondido a la madre". -/
def licenciaDelPadrePorMuerte (multiple : Bool) (usadosPorLaMadre : Nat) : Nat :=
  licenciaMaternidad multiple - usadosPorLaMadre

/-- Art. 97, numeral 7: la madre y el padre adoptivos tienen licencia "por quince días, los mismos que
correrán a partir de la fecha en que la hija o hijo fuere legalmente entregado". -/
def licenciaAdopcion : Nat := 15

/-- La LOSEP da el doble. -/
theorem adopcion_la_mitad_que_losep : 2 * licenciaAdopcion = LOSEP.licenciaAdopcion := rfl

/-- Art. 97, numeral 8: "veinte y cinco días de licencia con remuneración para atender los casos de
hija o hijo hospitalizados o con patologías degenerativas; licencia que podrá ser tomada en forma
conjunta o alternada." -/
def licenciaHijoHospitalizadoValida (tramos : List Nat) : Bool := decide (tramos.sum ≤ 25)

theorem hijo_hospitalizado_como_losep (t : List Nat) :
    licenciaHijoHospitalizadoValida t = LOSEP.licenciaHijoHospitalizadoValida t := rfl

/-- Art. 97, numeral 9: la madre tiene "dos horas diarias durante doce meses contados a partir de la
fecha en que concluyó su licencia de maternidad". -/
def horasDeLactancia (mesesDesdeLaLicencia : Nat) : Nat := if mesesDesdeLaLicencia < 12 then 2 else 0

/-- Del mes doce al catorce, una servidora de la LOSEP conserva las dos horas y una judicial no. -/
theorem lactancia_tres_meses_menos (m : Nat) (h : 12 ≤ m ∧ m < 15) :
    horasDeLactancia m = 0 ∧ LOSEP.permisoDeLactancia m = 2 := by
  simp only [horasDeLactancia, LOSEP.permisoDeLactancia]
  constructor
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left h.2]

/-- Art. 97, numeral 10: "Para rendir grados en la culminación de sus estudios hasta por ocho días". -/
def diasParaRendirGrados : Nat := 8

/-- Art. 97, numeral 12: estudios en el exterior "por una sola vez, hasta por dos años", con una
caución de que permanecerá, al volver, "el doble del tiempo en la Función Judicial." En meses. -/
def permanenciaTrasEstudios (mesesDeEstudio : Nat) (yaLaUso : Bool) : Option Nat :=
  if mesesDeEstudio ≤ 24 && !yaLaUso then some (2 * mesesDeEstudio) else none

/-- Los dos años completos obligan a quedarse cuatro. Con la licencia sin sueldo del Art. 98 no hay
esa obligación. -/
example : permanenciaTrasEstudios 24 false = some 48 := by decide

/-! ## Art. 98: licencias sin remuneración -/

/-- Razones para pedir licencia sin sueldo. -/
inductive LicenciaSinSueldo where
  | enfermedad (dias : Nat)
  | estudiosEnElExterior (meses : Nat) (yaLaUso : Bool)
  | asuntosParticulares (diasEnElAnio : Nat)
  | candidatura
  deriving Repr, DecidableEq

/-- Art. 98: estudios "hasta por dos años", "Por asuntos particulares hasta por ocho días en el año
calendario", y los numerales 2 y 3 "se concederán únicamente en el caso de que no se afecten las
necesidades del servicio". Para candidatos la licencia va "desde la fecha de inscripción de su
candidatura hasta el día siguiente al de las elecciones", pero "Las juezas y jueces en ningún caso
podrán solicitar licencia para ser candidatas o candidatos". -/
def licenciaSinSueldoProcede (esJuez afectaElServicio : Bool) : LicenciaSinSueldo → Bool
  | .enfermedad d => decide (d ≤ 180)
  | .estudiosEnElExterior m ya => decide (m ≤ 24) && !ya && !afectaElServicio
  | .asuntosParticulares d => decide (d ≤ 8) && !afectaElServicio
  | .candidatura => !esJuez

/-- Un juez que quiere ser candidato no pide licencia: renuncia, y con seis meses. La fecha de
referencia del Art. 98 es la de la elección, igual que en el Art. 16. -/
theorem juez_candidato_renuncia (a : Bool) (e : Fecha) :
    licenciaSinSueldoProcede true a .candidatura = false ∧ juezPuedeSerCandidato none e = false :=
  ⟨rfl, rfl⟩

/-! ## Art. 100: jornada -/

/-- Art. 100, numeral 3: "Cumplir la semana de trabajo de cuarenta horas en jornadas de ocho horas
diarias." -/
def semanaDeTrabajo : List Nat := List.replicate 5 8

theorem jornada_como_losep : semanaDeTrabajo = LOSEP.jornadaOrdinaria ∧ semanaDeTrabajo.sum = 40 :=
  ⟨rfl, rfl⟩

/-- Art. 100, numeral 10: "Residir en el lugar en donde ejerce el cargo." Solo "Excepcionalmente podrá
residir en otro lugar cercano, de fácil e inmediata comunicación, en virtud de autorización
expresa". -/
def residenciaValida (enElLugarDelCargo lugarCercano autorizacionExpresa : Bool) : Bool :=
  enElLugarDelCargo || (lugarCercano && autorizacionExpresa)

/-- Art. 99: trasladarse "fuera del lugar de su sede de trabajo para cumplir sus funciones" exige comisión de servicios con remuneración. Para
diligencias específicas, "tales como inspecciones judiciales, exhibiciones, visitas de control y otras similares, no se requerirá la
declaratoria de comisión de servicios." -/
def necesitaComisionDeServicios (fueraDeLaSede diligenciaEspecifica : Bool) : Bool := fueraDeLaSede && !diligenciaEspecifica

example : necesitaComisionDeServicios true true = false ∧ necesitaComisionDeServicios true false = true := by decide

end LeyesEcuador.CodigoFuncionJudicial
