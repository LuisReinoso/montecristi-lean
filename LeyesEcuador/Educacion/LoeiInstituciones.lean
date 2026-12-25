import LeyesEcuador.CodigoTrabajo.ObligacionesEmpleador
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Educacion.LoeiNiveles

/-!
# Instituciones fiscomisionales, particulares y municipales (LOEI, Arts. 88, 91 a 95, 98 a 101 y 106)

Autor: Daniel Sánchez

Cobros, becas, mora en las pensiones, autorización de funcionamiento, rehabilitación del promotor
sancionado y escuelas que deben poner los empleadores.

La ley fija un porcentaje mínimo de gratuidad y de becas solo para las instituciones fiscomisionales
de las Fuerzas Armadas y la Policía Nacional (Art. 88). A las particulares les pide un mínimo de
becas sin decir cuánto (Art. 95, literal m; I-2302).

La escuela que debe poner un empleador se prueba igual a la del Art. 42, numeral 5, del Código del
Trabajo.
-/

namespace LeyesEcuador.Educacion

open Constitucion (alMenos)

/-! ## Art. 88: gratuidad y becas en las instituciones de Fuerzas Armadas y Policía -/

/-- Art. 88: estas instituciones "garantizarán la gratuidad de por lo menos el cinco por ciento (5%)
del total de los estudiantes matriculados, quienes serán parte de la población que se encuentren en
los quintiles más bajos de pobreza." Recibe los estudiantes de esos quintiles que estudian gratis y
el total de matriculados, sin redondear. -/
def cumpleGratuidadMinima (gratuitosDeQuintilesBajos matriculados : Nat) : Bool :=
  alMenos 5 100 gratuitosDeQuintilesBajos matriculados

/-- Art. 88: además "concederán becas y descuentos a estudiantes", "en una proporción de por lo menos
el cinco por ciento (5%) del monto total que perciben anualmente por concepto de matrícula y
pensiones." -/
def cumpleBecasMinimas (becasYDescuentos recaudacionAnual : Centavos) : Bool :=
  alMenos 5 100 becasYDescuentos recaudacionAnual

/-- Las dos obligaciones van juntas: una cuenta estudiantes y la otra cuenta dinero. -/
def cumpleArt88 (gratuitos matriculados : Nat) (becas recaudacion : Centavos) : Bool :=
  cumpleGratuidadMinima gratuitos matriculados && cumpleBecasMinimas becas recaudacion

/-- Con 1.001 matriculados hacen falta 51 estudiantes gratuitos: 50 no llegan al 5 %. -/
example : cumpleGratuidadMinima 50 1001 = false := by decide
example : cumpleGratuidadMinima 51 1001 = true := by decide

/-- Dar becas no reemplaza la gratuidad: sin estudiantes gratuitos no se cumple, por más becas que se
den. -/
theorem becas_no_reemplazan_gratuidad (m b r : Nat) (h : 0 < m) : cumpleArt88 0 m b r = false := by
  have : ¬ m * 5 ≤ 0 := by omega
  simp [cumpleArt88, cumpleGratuidadMinima, alMenos]
  omega

/-- Art. 95, literal m: los establecimientos particulares deben "Proporcionar un mínimo de becas en
los términos establecidos en la normativa vigente". La ley no fija el porcentaje, y el modelo lo
recibe como dato (I-2302). -/
def particularCumpleBecas (porcentajeDeLaNormativa becados matriculados : Nat) : Bool :=
  alMenos porcentajeDeLaNormativa 100 becados matriculados

/-- Si la normativa no fija ningún porcentaje, la ley sola no obliga a dar ninguna beca. -/
theorem sin_porcentaje_no_hay_minimo (m : Nat) : particularCumpleBecas 0 0 m = true := by
  simp [particularCumpleBecas, alMenos]

/-! ## Art. 91: cupos para hijos de militares -/

/-- Art. 91: "En el caso de no existir una institución educativa fiscomisional de Fuerzas Armadas o
Policía Nacional en un determinado sector", se garantiza la asignación de cupos en instituciones
fiscales "para las hijas e hijos del personal activo militar, en situación de pase o trasbordo." -/
def cupoFiscalGarantizado (hayFiscomisionalDeFuerzasOPolicia hijoDeMilitarActivo
    enPaseOTrasbordo : Bool) : Bool :=
  !hayFiscomisionalDeFuerzasOPolicia && hijoDeMilitarActivo && enPaseOTrasbordo

/-! ## Art. 92: cobros y rehabilitación del promotor -/

/-- Art. 92: "Todo cobro de rubros no autorizados por la Autoridad Educativa Nacional deberá ser
reembolsado a quien lo haya efectuado". Monto que se devuelve. -/
def reembolso (cobrado autorizado : Centavos) : Centavos := cobrado - autorizado

/-- Hecha la devolución, el establecimiento se queda con lo autorizado o con menos. -/
theorem reembolso_deja_lo_autorizado (c a : Nat) : c - reembolso c a ≤ a := by
  simp only [reembolso]; omega

example : reembolso (usd 150) (usd 120) = usd 30 := by decide
example : reembolso (usd 100) (usd 120) = 0 := by decide

/-- Art. 92: los promotores sancionados con la revocatoria del permiso "no podrán ser promotores de
otros establecimientos educativos particulares en el plazo de cinco años. Concluido este plazo podrán
solicitar su rehabilitación a la Autoridad Educativa Nacional." Y: "No se concederá un nuevo permiso de
funcionamiento cuando la sanción de revocatoria tenga origen en casos de violencia sexual contra
niñas, niños y adolescentes." Días de 365 por año (I-02); el último día del plazo todavía inhabilita
(I-95). -/
def promotorPuedeRehabilitarse (diasDesdeLaRevocatoria : Nat) (porViolenciaSexual : Bool) : Bool :=
  !porViolenciaSexual && decide (5 * 365 < diasDesdeLaRevocatoria)

example : promotorPuedeRehabilitarse (5 * 365) false = false := by decide
example : promotorPuedeRehabilitarse (5 * 365 + 1) false = true := by decide

/-- Quien perdió el permiso por violencia sexual no lo recupera nunca. -/
theorem violencia_sexual_inhabilita_siempre (d : Nat) : promotorPuedeRehabilitarse d true = false := by
  simp [promotorPuedeRehabilitarse]

/-! ## Art. 93: sin formación militar -/

/-- Asignatura que una institución de Fuerzas Armadas o Policía quiere agregar. -/
inductive AsignaturaAdicional where
  | conformeASuNaturaleza
  | formacionMilitar
  deriving Repr, DecidableEq

/-- Art. 93: estas instituciones "podrán ofertar asignaturas adicionales a las que constan" en el
currículo nacional, pero "sus estudiantes no podrán recibir ninguna asignatura de formación
militar." -/
def asignaturaPermitida : AsignaturaAdicional → Bool
  | .conformeASuNaturaleza => true
  | .formacionMilitar => false

theorem militar_nunca_en_el_aula : asignaturaPermitida .formacionMilitar = false := rfl

/-! ## Art. 94: mora en las pensiones -/

/-- Situación de un estudiante de un establecimiento particular. -/
structure MoraDePensiones where
  mesesAcumulados : Nat
  noPagoVerificadoPorElDistrito : Bool
  cupoAsignadoEnInstitucionPublica : Bool
  deriving Repr, DecidableEq

/-- Art. 94, literal c: "En caso de que la mora supere los tres meses acumulados", el establecimiento
lo notifica al nivel distrital "a fin de que, verificado el no pago, se proceda a la reubicación del
estudiante en una institución educativa pública". Tres meses exactos no superan los tres meses. -/
def procedeReubicacion (m : MoraDePensiones) : Bool :=
  decide (3 < m.mesesAcumulados) && m.noPagoVerificadoPorElDistrito

/-- Art. 94, literal c: "En ningún caso, el establecimiento educativo privará del acceso al
estudiante, hasta que el Distrito Educativo haga la asignación del cupo correspondiente". -/
def debeSeguirEnElAula (m : MoraDePensiones) : Bool :=
  !(procedeReubicacion m && m.cupoAsignadoEnInstitucionPublica)

example : procedeReubicacion ⟨3, true, false⟩ = false := by decide
example : procedeReubicacion ⟨4, true, false⟩ = true := by decide

/-- La mora, por larga que sea, no saca del aula a nadie sin cupo en otra institución. -/
theorem mora_sin_cupo_no_excluye (n : Nat) (v : Bool) : debeSeguirEnElAula ⟨n, v, false⟩ = true := by
  simp [debeSeguirEnElAula]

/-- Con tres meses de mora o menos el estudiante sigue, aunque haya un cupo. -/
theorem hasta_tres_meses_sigue (n : Nat) (v c : Bool) (h : n ≤ 3) :
    debeSeguirEnElAula ⟨n, v, c⟩ = true := by
  have : ¬ 3 < n := by omega
  simp [debeSeguirEnElAula, procedeReubicacion, this]

/-! ## Arts. 98 y 99: autorización y renovación -/

/-- Lo que presenta un establecimiento particular o fiscomisional para que lo autoricen. -/
structure SolicitudDeCreacion where
  accionAfirmativa : Bool
  propuestaPedagogica : Bool
  certificacionDeInfraestructura : Bool
  planDeRiesgos : Bool
  deriving Repr, DecidableEq

/-- Art. 98: para la autorización, los establecimientos deben presentar al menos "Garantizar la
utilización de medidas de acción afirmativa en favor de los titulares de derechos", "Propuesta
pedagógica a la que se adscribe la institución educativa", "Certificación otorgada por el Nivel Zonal
de que las edificaciones de la institución en trámite de creación cumplen con los estándares de
infraestructura" y "Plan de reducción de riesgos, en el cual consten las acciones para enfrentar
situaciones de emergencia o desastre." -/
def creacionAutorizable (s : SolicitudDeCreacion) : Bool :=
  s.accionAfirmativa && s.propuestaPedagogica && s.certificacionDeInfraestructura && s.planDeRiesgos

/-- Lo que presenta para renovar. El último campo es la declaración juramentada; una fiscomisional no
la necesita. -/
structure SolicitudDeRenovacion where
  planInstitucionalRegistrado : Bool
  indicadoresDeCalidad : Bool
  certificacionDeInfraestructura : Bool
  planDeRiesgos : Bool
  esParticular : Bool
  declaracionJuramentada : Bool
  deriving Repr, DecidableEq

/-- Art. 99: para renovar hay que "Tener registrado el Plan Educativo Institucional", "Acreditar el
cumplimiento de los indicadores de calidad establecidos en la normativa aplicable", la certificación
de las edificaciones y el plan de riesgos. "Los promotores de instituciones educativas particulares
deben presentar una declaración juramentada de que no se hallan inmersos en las prohibiciones señaladas
en esta Ley." -/
def renovacionAutorizable (s : SolicitudDeRenovacion) : Bool :=
  s.planInstitucionalRegistrado && s.indicadoresDeCalidad && s.certificacionDeInfraestructura &&
    s.planDeRiesgos && (!s.esParticular || s.declaracionJuramentada)

/-- La declaración juramentada distingue a la particular de la fiscomisional. -/
example : renovacionAutorizable ⟨true, true, true, true, true, false⟩ = false ∧
    renovacionAutorizable ⟨true, true, true, true, false, false⟩ = true := by decide

/-! ## Arts. 100 y 101: empresas y empleadores -/

/-- Art. 100: las empresas pueden destinar fondos a instituciones educativas, pero "Los fondos
aportados no podrán ser deducidos de obligaciones tributarias." -/
def deduccionPorAporteEducativo (_aporte : Centavos) : Centavos := 0

/-- Art. 101: es obligación de los empleadores "de los centros permanentes de trabajo ubicados a más de
dos kilómetros de distancia de los centros poblados, siempre que la demanda escolar sea de por lo
menos veinte niños, niñas y adolescentes, establecer y financiar instituciones educativas en
beneficio de los hijos de los trabajadores." Distancia en metros. -/
def empleadorDebePonerEscuela (centroPermanente : Bool) (distanciaEnMetros demandaEscolar : Nat) :
    Bool :=
  centroPermanente && decide (2000 < distanciaEnMetros) && decide (20 ≤ demandaEscolar)

example : empleadorDebePonerEscuela true 2000 25 = false := by decide
example : empleadorDebePonerEscuela true 2001 20 = true := by decide
example : empleadorDebePonerEscuela true 5000 19 = false := by decide

/-- La condición es la del Art. 42, numeral 5, del Código del Trabajo. Cambia el alcance: el Código
habla de escuelas elementales y niños; esta ley, de instituciones educativas y también de
adolescentes. -/
theorem escuela_igual_al_codigo_del_trabajo (p : Bool) (d n : Nat) :
    empleadorDebePonerEscuela p d n = CodigoTrabajo.debeHaberEscuela p d n := rfl

/-! ## Art. 106: cupos en las instituciones municipales -/

/-- Situaciones que la ley manda atender primero al dar cupos. -/
inductive PrioridadDeCupo where
  | quintilesMasBajos
  | puebloONacionalidad
  | enfermedadCatastrofica
  | discapacidad
  | acogidaEstatal
  | maternidadPaternidadOEmbarazo
  | trasladoPorViolencia
  | meritoAcademicoODeportivo
  | otraQueDecidaLaEntidad
  deriving Repr, DecidableEq

/-- Art. 106: las instituciones municipales "deberán contar con un sistema de cupos que prevea
prioritariamente el acceso de niños, niñas y adolescentes" en las situaciones de la lista. Basta
una. -/
def tienePrioridadDeCupo (situaciones : List PrioridadDeCupo) : Bool := !situaciones.isEmpty

/-- Sumar otra situación nunca quita la prioridad. -/
theorem mas_situaciones_no_quitan (s : PrioridadDeCupo) (l : List PrioridadDeCupo) :
    tienePrioridadDeCupo (s :: l) = true := rfl

end LeyesEcuador.Educacion
