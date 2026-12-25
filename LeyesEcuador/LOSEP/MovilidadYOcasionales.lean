import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.CodigoTrabajo.ObligacionesEmpleador
import LeyesEcuador.LOSEP.CompensacionYSupresion

/-!
# Comisiones, traslados, contratos ocasionales y cupo de discapacidad (LOSEP, Arts. 30, 31, 35, 36, 38 a 40, 58, 64, 73 y 74)

Autor: Daniel Sánchez

Los plazos se reciben en meses o días ya contados. El contrato ocasional no da
derecho a la indemnización por supresión del Art. 129, que se toma de
`CompensacionYSupresion.lean`. El cupo de personas con discapacidad del Art. 64
se compara con el del Art. 42, numeral 33, del Código del Trabajo.
-/

namespace LeyesEcuador.LOSEP

open Constitucion

/-! ## Comisiones de servicio -/

/-- Art. 30: la servidora o servidor de carrera podrá prestar servicios en otra
entidad "con su aceptación por escrito, previo el dictamen favorable de la
unidad de administración del talento humano, hasta por dos años". Y "siempre
que la servidora o servidor hubiere cumplido un año de servicio en la
institución donde trabaja y cumpla con los requisitos del puesto a ocupar." -/
def comisionConRemuneracionValida (esDeCarrera aceptoPorEscrito dictamenFavorable : Bool)
    (mesesEnLaInstitucion mesesDeComision : Nat) (cumpleRequisitos : Bool) : Bool :=
  esDeCarrera && aceptoPorEscrito && dictamenFavorable && decide (12 ≤ mesesEnLaInstitucion) &&
    decide (mesesDeComision ≤ 24) && cumpleRequisitos

/-- Art. 30: "La servidora o servidor público en goce de esta comisión tendrá
derecho a percibir la remuneración mayor". -/
def remuneracionEnComision (origen destino : Centavos) : Centavos := max origen destino

theorem comision_no_baja (o d : Centavos) : o ≤ remuneracionEnComision o d :=
  Nat.le_max_left o d

/-- Art. 30: "Una vez concluida la comisión de servicios, la servidora o
servidor deberá prestar sus servicios para la Administración Pública por un
lapso no inferior al de la duración de la comisión de servicios." Meses
mínimos de servicio. -/
def servicioTrasComision (mesesDeComision : Nat) : Nat := mesesDeComision

/-- Art. 31: comisión sin remuneración "previa su aceptación por escrito y
hasta por seis años, durante su carrera administrativa". "Se exceptúan de esta
disposición los períodos para el ejercicio de puestos de elección popular."
Recibe los meses acumulados en la carrera, contada la nueva comisión. -/
def comisionSinRemuneracionValida (esDeCarrera aceptoPorEscrito dictamenFavorable : Bool)
    (mesesEnLaInstitucion mesesAcumulados : Nat) (eleccionPopular : Bool) : Bool :=
  esDeCarrera && aceptoPorEscrito && dictamenFavorable && decide (12 ≤ mesesEnLaInstitucion) &&
    (eleccionPopular || decide (mesesAcumulados ≤ 72))

/-- La comisión sin remuneración puede durar el triple que la remunerada. -/
example : comisionSinRemuneracionValida true true true 12 72 false = true ∧
    comisionConRemuneracionValida true true true 12 72 true = false := ⟨rfl, rfl⟩

/-- Con menos de un año en la institución no hay comisión de ninguna clase. -/
theorem sin_un_anio_sin_comision (c a d e r : Bool) (m n k : Nat) (h : m < 12) :
    comisionConRemuneracionValida c a d m n r = false ∧
      comisionSinRemuneracionValida c a d m k e = false := by
  have h' : ¬ 12 ≤ m := by omega
  simp [comisionConRemuneracionValida, comisionSinRemuneracionValida, h']

/-! ## Traslado, cambio administrativo e intercambio -/

/-- Art. 35: el traslado es el movimiento "de un puesto a otro vacante, de igual
clase y categoría o de distinta clase pero de igual remuneración, dentro de la
misma entidad y que no implique cambio de domicilio." Art. 36: "Ambos puestos
tengan igual remuneración" y el candidato "cumpla los requerimientos para el
puesto al cual va a ser trasladado." -/
def trasladoValido (remuneracionOrigen remuneracionDestino : Centavos)
    (vacante mismaEntidad cambiaDomicilio cumpleRequerimientos : Bool) : Bool :=
  decide (remuneracionOrigen = remuneracionDestino) && vacante && mismaEntidad &&
    !cambiaDomicilio && cumpleRequerimientos

/-- Art. 38: el cambio administrativo procede "por un período máximo de diez
meses en un año calendario". Recibe los meses del año, contado el nuevo
cambio. -/
def cambioAdministrativoValido (mesesEnElAnio : Nat) (modificaPresupuesto : Bool) : Bool :=
  decide (mesesEnElAnio ≤ 10) && !modificaPresupuesto

/-- Causas del intercambio voluntario de puestos. -/
inductive CausaDeIntercambio where
  | enfermedad
  | cambioDeEstadoCivil
  | seguridadFamiliarOPersonal
  | otra
  deriving Repr, DecidableEq

/-- Art. 39: el intercambio procede "siempre que sean puestos de los mismos
niveles profesionales, administrativos o técnicos en ambas instituciones", en
caso de enfermedad, cambio de estado civil o seguridad familiar o personal.
"Por el intercambio voluntario de puestos no podrá mediar pago alguno". -/
def intercambioValido (c : CausaDeIntercambio) (mismoNivel huboPago : Bool) : Bool :=
  c != .otra && mismoNivel && !huboPago

/-- Art. 39: "en caso de comprobarse el pago, previo sumario administrativo, se
procederá a la destitución de las o los servidores sumariados." -/
def destitucionPorPagoEnIntercambio (huboPago sumario : Bool) : Bool := huboPago && sumario

/-- Art. 40: el movimiento "a un lugar distinto del domicilio civil de la
servidora o servidor público, se podrá hacer solamente con su aceptación por
escrito." -/
def movimientoPermitido (fueraDelDomicilio aceptoPorEscrito : Bool) : Bool :=
  !fueraDelDomicilio || aceptoPorEscrito

/-! ## Contratos de servicios ocasionales -/

/-- Art. 58: la contratación de personal ocasional "no podrá sobrepasar el
veinte por ciento de la totalidad del personal de la entidad contratante; en
caso de que se superare dicho porcentaje, deberá contarse con la autorización
previa del Ministerio de Trabajo." Recibe los ocasionales que cuentan para el
cupo (sin las personas exceptuadas). -/
def cupoDeOcasionalesRespetado (ocasionales totalDelPersonal : Nat)
    (autorizacionDelMinisterio : Bool) : Bool :=
  autorizacionDelMinisterio || decide (ocasionales * 100 ≤ totalDelPersonal * 20)

example : cupoDeOcasionalesRespetado 20 100 false = true := by decide
example : cupoDeOcasionalesRespetado 21 100 false = false := by decide
example : cupoDeOcasionalesRespetado 21 100 true = true := by decide

/-- Art. 58: el ocasional tiene "derecho a todos los beneficios económicos
contemplados para el personal de nombramiento permanente, con excepción de las
indemnizaciones por supresión de puesto o partida o incentivos para
jubilación." -/
def indemnizacionPorSupresionSegunContrato (esOcasional : Bool) (salarioBasico2015 : Centavos)
    (aniosDeServicio : Nat) : Centavos :=
  if esOcasional then 0 else indemnizacionPorSupresion salarioBasico2015 aniosDeServicio

theorem ocasional_sin_indemnizacion (s : Centavos) (n : Nat) :
    indemnizacionPorSupresionSegunContrato true s n = 0 := rfl

/-- Art. 58: "en el caso de las mujeres embarazadas la vigencia del contrato
durará hasta el fin del del período de lactancia". Recibe los días hasta el
fin del contrato y hasta el fin de la lactancia; da los días de vigencia. -/
def vigenciaDelContrato (embarazada : Bool) (diasHastaElFin diasHastaElFinDeLactancia : Nat) :
    Nat :=
  if embarazada then max diasHastaElFin diasHastaElFinDeLactancia else diasHastaElFin

theorem embarazada_no_pierde_dias (f l : Nat) : f ≤ vigenciaDelContrato true f l :=
  Nat.le_max_left f l

/-- Art. 58: "Se considerará que las necesidades institucionales pasan a ser
permanentes cuando luego de un año de contratación ocasional se mantenga a la
misma persona o se contrate a otra". Recibe los meses de contratación para la
misma necesidad; luego de un año es más de doce meses (I-912). -/
def necesidadPermanente (mesesDeContratacion : Nat) : Bool := decide (12 < mesesDeContratacion)

/-- Art. 58: a los ocasionales "no se concederá licencias y comisiones de
servicios con o sin remuneración para estudios regulares o de postgrados
dentro de la jornada de trabajo, ni para prestar servicios en otra institución
del sector público." -/
def ocasionalPuedeRecibirComision (esOcasional : Bool) : Bool := !esOcasional

/-! ## Personas con discapacidad o enfermedades catastróficas -/

/-- Art. 64: las instituciones "que cuenten con más de veinte y cinco
servidoras o servidores en total" contratarán personas con discapacidad o con
enfermedades catastróficas "de manera progresiva y hasta un 4% del total de
servidores o servidoras". El modelo exige el 4 % sin redondear (I-913).
`contratadas` incluye a los familiares que cuidan a la persona, que el
segundo inciso cuenta dentro del porcentaje. -/
def cumpleCupoDiscapacidadPublico (total contratadas : Nat) : Bool :=
  total ≤ 25 || alMenos 4 100 contratadas total

/-- Con exactamente veinticinco trabajadores el Código del Trabajo exige una
persona con discapacidad; la LOSEP, no. -/
example : cumpleCupoDiscapacidadPublico 25 0 = true ∧
    CodigoTrabajo.cumpleCupoDiscapacidad 5 25 0 = false := ⟨rfl, rfl⟩

/-- Desde el quinto año del Código, y con más de veinticinco servidores, las
dos reglas piden lo mismo: el 4 %. -/
theorem cupo_igual_codigo (a total c : Nat) (ha : 5 ≤ a) (ht : 25 < total) :
    cumpleCupoDiscapacidadPublico total c = CodigoTrabajo.cumpleCupoDiscapacidad a total c := by
  have h4 := CodigoTrabajo.desde_quinto_anio_cuatro a ha
  have hn : ¬ total ≤ 25 := by omega
  have hn' : ¬ total < 25 := by omega
  simp only [cumpleCupoDiscapacidadPublico, CodigoTrabajo.cumpleCupoDiscapacidad, h4, alMenos,
    hn, hn', decide_false, Bool.false_or]
  by_cases h : total * 4 ≤ c * 100
  · have h1 : 1 ≤ c := by omega
    simp [h, h1]
  · simp [h]

/-- Art. 64: al incumplir, se impone a la autoridad nominadora "una multa
equivalente a cinco salarios básicos unificados del trabajador privado en
general. En caso de mantenerse el incumplimiento, se le sancionará con la
multa equivalente a veinte salarios básicos unificados del trabajador privado
en general." Recibe cuántas veces se ha sancionado antes. -/
def multaPorCupoDeDiscapacidad (sancionesPrevias : Nat) (salarioBasico : Centavos) : Centavos :=
  if sancionesPrevias = 0 then 5 * salarioBasico else 20 * salarioBasico

/-- Art. 64: tras la segunda sanción, si se mantiene el incumplimiento y hay
población con discapacidad disponible, "esto constituirá causal de remoción o
destitución." -/
def causalDeRemocionPorCupo (sancionesPrevias : Nat) (hayPoblacionDisponible : Bool) : Bool :=
  decide (2 ≤ sancionesPrevias) && hayPoblacionDisponible

/-- Art. 64: de la multa "el cincuenta por ciento de la misma ingresará al
Ministerio del Trabajo" y "el restante cincuenta por ciento ingresará al
Consejo Nacional de Discapacidades". Parte del Ministerio y parte del CONADIS. -/
def repartoDeLaMulta (multa : Centavos) : Centavos × Centavos :=
  (multa / 2, multa - multa / 2)

theorem reparto_completo (m : Nat) : (repartoDeLaMulta m).1 + (repartoDeLaMulta m).2 = m := by
  show m / 2 + (m - m / 2) = m
  omega

/-- La primera multa de la LOSEP es la mitad de la multa mensual del Código del
Trabajo. -/
theorem primera_multa_mitad_del_codigo (s : Nat) :
    2 * multaPorCupoDeDiscapacidad 0 s = CodigoTrabajo.multaMensualPorDiscapacidad s := by
  show 2 * (5 * s) = 10 * s
  omega

/-! ## Formación y capacitación -/

/-- Art. 73: la capacitación pagada por el Estado genera la responsabilidad de
aplicar lo aprendido "por un lapso igual al triple del tiempo de formación o
capacitación." -/
def lapsoDeTransmision (tiempoDeFormacion : Nat) : Nat := 3 * tiempoDeFormacion

/-- Si la comisión del Art. 30 fue para estudios, el lapso del Art. 73 cubre
el servicio que exige el Art. 30. -/
theorem art73_cubre_art30 (t : Nat) : servicioTrasComision t ≤ lapsoDeTransmision t := by
  simp only [servicioTrasComision, lapsoDeTransmision]; omega

/-- Art. 74: el servidor que cese "en los casos previstos en las letras a), d), f) e i) del
artículo 47 de esta ley" (renuncia, pérdida de los derechos de ciudadanía, destitución y retiro
voluntario con indemnización) sin cumplir el Art. 73, o que repruebe, reintegrará "el valor total o la parte proporcional de lo invertido en su
formación o capacitación, en un plazo no mayor a 60 días". La parte
proporcional se calcula sobre el lapso que faltó cumplir (I-914). -/
def valorAReintegrar (invertido : Centavos) (causaDelArt74 reprobo : Bool)
    (lapsoDebido lapsoCumplido : Nat) : Centavos :=
  if reprobo then invertido
  else if !causaDelArt74 then 0
  else if lapsoDebido = 0 then invertido
  else invertido * (lapsoDebido - min lapsoCumplido lapsoDebido) / lapsoDebido

theorem reintegro_no_excede (i : Centavos) (c74 r : Bool) (d c : Nat) :
    valorAReintegrar i c74 r d c ≤ i := by
  unfold valorAReintegrar
  split
  · exact Nat.le_refl i
  · split
    · exact Nat.zero_le i
    · split
      · exact Nat.le_refl i
      · rename_i h
        have hd : 0 < d := Nat.pos_of_ne_zero h
        have hle : i * (d - min c d) ≤ i * d := Nat.mul_le_mul_left i (by omega)
        exact Nat.le_trans (Nat.div_le_div_right hle)
          (by rw [Nat.mul_div_cancel i hd]; exact Nat.le_refl i)

def reintegroEnPlazo (dias : Nat) : Bool := decide (dias ≤ 60)

example : valorAReintegrar (usd 3000) true false 36 12 = usd 2000 := by decide
example : valorAReintegrar (usd 3000) true true 36 12 = usd 3000 := by decide

/-- A quien se le suprime el puesto no debe reintegrar nada. -/
example : valorAReintegrar (usd 3000) false false 36 12 = 0 := by decide

end LeyesEcuador.LOSEP
