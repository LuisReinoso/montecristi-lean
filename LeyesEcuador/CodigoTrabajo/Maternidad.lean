import LeyesEcuador.CodigoTrabajo.Jornada
import LeyesEcuador.CodigoTrabajo.Terminacion

/-!
# Maternidad, paternidad y lactancia (Código del Trabajo, Arts. 152 a 155)

Autor: Daniel Sánchez

Licencias por nacimiento, adopción y cuidado de hijos, protección de la
trabajadora embarazada y servicios de guardería y lactancia. Los días de
licencia son días corridos (I-104) y una semana tiene siete días.

Quedan sin regla que se pueda calcular el Art. 152.3 (licencia sin
remuneración "por el tiempo que acuerde con su empleador") y el Art. 152.4
(certificaciones de buenas prácticas). El artículo innumerado que seguía al
Art. 154 (licencia con remuneración por lactancia) está derogado.

La prohibición de despedir a la trabajadora embarazada (Arts. 153 y 154) y su
consecuencia, el despido ineficaz, están en `DespidoIneficaz.lean`.
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 152: licencias de la madre y del padre -/

/-- Art. 152: "Toda mujer trabajadora tiene derecho a una licencia con
remuneración de doce (12) semanas por el nacimiento de su hija o hijo; en
caso de nacimientos múltiples el plazo se extiende por diez días
adicionales." Días de licencia con remuneración de la madre. -/
def licenciaMaternidadDias (nacimientoMultiple : Bool) : Nat :=
  12 * 7 + (if nacimientoMultiple then 10 else 0)

/-- Cómo fue el nacimiento, para la licencia del padre. -/
structure NacimientoDelHijo where
  /-- Nacimientos múltiples. -/
  multiple : Bool
  /-- Parto por cesárea (si no, parto normal). -/
  cesarea : Bool
  /-- Nacido prematuro o en condiciones de cuidado especial. -/
  prematuroOCuidadoEspecial : Bool
  /-- Nacido con enfermedad degenerativa, terminal o irreversible, o con
  discapacidad severa. -/
  enfermedadGraveODiscapacidadSevera : Bool
  deriving Repr, DecidableEq

/-- Art. 152: "El padre tiene derecho a licencia con remuneración por quince
días por el nacimiento de su hija o hijo cuando el nacimiento sea por parto
normal; en los casos de nacimientos múltiples o por cesárea se prolongará por
cinco días más."

"En los casos de que la hija o hijo haya nacido prematuro o en condiciones de
cuidado especial, se prolongará la licencia por paternidad con remuneración,
por ocho días más".

Y: "cuando la hija o hijo haya nacido con una enfermedad, degenerativa,
terminal o irreversible, o con un grado de discapacidad severa, el padre
podrá tener una licencia con remuneración por veinte y cinco días". El texto
no dice "más" aquí, a diferencia de los otros dos casos: los veinticinco días
son el total, y se aplican si superan lo que da el resto (I-105). -/
def licenciaPaternidadDias (n : NacimientoDelHijo) : Nat :=
  let base := 15 + (if n.multiple || n.cesarea then 5 else 0) +
    (if n.prematuroOCuidadoEspecial then 8 else 0)
  if n.enfermedadGraveODiscapacidadSevera then max base 25 else base

/-- La licencia del padre va de quince a veintiocho días. -/
theorem licenciaPaternidad_entre_15_y_28 (n : NacimientoDelHijo) :
    15 ≤ licenciaPaternidadDias n ∧ licenciaPaternidadDias n ≤ 28 := by
  simp only [licenciaPaternidadDias]
  split <;> split <;> split <;> omega

/-- Un hijo con enfermedad grave da al padre al menos veinticinco días. -/
theorem paternidad_enfermedad_grave_ge_25 (n : NacimientoDelHijo)
    (h : n.enfermedadGraveODiscapacidadSevera = true) :
    25 ≤ licenciaPaternidadDias n := by
  simp only [licenciaPaternidadDias, h, ↓reduceIte]
  exact Nat.le_max_right _ _

/-- La licencia de la madre es siempre más larga que la del padre. -/
theorem paternidad_menor_que_maternidad (n : NacimientoDelHijo) :
    licenciaPaternidadDias n < licenciaMaternidadDias false := by
  have := (licenciaPaternidad_entre_15_y_28 n).2
  simp only [licenciaMaternidadDias]
  omega

/-- Art. 152: "En caso de fallecimiento de la madre durante el parto o
mientras goza de la licencia por maternidad, el padre podrá hacer uso de la
totalidad, o en su caso, de la parte que reste del período de licencia que le
hubiere correspondido a la madre si no hubiese fallecido." Días que le quedan
al padre. -/
def licenciaDelPadreTrasMuerteDeLaMadre (nacimientoMultiple : Bool)
    (diasGozadosPorLaMadre : Nat) : Nat :=
  licenciaMaternidadDias nacimientoMultiple - diasGozadosPorLaMadre

/-- Lo que gozó la madre y lo que usa el padre suman la licencia completa:
la muerte de la madre no pierde días ni los duplica. -/
theorem muerte_de_la_madre_reparte_la_licencia (m : Bool) {gozados : Nat}
    (h : gozados ≤ licenciaMaternidadDias m) :
    gozados + licenciaDelPadreTrasMuerteDeLaMadre m gozados =
      licenciaMaternidadDias m := by
  simp only [licenciaDelPadreTrasMuerteDeLaMadre]
  omega

/-- Art. 152: doce semanas son 84 días; con nacimientos múltiples, 94. -/
example : licenciaMaternidadDias false = 84 := by decide

example : licenciaMaternidadDias true = 94 := by decide

/-- Parto normal: 15 días. Cesárea y prematuro: 15 + 5 + 8 = 28. Enfermedad
grave con parto normal: 25. -/
example : licenciaPaternidadDias ⟨false, false, false, false⟩ = 15 := by decide

example : licenciaPaternidadDias ⟨false, true, true, false⟩ = 28 := by decide

example : licenciaPaternidadDias ⟨false, false, false, true⟩ = 25 := by decide

/-! ## Art. 152.1: licencia sin remuneración para el cuidado de los hijos -/

/-- Art. 152.1: "tendrá derecho a una licencia opcional y voluntaria sin
remuneración, hasta por quince (15) meses adicionales después del goce de la
licencia remunerada por maternidad, para atender al cuidado de los hijos."
Meses solicitados. -/
def licenciaSinRemuneracionValida (mesesSolicitados : Nat) : Bool :=
  decide (mesesSolicitados ≤ 15)

/-- Art. 152.1: "El período en que los trabajadores hagan uso de la licencia o
permiso, conforme a lo establecido en el presente artículo, será computable a
efectos de antigüedad." Días de antigüedad con la licencia incluida. -/
def antiguedadConLicencia (diasDeServicio diasDeLicencia : Nat) : Nat :=
  diasDeServicio + diasDeLicencia

/-- La licencia no resta antigüedad. -/
theorem licencia_no_resta_antiguedad (servicio licencia : Nat) :
    servicio ≤ antiguedadConLicencia servicio licencia := by
  simp only [antiguedadConLicencia]
  omega

/-- Art. 152.1: "el padre o la madre podrán solicitar dentro de los tres (3)
días posteriores a la terminación de la licencia o permiso de paternidad o
maternidad los fondos de cesantía que tuvieren acumulados". -/
def cesantiaSolicitadaEnPlazo (diasTrasLaLicencia : Nat) : Bool :=
  decide (diasTrasLaLicencia ≤ 3)

/-- Art. 152.1: los fondos de cesantía "serán entregados el día sesenta y uno
(61) contados a partir de la presentación de la solicitud". El día de la
solicitud es el día cero (I-106). -/
def diaDeEntregaDeCesantia (diaDeLaSolicitud : Nat) : Nat := diaDeLaSolicitud + 61

/-- Un padre que solicita la cesantía el día 2 tras la licencia, en plazo, la
recibe 61 días después. -/
example : cesantiaSolicitadaEnPlazo 2 = true := by decide

example : cesantiaSolicitadaEnPlazo 4 = false := by decide

example : diaDeEntregaDeCesantia 0 = 61 := by decide

/-! ## Art. 152.2: licencia por adopción -/

/-- Art. 152.2: "Los padres adoptivos tendrán derecho a una licencia por
adopción por treinta (30) días a partir del egresamiento de la entidad
encargada del acogimiento institucional de adopción de la niña, niño o
adolescente, de dicha entidad." -/
def licenciaAdopcionDias : Nat := 30

/-! ## Artículo innumerado después del Art. 152.4: hijos hospitalizados -/

/-- `innumerado-tras-152.4-1` Art. 152.4, artículo innumerado siguiente: "La trabajadora y el
trabajador tendrán derecho a veinte y cinco días de licencia con remuneración
para atender los casos de hija o hijo hospitalizados o con patologías
degenerativas; licencia que podrá ser tomada en forma conjunta o alternada."
Cada tramo es una parte de los veinticinco días de un trabajador (I-107). -/
def licenciaHijoHospitalizadoValida (tramos : List Nat) : Bool :=
  decide (tramos.sum ≤ 25)

/-- Veinticinco días seguidos, o en tramos que suman veinticinco, valen; un
día más, no. -/
example : licenciaHijoHospitalizadoValida [25] = true := by decide

example : licenciaHijoHospitalizadoValida [10, 10, 5] = true := by decide

example : licenciaHijoHospitalizadoValida [10, 10, 6] = false := by decide

/-! ## Art. 153: protección y remuneración de la embarazada -/

/-- Art. 153: "el empleador no podrá reemplazarla definitivamente dentro del
período de doce semanas que fija el artículo anterior." El modelo toma como
período la licencia completa del Art. 152, con los diez días de los
nacimientos múltiples (I-108). `diasTranscurridos` cuenta desde el primer día
de la licencia. -/
def reemplazoDefinitivoProhibido (nacimientoMultiple : Bool)
    (diasTranscurridos : Nat) : Bool :=
  decide (diasTranscurridos < licenciaMaternidadDias nacimientoMultiple)

/-- Art. 153: "Durante este lapso la mujer tendrá derecho a percibir la
remuneración completa, salvo el caso de lo dispuesto en la Ley de Seguridad
Social, siempre que cubra en forma igual o superior los amparos previstos en
este Código." Lo que paga el empleador al mes: la remuneración menos lo que
cubre el seguro. Si el seguro cubre lo mismo o más, no paga nada; si cubre
menos, completa la diferencia (I-109). -/
def pagoDelEmpleadorEnLicencia (remuneracionMensual subsidioDelSeguro : Centavos) :
    Centavos :=
  remuneracionMensual - subsidioDelSeguro

/-- La trabajadora nunca recibe menos que su remuneración completa. -/
theorem licencia_remuneracion_completa (r s : Centavos) :
    r ≤ pagoDelEmpleadorEnLicencia r s + s := by
  simp only [pagoDelEmpleadorEnLicencia, Centavos]
  omega

/-- Si el seguro cubre en forma igual o superior, el empleador no paga. -/
theorem seguro_suficiente_exime_al_empleador {r s : Centavos} (h : r ≤ s) :
    pagoDelEmpleadorEnLicencia r s = 0 := by
  simp only [pagoDelEmpleadorEnLicencia, Centavos] at *
  omega

/-- El empleador nunca paga más que la remuneración. -/
theorem pago_del_empleador_le (r s : Centavos) :
    pagoDelEmpleadorEnLicencia r s ≤ r := by
  simp only [pagoDelEmpleadorEnLicencia, Centavos]
  omega

/-- Con una remuneración de US$ 800 y un subsidio de US$ 600, el empleador
completa US$ 200. -/
example : pagoDelEmpleadorEnLicencia (usd 800) (usd 600) = usd 200 := by decide

/-! ## Art. 154: enfermedad por el embarazo o el parto -/

/-- Art. 154: "En caso de que una mujer permanezca ausente de su trabajo hasta
por un año a consecuencia de enfermedad que, según el certificado médico, se
origine en el embarazo o en el parto, y la incapacite para trabajar, no podrá
darse por terminado el contrato de trabajo por esa causa." Un año tiene 365
días (I-02).

Art. 154: "Lo dispuesto en el inciso anterior no comprende a las excepciones
puntualizadas en el artículo 14 de este Código." -/
def terminacionProhibidaPorEnfermedadDelEmbarazo (diasDeAusencia : Nat)
    (contratoDelArt14 : Bool) : Bool :=
  decide (diasDeAusencia ≤ 365) && !contratoDelArt14

example : terminacionProhibidaPorEnfermedadDelEmbarazo 100 false = true := by decide
example : terminacionProhibidaPorEnfermedadDelEmbarazo 100 true = false := by decide

/-- Art. 154: "No se pagará la remuneración por el tiempo que exceda de las
doce semanas fijadas en el artículo precedente, sin perjuicio de que por
contratos colectivos de trabajo se señale un período mayor." Semanas de
ausencia que se pagan, con el período mayor que haya pactado el contrato
colectivo (si no hay, cero). La regla tampoco alcanza a los contratos del
Art. 14. -/
def semanasPagadasPorEnfermedad (semanasDeAusencia periodoColectivo : Nat) : Nat :=
  min semanasDeAusencia (max 12 periodoColectivo)

/-- Se pagan al menos las doce semanas, o toda la ausencia si es más corta. -/
theorem semanas_pagadas_ge_doce (ausencia colectivo : Nat) :
    min ausencia 12 ≤ semanasPagadasPorEnfermedad ausencia colectivo := by
  simp only [semanasPagadasPorEnfermedad]
  omega

/-- Un contrato colectivo puede alargar el período, no acortarlo. -/
theorem colectivo_no_acorta (ausencia c : Nat) :
    semanasPagadasPorEnfermedad ausencia 0 ≤ semanasPagadasPorEnfermedad ausencia c := by
  simp only [semanasPagadasPorEnfermedad]
  omega

/-- Una ausencia de veinte semanas se paga doce, o diecisiete con un
contrato colectivo que fija diecisiete. -/
example : semanasPagadasPorEnfermedad 20 0 = 12 := by decide

example : semanasPagadasPorEnfermedad 20 17 = 17 := by decide

/-! ## Art. 155: guardería y lactancia -/

/-- Art. 155: "En las empresas permanentes de trabajo que cuenten con
cincuenta o más trabajadores, el empleador establecerá anexo o próximo a la
empresa, o centro de trabajo, un servicio de guardería infantil para la
atención de los hijos de éstos". Se cuentan todos los trabajadores de la
empresa. -/
def guarderiaObligatoria (empresaPermanente : Bool) (trabajadores : Nat) : Bool :=
  empresaPermanente && decide (50 ≤ trabajadores)

/-- Con más trabajadores la obligación no desaparece. -/
theorem guarderia_monotona {n m : Nat} (h : n ≤ m) (p : Bool)
    (hn : guarderiaObligatoria p n = true) : guarderiaObligatoria p m = true := by
  simp only [guarderiaObligatoria, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨hn.1, by omega⟩

/-- Art. 155: "Durante los quince (15) meses a partir de que haya concluido su
licencia por maternidad, la jornada de la madre lactante durará seis (6)
horas, de conformidad con la necesidad de la beneficiaria." La jornada se
reduce a seis horas si la madre lo necesita (I-110). -/
def jornadaMadreLactante (jornadaOrdinaria mesesTrasLaLicencia : Nat)
    (enLactancia necesitaReduccion : Bool) : Nat :=
  if enLactancia && necesitaReduccion && decide (mesesTrasLaLicencia < 15) then
    min 6 jornadaOrdinaria
  else jornadaOrdinaria

/-- La reducción nunca alarga la jornada. -/
theorem lactante_no_alarga (j m : Nat) (a b : Bool) :
    jornadaMadreLactante j m a b ≤ j := by
  simp only [jornadaMadreLactante]
  split <;> omega

/-- Una madre lactante con jornada de ocho horas trabaja seis durante los
quince meses; al decimosexto mes vuelve a ocho. -/
example : jornadaMadreLactante 8 14 true true = 6 := by decide

example : jornadaMadreLactante 8 15 true true = 8 := by decide

end LeyesEcuador.CodigoTrabajo
