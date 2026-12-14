import LeyesEcuador.Basico

/-!
# Plazos de reclamo, devolución y garantía (Ley Orgánica de Defensa del Consumidor, Arts. 22, 24, 26, 31, 45 y 71)

Autor: Daniel Sánchez

Los plazos que tiene el consumidor para reclamar y los que tiene el proveedor
para cumplir: noventa días para reclamar una reparación defectuosa y treinta
para repararla (Art. 22), doce meses de prescripción (Art. 31), quince días de
término para devolver o cambiar (Art. 45) y treinta días para reparar, reponer
o devolver lo pagado (Art. 71). La multa del Art. 71 está en
`ConsumidorSanciones.lean`.

Cuando hay una garantía más larga, rige la garantía (I-1303). Los días de
término son días hábiles y llegan ya contados, porque los feriados no están
en la ley (I-1305).
-/

namespace LeyesEcuador.DefensaConsumidor

/-! ## Art. 22: reparación defectuosa -/

/-- Art. 22: "el consumidor tendrá derecho, dentro de los noventa días
contados a partir de la recepción del bien, a que se le repare sin costo
adicional o se reponga el bien en un plazo no superior a treinta días, sin
perjuicio a la indemnización que corresponda." Y: "Si se hubiere otorgado
garantía por un plazo mayor, se estará a este último." El plazo, en días, es
el mayor de los dos (I-1303). -/
def plazoReclamoPorReparacion (diasDeGarantia : Nat) : Nat := max 90 diasDeGarantia

/-- El reclamo llega a tiempo si se hace dentro del plazo, contado desde la
recepción del bien reparado. -/
def reclamoPorReparacionATiempo (diasDesdeLaRecepcion diasDeGarantia : Nat) : Bool :=
  decide (diasDesdeLaRecepcion ≤ plazoReclamoPorReparacion diasDeGarantia)

/-- El prestador cumple si repara o repone en treinta días o menos desde el
reclamo. -/
def reparacionEnPlazo (diasDesdeElReclamo : Nat) : Bool := decide (diasDesdeElReclamo ≤ 30)

/-- Noventa días siempre bastan, haya o no garantía. -/
theorem noventa_dias_siempre (g : Nat) : reclamoPorReparacionATiempo 90 g = true := by
  unfold reclamoPorReparacionATiempo plazoReclamoPorReparacion
  exact decide_eq_true (Nat.le_max_left 90 g)

/-- Una garantía corta no reduce los noventa días. -/
theorem garantia_corta_no_reduce {g : Nat} (h : g ≤ 90) : plazoReclamoPorReparacion g = 90 := by
  simp [plazoReclamoPorReparacion]; omega

/-- Una garantía más larga nunca acorta el plazo. -/
theorem plazo_reparacion_monotono {g h : Nat} (hg : g ≤ h) :
    plazoReclamoPorReparacion g ≤ plazoReclamoPorReparacion h := by
  simp [plazoReclamoPorReparacion]; omega

/-- Con una garantía de un año, el reclamo del día 200 llega a tiempo; sin ella,
no. -/
example : reclamoPorReparacionATiempo 200 365 = true := by decide

example : reclamoPorReparacionATiempo 200 0 = false := by decide

/-! ## Arts. 24 y 26: repuestos y reposición por partes -/

/-- Art. 24: en la reparación "se entenderá implícita la obligación de cargo
del prestador del servicio, de emplear en tal reparación, componentes o
repuestos nuevos y adecuados al bien de que se trate, a excepción de que las
partes convengan expresamente lo contrario." -/
def repuestosValidos (nuevosYAdecuados pactoExpresoEnContrario : Bool) : Bool :=
  nuevosYAdecuados || pactoExpresoEnContrario

/-- Art. 24: el incumplimiento obliga "a sustituir, sin cargo adicional
alguno, los componentes o repuestos de que se trate." Lo que se cobra al
consumidor por la sustitución. -/
def cargoPorSustitucion (_costoDeLosRepuestos : Centavos) : Centavos := 0

/-- Sin pacto expreso, un repuesto usado no cumple. -/
example : repuestosValidos false false = false := by decide

/-- Art. 26: "tratándose de su reposición, esta se podrá efectuar respecto de
una unidad, parte, pieza o módulo, siempre que sea por otra igual a la que se
restituya y se garantice su funcionalidad." -/
def reposicionParcialValida (igualALaRestituida funcionalidadGarantizada : Bool) : Bool :=
  igualALaRestituida && funcionalidadGarantizada

/-! ## Art. 31: prescripción de las acciones civiles -/

/-- Art. 31: "Las acciones civiles que contempla esta Ley prescribirán en el
plazo de doce meses contados a partir de la fecha en que se ha recibido el
bien o terminado de prestar el servicio." Y: "Si se hubiese otorgado garantía
por un plazo mayor, se estará a éste, para efectos de prescripción." Plazo en
meses (I-1303). -/
def plazoDePrescripcionEnMeses (mesesDeGarantia : Nat) : Nat := max 12 mesesDeGarantia

/-- La acción no ha prescrito mientras no se completen los meses del plazo,
contados desde la recepción o el fin del servicio (I-1304). -/
def accionCivilVigente (mesesCumplidos mesesDeGarantia : Nat) : Bool :=
  decide (mesesCumplidos < plazoDePrescripcionEnMeses mesesDeGarantia)

/-- Al completar doce meses sin garantía mayor, la acción prescribe. -/
theorem prescribe_a_los_doce_meses {g : Nat} (h : g ≤ 12) : accionCivilVigente 12 g = false := by
  unfold accionCivilVigente plazoDePrescripcionEnMeses
  rw [Nat.max_eq_left h]
  rfl

/-- Durante los primeros doce meses la acción siempre está vigente. -/
theorem vigente_antes_de_doce (g : Nat) {m : Nat} (h : m < 12) :
    accionCivilVigente m g = true := by
  unfold accionCivilVigente plazoDePrescripcionEnMeses
  exact decide_eq_true (Nat.lt_of_lt_of_le h (Nat.le_max_left 12 g))

/-- Con garantía de dos años, la acción sigue vigente en el mes 18. -/
example : accionCivilVigente 18 24 = true := by decide

/-! ## Art. 45: devolución o cambio -/

/-- Art. 45: el consumidor "gozará del derecho de devolución o cambio, el
mismo que deberá ser ejercido dentro del término de quince (15) días
posteriores a la recepción del bien o servicio, siempre y cuando lo permita su
naturaleza y el estado del bien sea el mismo en el que se lo recibió." Días
hábiles (I-1305). -/
def devolucionProcedente (diasHabilesDesdeLaRecepcion : Nat)
    (naturalezaLoPermite mismoEstado : Bool) : Bool :=
  decide (diasHabilesDesdeLaRecepcion ≤ 15) && naturalezaLoPermite && mismoEstado

/-- En qué se restituye lo pagado. -/
inductive FormaDeRestitucion where
  | dinero
  | notaDeCredito
  | bienCompensatorio
  | servicioCompensatorio
  deriving DecidableEq, Repr

/-- Art. 45: "No se entregará notas de crédito, bienes o servicios
compensatorios, por el valor pagado." Se devuelve el dinero (I-1307). -/
def restitucionValida (f : FormaDeRestitucion) : Bool := f == .dinero

/-- El día hábil 15 todavía está dentro del término; el 16, no. -/
example : devolucionProcedente 15 true true = true := by decide

example : devolucionProcedente 16 true true = false := by decide

/-- Un bien que ya no está en el estado en que se recibió no se devuelve,
aunque esté dentro del término. -/
theorem sin_devolucion_si_cambio_el_estado (d : Nat) (n : Bool) :
    devolucionProcedente d n false = false := by
  simp [devolucionProcedente]

/-- Una nota de crédito no cumple. -/
example : restitucionValida .notaDeCredito = false := by decide

/-! ## Art. 71: reparación, reposición o devolución en treinta días -/

/-- Lo que recibe el consumidor, en el orden del Art. 71. -/
inductive Remedio where
  | reparacionGratuita
  | reposicionODevolucion
  deriving DecidableEq, Repr

/-- Art. 71: los consumidores tienen derecho "a la reparación gratuita del
bien y, cuando no sea posible, a su reposición o a la devolución de la
cantidad pagada, en un plazo no superior a treinta días, en los siguientes
casos:" -/
def remedio (reparacionPosible : Bool) : Remedio :=
  if reparacionPosible then .reparacionGratuita else .reposicionODevolucion

/-- El proveedor cumple si atiende el caso en treinta días o menos. -/
def remedioEnPlazo (diasDesdeElReclamo : Nat) : Bool := decide (diasDesdeElReclamo ≤ 30)

/-- El Art. 71 da al proveedor el mismo plazo que el Art. 22 para reparar o
reponer. -/
theorem mismo_plazo_arts_22_y_71 (d : Nat) : remedioEnPlazo d = reparacionEnPlazo d := rfl

/-- Art. 71, numeral 3: "Cuando considerados los límites de tolerancia
permitidos, el contenido neto de un producto resulte inferior al que debiera
ser o la cantidad sea menor a la indicada en el envase o empaque." Cantidades
en la unidad del envase (gramos, mililitros, unidades). -/
def contenidoDeficiente (declarado real tolerancia : Nat) : Bool :=
  decide (real + tolerancia < declarado)

/-- Dentro de la tolerancia no hay deficiencia. -/
theorem dentro_de_tolerancia {d r t : Nat} (h : d ≤ r + t) : contenidoDeficiente d r t = false := by
  simp [contenidoDeficiente]; omega

/-- Un envase de 500 g con 490 g y una tolerancia de 15 g cumple; con 480 g,
no. -/
example : contenidoDeficiente 500 490 15 = false := by decide

example : contenidoDeficiente 500 480 15 = true := by decide

end LeyesEcuador.DefensaConsumidor
