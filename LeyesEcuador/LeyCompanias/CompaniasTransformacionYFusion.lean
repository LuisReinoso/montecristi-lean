import LeyesEcuador.LeyCompanias.CompaniasSASAsambleaYActos

/-!
# Transformación, derecho de separación y fusión (Ley de Compañías, Arts. 331 a 335, 333.1, 338, 342, 343 y 344.1 a 344.4)

Autor: Daniel Sánchez

Qué mayoría transforma a cada compañía, los plazos para separarse y cobrar, la responsabilidad que
sobrevive a la transformación, el canje de acciones en la fusión y las fusiones simplificadas.

Los plazos llegan ya contados (I-1227).
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Mayorías para transformar (Art. 331) -/

/-- Quién se transforma. -/
inductive OrigenDeLaTransformacion where
  | compania (e : Especie)
  /-- Persona jurídica que no es una de las compañías de esta ley. -/
  | otraPersonaJuridica
  deriving Repr, DecidableEq

/-- Votos en la decisión de transformar. -/
structure VotosDeTransformacion where
  sociosAFavor : Nat
  socios : Nat
  capitalAFavor : Nat
  capitalSocial : Nat
  /-- Capital en contra, para la mayoría ordinaria de la anónima. -/
  capitalEnContra : Nat

/-- Art. 331: la colectiva y la comandita simple piden "el acuerdo del 75% de los socios"; la limitada, "el acuerdo del 75% del capital
social"; una persona jurídica de otra naturaleza, "las dos terceras partes de las participaciones, acciones, cuotas de interés, títulos o
derechos de propiedad". Hacia una SAS o desde ella van los dos tercios de su sección. La anónima, la comandita por acciones y la economía
mixta no tienen mayoría especial: deciden como la anónima. El 75 % de los socios se cuenta por personas (I-1243). -/
def transformacionAprobada (o : OrigenDeLaTransformacion) (haciaSAS : Bool) (v : VotosDeTransformacion) : Bool :=
  if haciaSAS then transformacionEnSASAprobada true false v.capitalAFavor v.capitalSocial
  else match o with
    | .compania .nombreColectivo | .compania .comanditaSimple => alMenos 3 4 v.sociosAFavor v.socios
    | .compania .responsabilidadLimitada => alMenos 3 4 v.capitalAFavor v.capitalSocial
    | .compania .accionesSimplificada | .otraPersonaJuridica => alMenos 2 3 v.capitalAFavor v.capitalSocial
    | .compania _ => resolucionAprobada v.capitalAFavor v.capitalEnContra

/-- A una limitada con el 70 % a favor le alcanza para volverse SAS, no para volverse anónima. -/
example : transformacionAprobada (.compania .responsabilidadLimitada) true ⟨3, 4, 70, 100, 30⟩ = true ∧
    transformacionAprobada (.compania .responsabilidadLimitada) false ⟨3, 4, 70, 100, 30⟩ = false := by decide
/-- En la colectiva pesan las personas: tres de cuatro, aunque el cuarto tenga la mayor parte. -/
example : transformacionAprobada (.compania .nombreColectivo) false ⟨3, 4, 30, 100, 70⟩ = true := by decide

/-! ## Plazos de la transformación (Arts. 332 y 333) -/

/-- Art. 332: el balance va "cortado al día anterior a la fecha de celebración de la junta general que acordó la transformación", y "La
escritura pública deberá otorgarse dentro de los 30 días posteriores a la celebración de la junta." Días contados en un mismo calendario. -/
def balanceDeTransformacionBienCortado (diaDelBalance diaDeLaJunta : Nat) : Bool := decide (diaDelBalance + 1 = diaDeLaJunta)

def escrituraDeTransformacionATiempo (diasDesdeLaJunta : Nat) : Bool := decide (diasDesdeLaJunta ≤ 30)

/-- Art. 333: el representante notifica la decisión "en un plazo máximo de cinco días hábiles contado a partir de la fecha de celebración de la
correspondiente junta general", tres días consecutivos. El socio disidente o ausente notifica que se separa "dentro de los cinco días contados
desde la fecha de la última notificación". Quien votó a favor no se separa. -/
def puedeSepararsePorTransformacion (votoAFavor : Bool) (diasDesdeLaUltimaNotificacion : Nat) : Bool :=
  !votoAFavor && decide (diasDesdeLaUltimaNotificacion ≤ 5)

example : puedeSepararsePorTransformacion false 5 = true ∧ puedeSepararsePorTransformacion false 6 = false ∧
    puedeSepararsePorTransformacion true 1 = false := by decide

/-- Art. 333: el balance se impugna ante la Superintendencia "en el plazo de treinta días contados desde su fecha", que es la de corte: el día
antes de la junta (I-1244). -/
def impugnacionDelBalanceATiempo (diaDelBalance diaDeLaImpugnacion : Nat) : Bool :=
  decide (diaDeLaImpugnacion ≤ diaDelBalance + 30)

/-- Con el balance bien cortado, el plazo para impugnarlo vence un día antes que el de la escritura. -/
theorem impugnacion_vence_antes_que_la_escritura (b j d : Nat) (hb : balanceDeTransformacionBienCortado b j = true)
    (h : impugnacionDelBalanceATiempo b d = true) : escrituraDeTransformacionATiempo (d - j) = true := by
  simp only [balanceDeTransformacionBienCortado, impugnacionDelBalanceATiempo, escrituraDeTransformacionATiempo,
    decide_eq_true_eq] at *
  omega

/-! ## Qué pasa con las acciones del que se separa (Arts. 333.1 y 334) -/

/-- Art. 333.1: la sociedad ofrece las acciones a los demás "Dentro de los cinco días siguientes a la notificación del retiro", ellos las
adquieren "dentro de los quince días siguientes, a prorrata de su participación en el capital social", y la sociedad readquiere el resto
"dentro de los cinco días siguientes". Días máximos desde la notificación. -/
def diasParaColocarLasAcciones : Nat := 5 + 15 + 5

example : diasParaColocarLasAcciones = 25 := rfl

/-- Reparto de las acciones del que se separa entre los que quieren comprar, a prorrata de su participación en el total de los demás socios.
Devuelve lo que toca a cada uno y lo que queda para la sociedad. Las fracciones quedan en el resto (I-1245). -/
def ofertaALosDemas (acciones : Nat) (participaciones : List (Nat × Bool)) : List Nat × Nat :=
  let total := (participaciones.map (·.1)).sum
  let compras := participaciones.map fun (p, quiere) => if quiere then acciones * p / total else 0
  (compras, acciones - compras.sum)

/-- El que no compra deja su parte a la sociedad, no a los otros socios. -/
example : ofertaALosDemas 100 [(30, true), (20, false)] = ([60, 0], 40) := by decide

/-- Art. 333.1: es ineficaz la estipulación que quite el derecho de separación, pero "será válida la renuncia del derecho de separación, después
del nacimiento del mismo." -/
def renunciaALaSeparacionValida (elDerechoYaNacio : Bool) : Bool := elDerechoYaNacio

/-- Art. 334: sin acuerdo, un perito emite su informe "en el plazo máximo de dos meses a contar desde su designación", y la compañía paga "en un
plazo que no excederá de tres meses" desde el acuerdo o desde el informe. Meses hasta el pago, desde el acuerdo o desde que se designó al
perito. -/
def mesesMaximosParaReembolsar (huboAcuerdoSobreElValor : Bool) : Nat := (if huboAcuerdoSobreElValor then 0 else 2) + 3

example : mesesMaximosParaReembolsar true = 3 ∧ mesesMaximosParaReembolsar false = 5 := by decide

/-- Art. 334: el capital disminuye "en la medida que represente el valor nominal de las acciones o participaciones" del que se separa, y "Cuando el
monto del reembolso fuere superior al valor nominal de las acciones o participaciones, el exceso no cubierto por la disminución de capital
deberá ser pagado con fondos de la compañía". Devuelve `(disminución de capital, pago con otros fondos)`. -/
def fuentesDelReembolso (reembolso valorNominal : Nat) : Nat × Nat := (valorNominal, reembolso - valorNominal)

example : fuentesDelReembolso (usd 1500) (usd 1000) = (usd 1000, usd 500) := by decide

/-- Cuando el valor supera al nominal, las dos fuentes suman el reembolso. -/
theorem fuentes_suman (r v : Nat) (h : v ≤ r) : (fuentesDelReembolso r v).1 + (fuentesDelReembolso r v).2 = r := by
  simp only [fuentesDelReembolso]
  omega

/-! ## Responsabilidad tras transformarse (Art. 335) -/

/-- Art. 335: "La responsabilidad ilimitada que asuman los socios o accionistas en virtud de la transformación, no se extiende a las obligaciones
anteriores a ese acto societario." Y transformar la colectiva o la comandita "no libera a los socios colectivos de responder personal y
solidariamente, con todos sus bienes, de las deudas sociales contraídas con anterioridad a la transformación de la compañía, a no ser que los
acreedores hayan consentido expresamente en la transformación." Si el socio responde sin límite de una deuda. -/
def respondeSinLimiteTrasTransformar (ilimitadoAntes ilimitadoDespues deudaAnterior acreedorConsintio : Bool) : Bool :=
  if deudaAnterior then ilimitadoAntes && !acreedorConsintio else ilimitadoDespues

/-- El que pasa a ser socio colectivo no responde de las deudas viejas. -/
example : respondeSinLimiteTrasTransformar false true true false = false := by decide
/-- El que era socio colectivo responde de ellas aunque la compañía sea ahora anónima. -/
example : respondeSinLimiteTrasTransformar true false true false = true := by decide

/-! ## Fusión (Arts. 338, 342 y 343) -/

/-- Art. 338: los socios de las compañías extinguidas reciben acciones de la nueva o de la absorbente "por un valor proporcional a sus respectivas
participaciones en aquellas." -/
def canjeDeAcciones (accionesDeLaAbsorbente : Nat) (participacionesEnLaAbsorbida : List Nat) : List Nat :=
  repartir accionesDeLaAbsorbente participacionesEnLaAbsorbida

example : canjeDeAcciones 50 [600, 400] = [30, 20] := by decide

theorem canje_no_excede (n : Nat) (l : List Nat) : (canjeDeAcciones n l).sum ≤ n := repartir_sum_le n l

/-- Art. 342: la Superintendencia aprueba la fusión "en todos los casos en que alguna de las compañías que se fusionen o la nueva compañía sea de
responsabilidad limitada, anónima, en comandita por acciones o de economía mixta." La SAS llega a lo mismo por su propia sección. -/
def fusionLaApruebaLaSuperintendencia (intervinientes : List Especie) : Bool :=
  intervinientes.any fun
    | .nombreColectivo | .comanditaSimple => false
    | _ => true

example : fusionLaApruebaLaSuperintendencia [.nombreColectivo, .comanditaSimple] = false := by decide
example : fusionLaApruebaLaSuperintendencia [.nombreColectivo, .anonima] = true := by decide

/-- Art. 343: "La escritura de fusión deberá celebrarse en el mismo ejercicio económico en el que se celebraron las juntas generales que aprobaron las
bases de la fusión." Años de la escritura y de cada junta: el ejercicio es el año civil (Art. 26). -/
def escrituraDeFusionATiempo (anioDeLaEscritura : Nat) (aniosDeLasJuntas : List Nat) : Bool :=
  aniosDeLasJuntas.all (· == anioDeLaEscritura)

example : escrituraDeFusionATiempo 2026 [2025, 2026] = false := by decide

/-! ## Fusiones simplificadas (Arts. 344.1 a 344.4) -/

/-- Quién decide una absorción. -/
inductive DecideLaAbsorcion where
  | juntasDeAmbas
  | administradoresDeLaAbsorbente
  | administradoresDeAmbas
  deriving Repr, DecidableEq

/-- Art. 344.1: basta la decisión de los administradores de la absorbente "Cuando la sociedad absorbente fuera titular de todas las acciones o
participaciones sociales" de la absorbida, o cuando ambas estén participadas "por el mismo socio o accionista". Art. 344.2: "En aquellos casos en
que una compañía detente más del 90% de las acciones o participaciones sociales de otra sociedad", deciden los administradores de las dos, salvo
que los socios que tengan "al menos, el uno por ciento del capital social" pidan la junta "dentro de los quince días siguientes a la publicación del
aviso". -/
def quienDecideLaAbsorcion (participacion capital : Nat) (mismoUnicoSocio : Bool) (capitalQuePideJunta diasDesdeElAviso : Nat) :
    DecideLaAbsorcion :=
  if capital ≤ participacion || mismoUnicoSocio then .administradoresDeLaAbsorbente
  else if capital * 9 < participacion * 10 then
    if alMenos 1 100 capitalQuePideJunta capital && decide (0 < capitalQuePideJunta) && decide (diasDesdeElAviso ≤ 15) then
      .juntasDeAmbas
    else .administradoresDeAmbas
  else .juntasDeAmbas

example : quienDecideLaAbsorcion 90 100 false 0 0 = .juntasDeAmbas := by decide
example : quienDecideLaAbsorcion 91 100 false 0 0 = .administradoresDeAmbas := by decide
example : quienDecideLaAbsorcion 91 100 false 1 15 = .juntasDeAmbas := by decide
example : quienDecideLaAbsorcion 91 100 false 1 16 = .administradoresDeAmbas := by decide
example : quienDecideLaAbsorcion 100 100 false 0 0 = .administradoresDeLaAbsorbente := by decide

/-- Art. 344.3: el socio de la absorbida que quiere vender pero no acepta el valor puede pedir un perito o demandar "dentro del plazo de tres meses
desde que notificaron su voluntad de enajenar sus acciones o participaciones". -/
def puedeDiscutirElValor (mesesCompletosDesdeLaNotificacion : Nat) : Bool := decide (mesesCompletosDesdeLaNotificacion < 3)

/-- Art. 344.4: las acciones que la absorbente recibe de sí misma se enajenan "en el plazo máximo de cinco años contados desde su adquisición producto
de la fusión"; después hay que amortizarlas. Y "La fusión inversa será improcedente si la compañía absorbente readquiere, a través de la
sucesión en bloque del patrimonio de la sociedad absorbida, la totalidad de los títulos representativos de su capital social." -/
def fusionInversaProcede (accionesReadquiridas accionesTotales : Nat) : Bool := decide (accionesReadquiridas < accionesTotales)

def debeAmortizarseLoReadquirido (enajenadas : Bool) (aniosDesdeLaFusion : Nat) : Bool :=
  !enajenadas && decide (5 ≤ aniosDesdeLaFusion)

example : fusionInversaProcede 100 100 = false ∧ debeAmortizarseLoReadquirido false 5 = true := by decide

end LeyesEcuador.LeyCompanias
