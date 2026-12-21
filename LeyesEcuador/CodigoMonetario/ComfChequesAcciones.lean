import LeyesEcuador.CodigoMonetario.ComfCheques

/-!
# Cheques: acciones por falta de pago (Código Orgánico Monetario y Financiero, Arts. 504 a 518)

Autor: Daniel Sánchez

Cuándo el tenedor de un cheque no pagado puede demandar y a quién, qué puede
reclamar, cómo cambia la obligación si el texto fue alterado, cuándo prescribe
la acción, cuándo el cheque es título ejecutivo y quién carga con el pago de un
cheque falsificado.
-/

namespace LeyesEcuador.CodigoMonetario

open CodigoTributario (Fecha sumarMeses prorrogar limiteDeProrroga)

/-! ## Arts. 504 a 506: contra quién hay acción -/

/-- Art. 504: "en cualquiera de las formas siguientes": declaración del girado
en el cheque, protesto por notario si el girado se niega, o declaración de una
cámara de compensación. -/
inductive FormaDeProtesto where
  /-- Numeral 1. -/
  | declaracionDelGirado
  /-- Numeral 2. -/
  | notario
  /-- Numeral 3. -/
  | camaraDeCompensacion
  deriving Repr, DecidableEq

/-- El numeral 2 del Art. 504 supone que "el girado se negare a extender la
declaración"; las otras dos formas no tienen condición. -/
def protestoAdmisible (f : FormaDeProtesto) (giradoSeNego : Bool) : Bool :=
  match f with
  | .notario => giradoSeNego
  | .declaracionDelGirado | .camaraDeCompensacion => true

/-- Art. 504: hay acción contra el girador, el endosante y los demás obligados
"cuando, presentando el cheque en tiempo hábil, no fuere pagado, siempre que la
falta de pago se acredite por protesto". -/
def accionPorFaltaDePago (presentadoATiempo pagado : Bool) (protesto : Option FormaDeProtesto)
    (giradoSeNego : Bool) : Bool :=
  presentadoATiempo && !pagado &&
    (match protesto with
      | none => false
      | some f => protestoAdmisible f giradoSeNego)

/-- Sin protesto no hay acción. -/
theorem sin_protesto_no_hay_accion (t p n : Bool) : accionPorFaltaDePago t p none n = false := by
  simp [accionPorFaltaDePago]

/-- Art. 505: "El portador o tenedor que no presentare el cheque para el pago
dentro del plazo legal, perderá su acción contra el endosante, y contra el
girador, cuando, habiendo tenido fondos, se llegaren a perder, después de
expirado el plazo, por haberse declarado en liquidación a la entidad
financiera." Lo que pierde el tenedor frente a cada obligado. -/
def pierdeLaAccion (p : ParteDelCheque) (presentadoATiempo habiaFondos
    fondosPerdidosPorLiquidacion : Bool) : Bool :=
  !presentadoATiempo &&
    (match p with
      | .endosante => true
      | .girador => habiaFondos && fondosPerdidosPorLiquidacion
      | .girado => false)

/-- La presentación tardía libera siempre al endosante; al girador solo si los
fondos se perdieron por la liquidación de la entidad. -/
theorem presentacion_tardia (f : Bool) :
    pierdeLaAccion .endosante false f false = true ∧
      pierdeLaAccion .girador false f false = false := by
  cases f <;> decide

/-- Art. 506: "Todas las personas obligadas en virtud del cheque, lo están
solidariamente respecto al portador o tenedor." Lo que se puede exigir a cada
uno de los obligados: la deuda entera, no una cuota. -/
def exigibleACadaUno (deuda : Nat) (obligados : List String) : List (String × Nat) :=
  obligados.map (·, deuda)

/-- "sin que pueda ser compelido a observar el orden en que aquellas se hubieren
obligado" (Art. 506): el orden de los obligados no cambia lo exigible a uno. -/
theorem solidaridad_deuda_entera (d : Nat) (os : List String) (o : String) (h : o ∈ os) :
    (o, d) ∈ exigibleACadaUno d os := by
  simp [exigibleACadaUno, h]

/-! ## Arts. 507 y 508: qué se reclama -/

/-- Interés simple por días, con la tasa anual en puntos básicos y un año de 365
días (I-1420). -/
def interesPorDias (capital tasaAnualPb dias : Nat) : Nat := capital * tasaAnualPb * dias / 3650000

/-- Art. 507: el tenedor puede reclamar "El importe del cheque no pagado"; "Sus
intereses, a la tasa máxima, a partir de la fecha del protesto"; y "Los gastos
del protesto, los de las notificaciones y las costas procesales". -/
def reclamoDelTenedor (importeNoPagado tasaMaximaPb diasDesdeElProtesto gastosYCostas : Nat) :
    Nat :=
  importeNoPagado + interesPorDias importeNoPagado tasaMaximaPb diasDesdeElProtesto + gastosYCostas

/-- Art. 508: quien pagó puede reclamar a los obligados solidarios "La suma
íntegra pagada por él"; "Los intereses de dicha suma, calculados a la tasa
máxima, a partir del día del pago"; y "Las costas procesales". -/
def reclamoDelQuePago (sumaPagada tasaMaximaPb diasDesdeElPago costas : Nat) : Nat :=
  sumaPagada + interesPorDias sumaPagada tasaMaximaPb diasDesdeElPago + costas

/-- El que paga recupera al menos lo que pagó: el reclamo del Art. 508 incluye
los intereses y gastos que ya cubrió por el Art. 507. -/
theorem regreso_cubre_lo_pagado (i t d g t' d' c : Nat) :
    reclamoDelTenedor i t d g ≤ reclamoDelQuePago (reclamoDelTenedor i t d g) t' d' c := by
  simp only [reclamoDelQuePago]
  omega

/-- Cheque de US$ 10.000, tasa máxima del 10 %, 73 días desde el protesto y
US$ 50 de gastos: US$ 10.250. -/
example : reclamoDelTenedor (usd 10000) 1000 73 (usd 50) = usd 10250 := by decide

/-! ## Art. 510: fuerza mayor -/

/-- Art. 510: si la presentación o el protesto no pueden efectuarse a tiempo
"por fuerza mayor o caso fortuito, estos plazos se prorrogarán hasta cuando
hayan cesado dichos acontecimientos". `cese` es el día en que cesó el hecho.
"No se considerarán como casos de fuerza mayor los hechos puramente personales
del portador o tenedor". Si el día en que cesa no es hábil, se aplica la
prórroga del Art. 515. -/
def plazoConFuerzaMayor (feriados : List Fecha) (vencimiento : Fecha) (cese : Option Fecha)
    (hechoPersonal : Bool) : Fecha :=
  match cese with
  | none => vencimiento
  | some c =>
    if hechoPersonal || c.noDespues vencimiento then vencimiento
    else prorrogar feriados limiteDeProrroga c

/-- Un hecho personal del tenedor no mueve el plazo. -/
theorem hecho_personal_no_prorroga (fs : List Fecha) (v : Fecha) (c : Option Fecha) :
    plazoConFuerzaMayor fs v c true = v := by
  cases c <;> simp [plazoConFuerzaMayor]

set_option maxRecDepth 8000 in
example : plazoConFuerzaMayor [] ⟨2026, 7, 21⟩ (some ⟨2026, 8, 3⟩) false = ⟨2026, 8, 3⟩ := by
  decide

/-! ## Art. 511: alteración del texto -/

/-- Art. 511: "En caso de alteración del texto de un cheque, los firmantes
posteriores a la alteración quedarán obligados con arreglo a los términos del
texto; pero los firmantes anteriores lo estarán solamente con arreglo al texto
original." -/
def importeObligado (firmoDespuesDeLaAlteracion : Bool) (original alterado : Nat) : Nat :=
  if firmoDespuesDeLaAlteracion then alterado else original

/-- Quien firmó un cheque de US$ 100 que luego se alteró a US$ 1.100 debe 100. -/
example : importeObligado false (usd 100) (usd 1100) = usd 100 := by decide

/-! ## Art. 512: prescripción -/

/-- Art. 512: las acciones del tenedor "prescriben a los seis meses, contados
desde la expiración del plazo de presentación". Último día para ejercerlas; el
plazo de presentación ya incluye su prórroga (I-1417). -/
def ultimoDiaAccionDelTenedor (feriados : List Fecha) (l : LugarDeGiro) (emision : Fecha) :
    Fecha :=
  sumarMeses (ultimoDiaDePresentacion feriados l emision) 6

/-- Art. 512: entre los obligados, "prescriben a los seis meses, a contar desde
el día en que un obligado ha pagado el cheque o desde el día en que se ha
ejercitado una acción contra él". -/
def ultimoDiaAccionEntreObligados (pagoODemanda : Fecha) : Fecha := sumarMeses pagoODemanda 6

/-- La acción prescribió. -/
def accionPrescrita (ultimoDia hoy : Fecha) : Bool := !hoy.noDespues ultimoDia

set_option maxRecDepth 8000 in
/-- Emitido el 5 de julio de 2026: se presenta hasta el 27 de julio y la acción
se ejerce hasta el 27 de enero de 2027. -/
example : ultimoDiaAccionDelTenedor [] .ecuador ⟨2026, 7, 5⟩ = ⟨2027, 1, 27⟩ := by decide

set_option maxRecDepth 8000 in
/-- En ese ejemplo la acción prescribe más de seis meses antes de que venza el tiempo
en que el girado todavía puede pagar (Art. 517). -/
example : (ultimoDiaAccionDelTenedor [] .ecuador ⟨2026, 7, 5⟩).noDespues
    (ultimoDiaDePago ⟨2026, 7, 5⟩) = true ∧
      accionPrescrita (ultimoDiaAccionDelTenedor [] .ecuador ⟨2026, 7, 5⟩) ⟨2027, 8, 5⟩ = true ∧
      giradoPuedePagar ⟨2026, 7, 5⟩ ⟨2027, 8, 5⟩ = true := by decide

/-! ## Art. 516: título ejecutivo -/

/-- Vía para cobrar un cheque. -/
inductive ViaDeCobro where
  | ejecutiva
  /-- Hoy, procedimiento sumario (I-1421). -/
  | sumaria
  deriving Repr, DecidableEq

/-- Art. 516: "El cheque no pagado por falta o insuficiencia de fondos y
protestado dentro del plazo de presentación, constituye título ejecutivo.
Igualmente constituye título ejecutivo el comprobante a que se refiere el inciso
tercero del artículo 497." "En los demás casos, salvo disposición legal en
contrario, el pago de un cheque podrá reclamarse en juicio verbal sumario." -/
def viaDeCobro (porFaltaDeFondos protestadoEnPlazo comprobantePagoParcial : Bool) : ViaDeCobro :=
  if (porFaltaDeFondos && protestadoEnPlazo) || comprobantePagoParcial then .ejecutiva
  else .sumaria

/-- Protestado fuera del plazo, el cheque no es título ejecutivo. -/
example : viaDeCobro true false false = .sumaria := by decide
example : viaDeCobro true true false = .ejecutiva := by decide
example : viaDeCobro false false true = .ejecutiva := by decide

/-! ## Art. 518: cheque falsificado -/

/-- Art. 518: quién carga con la pérdida por el pago de un cheque falsificado.
Fuera de la numeración del girador, "corresponde al girado". Dentro de la
numeración, "corresponde a este o al girado, según tenga uno u otro culpa en la
pérdida. Si ninguno de los dos tuviere culpa, la pérdida corresponderá al
girado." "Si el girador no reclamare dentro de los seis meses de presentado por
el girado el estado de la cuenta corriente", corresponde al girador. `none` si
los dos tuvieron culpa: el reparto lo decide el juez (I-1422). -/
def cargaConLaPerdida (enNumeracion culpaGirador culpaGirado reclamoATiempo : Bool) :
    Option ParteDelCheque :=
  if !reclamoATiempo then some .girador
  else if !enNumeracion then some .girado
  else match culpaGirador, culpaGirado with
    | true, false => some .girador
    | true, true => none
    | false, _ => some .girado

/-- Art. 518: el reclamo es a tiempo hasta seis meses después de presentado el
estado de cuenta. -/
def reclamoPorFalsificacionATiempo (estadoDeCuenta reclamo : Fecha) : Bool :=
  reclamo.noDespues (sumarMeses estadoDeCuenta 6)

/-- Si el girador reclama a tiempo y no tuvo culpa, nunca paga la pérdida. -/
theorem girador_sin_culpa_no_pierde (n c : Bool) :
    cargaConLaPerdida n false c true = some .girado := by
  cases n <;> rfl

/-- Quien no reclama en seis meses carga con la pérdida aunque el girado haya
tenido la culpa. -/
theorem sin_reclamo_pierde_el_girador (n a b : Bool) :
    cargaConLaPerdida n a b false = some .girador := rfl

end LeyesEcuador.CodigoMonetario
