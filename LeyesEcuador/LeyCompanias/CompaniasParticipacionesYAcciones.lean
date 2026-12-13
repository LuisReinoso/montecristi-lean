import LeyesEcuador.LeyCompanias.CompaniasSociosYCapital

/-!
# Cesión de participaciones y acciones (Ley de Compañías, Arts. 113, 160, 181, 192 y 210)

Autor: Daniel Sánchez

Consentimiento para ceder participaciones de la limitada, capital autorizado
de la anónima, derecho preferente en los aumentos, readquisición de acciones
propias y voto en proporción al capital pagado.

Capital, participaciones y acciones se cuentan en la misma unidad.
-/

namespace LeyesEcuador.LeyCompanias

/-! ## Cesión de participaciones de la limitada (Art. 113) -/

/-- Art. 113: la participación "es libremente transferible por acto entre
vivos, en beneficio de otro u otros socios de la compañía." Y "Para la cesión
de participaciones a terceras personas, se requerirá el consentimiento unánime
del capital social". El mismo consentimiento rige para admitir socios nuevos
en un aumento y para prendar participaciones. -/
def cesionPermitida (cesionarioEsSocio : Bool) (capitalQueConsiente capitalSocial : Nat) : Bool :=
  cesionarioEsSocio || decide (capitalSocial ≤ capitalQueConsiente)

/-- Entre socios no hace falta ningún consentimiento. -/
theorem entre_socios_libre (c k : Nat) : cesionPermitida true c k = true := rfl

/-- A un tercero, basta que un socio no consienta para que la cesión no pase. -/
theorem un_socio_bloquea (consiente faltante : Nat) (h : 0 < faltante) :
    cesionPermitida false consiente (consiente + faltante) = false := by
  simp only [cesionPermitida, Bool.false_or, decide_eq_false_iff_not]
  omega

example : cesionPermitida false 99 100 = false := by decide
example : cesionPermitida false 100 100 = true := by decide

/-! ## Capital autorizado de la anónima (Art. 160) -/

/-- Art. 160: "La compañía podrá aceptar suscripciones y emitir acciones hasta
el monto de ese capital." El capital suscrito y pagado mínimos los fija la
Superintendencia por resolución; el modelo los recibe. -/
def suscripcionDentroDelAutorizado (suscrito nuevaSuscripcion autorizado : Nat) : Bool :=
  decide (suscrito + nuevaSuscripcion ≤ autorizado)

/-! ## Derecho preferente (Art. 181) -/

/-- Art. 181: "Los accionistas tendrán derecho preferente, en proporción a sus
acciones, para suscribir las que se emitan en cada caso de aumento de capital
suscrito cuyo pago se haga en numerario". Acciones nuevas que corresponden a
un accionista, truncadas a la unidad (I-1225). -/
def accionesPreferentes (accionesDelAccionista accionesEmitidas accionesNuevas : Nat) : Nat :=
  accionesDelAccionista * accionesNuevas / accionesEmitidas

/-- La suma de lo que corresponde a los accionistas no pasa de las acciones
nuevas, porque cada parte se trunca. -/
theorem preferentes_de_dos_no_exceden (a b n : Nat) (hn : 0 < a + b) :
    accionesPreferentes a (a + b) n + accionesPreferentes b (a + b) n ≤ n := by
  simp only [accionesPreferentes]
  have ha := Nat.div_mul_le_self (a * n) (a + b)
  have hb := Nat.div_mul_le_self (b * n) (a + b)
  have h : a * n / (a + b) + b * n / (a + b) ≤ (a * n + b * n) / (a + b) := by
    rw [Nat.le_div_iff_mul_le hn, Nat.add_mul]
    omega
  have h2 : (a * n + b * n) / (a + b) = n := by
    rw [← Nat.add_mul, Nat.mul_div_cancel_left n hn]
  omega

example : accionesPreferentes 25 100 40 = 10 := by decide

/-- Art. 181: el derecho "se ejercerá dentro de los treinta días siguientes a
la publicación, en el portal de la Superintendencia de Compañías, Valores y
Seguros, del aviso del respectivo acuerdo de la junta general". Y los
certificados de preferencia "deberán ser puestos a disposición de los
accionistas que consten en el libro de acciones y accionistas dentro de los
quince días hábiles siguientes a la fecha del acuerdo de aumento de capital." -/
def preferenciaEjercidaATiempo (diasDesdeLaPublicacion : Nat) : Bool :=
  decide (diasDesdeLaPublicacion ≤ 30)

def certificadosATiempo (diasHabilesDesdeElAcuerdo : Nat) : Bool :=
  decide (diasHabilesDesdeElAcuerdo ≤ 15)

/-! ## Readquisición de acciones propias (Art. 192) -/

/-- Art. 192, literales a) a d): la readquisición requiere "la mayoría de los
accionistas concurrentes a la reunión respectiva", el "consentimiento expreso
del accionista cuyas acciones se pretenden readquirir", que la operación "no
se efectuare con cargo al capital de la compañía" y "Que las acciones
adquiridas estén liberadas". El literal a) pide la mayoría de los
concurrentes, no la de los votos emitidos: el modelo la lee como más de la
mitad del capital presente (I-1226). -/
structure Readquisicion where
  capitalAFavor : Nat
  capitalConcurrente : Nat
  consienteElAccionista : Bool
  costo : Nat
  utilidadesYReservasLibres : Nat
  accionesLiberadas : Bool

def readquisicionValida (r : Readquisicion) : Bool :=
  decide (r.capitalConcurrente < r.capitalAFavor * 2) && r.consienteElAccionista &&
    decide (r.costo ≤ r.utilidadesYReservasLibres) && r.accionesLiberadas

/-- Sin fondos libres que la cubran, la readquisición no vale aunque la junta
la apruebe por unanimidad. -/
theorem sin_fondos_no_hay_readquisicion (r : Readquisicion)
    (h : r.utilidadesYReservasLibres < r.costo) : readquisicionValida r = false := by
  simp only [readquisicionValida, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

example : readquisicionValida ⟨51, 100, true, 10, 10, true⟩ = true := by decide
example : readquisicionValida ⟨50, 100, true, 10, 10, true⟩ = false := by decide

/-- Art. 192: "Las acciones deberán ser enajenadas en el plazo máximo de cinco
años contado desde su adquisición." Pasado ese plazo, se convoca a junta para
amortizarlas. -/
def debeConvocarseParaAmortizar (aniosDesdeLaAdquisicion : Nat) (enajenadas : Bool) : Bool :=
  !enajenadas && decide (5 ≤ aniosDesdeLaAdquisicion)

/-- Art. 192: "las acciones que no hubieren sido readquiridas por la compañía
conformarán el 100% del capital habilitado para ejercer los derechos políticos
e informacionales". -/
def capitalHabilitado (capitalSuscrito accionesEnTesoreria : Nat) : Nat :=
  capitalSuscrito - accionesEnTesoreria

/-! ## Voto (Art. 210) -/

/-- Art. 210: "Las acciones con derecho a voto lo tendrán en proporción a su
valor pagado." Votos de un accionista, en la unidad del capital pagado. -/
def votosDelAccionista (valorPagado : Nat) (conDerechoAVoto : Bool) : Nat :=
  if conDerechoAVoto then valorPagado else 0

/-- Pagar más nunca da menos votos. -/
theorem mas_pagado_mas_votos (a b : Nat) (h : a ≤ b) :
    votosDelAccionista a true ≤ votosDelAccionista b true := by
  simp only [votosDelAccionista, ite_true]
  exact h

example : votosDelAccionista 400 true = 400 := rfl
example : votosDelAccionista 400 false = 0 := rfl

end LeyesEcuador.LeyCompanias
