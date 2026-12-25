import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.Constitucion.Asamblea

/-!
# Concurso preventivo, concurso de acreedores y quiebra (COGEP, Arts. 415, 419, 420, 425 a 428, 430, 432 y 435)

Autor: Daniel Sánchez

La espera de hasta tres años del concurso preventivo, la conversión en concurso voluntario cuando
el pasivo excede del 120 % del activo, la votación de la junta de acreedores por montos, los
términos de oposición, la rehabilitación del fallido y el reparto de los bienes que adquiere
después.
-/

namespace LeyesEcuador.COGEP

open Constitucion

/-! ## Arts. 415, 419 y 420: concurso preventivo -/

/-- Art. 415: el concordato debe permitir al deudor "solventar sus acreencias en un plazo razonable,
no mayor a tres años." Art. 419, numeral 4: "El tiempo de espera que solicita, que no podrá exceder
de tres años." Meses de espera como máximo. -/
def esperaMaximaEnMeses : Nat := 3 * 12

/-- La espera solicitada, en meses, cabe en el concurso preventivo. -/
def esperaAdmisible (meses : Nat) : Bool := decide (meses ≤ esperaMaximaEnMeses)

example : esperaAdmisible 36 = true ∧ esperaAdmisible 37 = false := by decide

/-- Art. 420: el auditor informa "dentro del término máximo de diez días desde la fecha de
nombramiento y posesión." -/
def terminoInformeDelAuditor : Nat := 10

/-- Art. 420: "Si del informe de la o del auditor aparece que había uno o más créditos cuyo
vencimiento se produjo antes de la presentación de la solicitud de concurso preventivo, o que el
pasivo excede del 120% del activo, la o el juzgador declarará concluido el procedimiento de
concurso preventivo y dará inicio al concurso de acreedores voluntario." -/
def pasaAConcursoVoluntario (creditoVencidoAntesDeLaSolicitud : Bool)
    (pasivo activo : Centavos) : Bool :=
  creditoVencidoAntesDeLaSolicitud || decide (activo * 120 < pasivo * 100)

/-- Un pasivo igual al 120 % del activo todavía no lo excede. -/
example : pasaAConcursoVoluntario false 120 100 = false ∧
    pasaAConcursoVoluntario false 121 100 = true := by decide

/-- Art. 420: la junta "se realizará no antes de diez días ni después de veinte de la fecha de la
convocatoria." Días desde la convocatoria (I-614). -/
def juntaEnFecha (diasDesdeLaConvocatoria : Nat) : Bool :=
  decide (10 ≤ diasDesdeLaConvocatoria) && decide (diasDesdeLaConvocatoria ≤ 20)

/-- Art. 420: "Las o los acreedores serán citados en persona o mediante tres boletas en sus
domicilios o lugares de trabajo, no estando permitido citarles por ningún medio de comunicación." -/
def citacionDelAcreedorValida (enPersona : Bool) (boletas : Nat) (porMedioDeComunicacion : Bool) :
    Bool :=
  !porMedioDeComunicacion && (enPersona || decide (3 ≤ boletas))

/-! ## Arts. 425 y 426: oposición al concurso -/

/-- Art. 425: "El término para deducir oposición será de diez días a partir de la citación."
Art. 426: el deudor, "en el término de diez días a partir de la citación, podrá oponerse pagando
la deuda." -/
def terminoOposicionAlConcurso : Nat := 10

/-- La oposición del acreedor (Art. 425) o del deudor que paga (Art. 426) llega a tiempo. -/
def oposicionAlConcursoOportuna (cal : Calendario) (citacion presentacion : Nat) : Bool :=
  enTermino cal terminoOposicionAlConcurso citacion presentacion

/-- Art. 426: la oposición al concurso necesario exige pagar la deuda. -/
def oposicionAlConcursoNecesarioProcede (cal : Calendario) (citacion presentacion : Nat)
    (pagado deuda : Centavos) : Bool :=
  oposicionAlConcursoOportuna cal citacion presentacion && decide (deuda ≤ pagado)

/-! ## Art. 427: junta de acreedores -/

/-- Voto de una o un acreedor en la junta. -/
structure VotoDeAcreedor where
  /-- Monto de su crédito. -/
  monto : Centavos
  /-- Vota a favor de la espera. -/
  aFavor : Bool
  deriving Repr, DecidableEq

/-- Suma de los créditos que votan a favor. -/
def montoAFavor (votos : List VotoDeAcreedor) : Centavos :=
  (votos.filter (·.aFavor)).foldr (fun v s => v.monto + s) 0

/-- Número de acreedores que votan a favor. -/
def votantesAFavor (votos : List VotoDeAcreedor) : Nat := (votos.filter (·.aFavor)).length

/-- Algún acreedor tiene, por sí solo, más de la mitad del pasivo. -/
def hayAcreedorMayoritario (pasivoTotal : Centavos) (votos : List VotoDeAcreedor) : Bool :=
  votos.any (fun v => mayoriaAbsoluta v.monto pasivoTotal)

/-- Art. 427: "Se votará por porcentajes de las acreencias frente a la masa total del pasivo."
"Si una mayoría de acreedores que representen más de la mitad de los créditos autoriza la espera
solicitada, las y los acreedores y la o el deudor negociarán el concordato". "Si una o un solo
acreedor representa más de la mitad de los créditos, será necesario el voto de al menos otra u
otro acreedor." La mayoría se cuenta por montos (I-615). -/
def esperaAutorizada (pasivoTotal : Centavos) (votos : List VotoDeAcreedor) : Bool :=
  mayoriaAbsoluta (montoAFavor votos) pasivoTotal &&
    (!hayAcreedorMayoritario pasivoTotal votos || decide (2 ≤ votantesAFavor votos))

/-- Un acreedor con el 60 % del pasivo no autoriza la espera solo; con otro voto, sí. -/
example : esperaAutorizada 100 [⟨60, true⟩, ⟨40, false⟩] = false ∧
    esperaAutorizada 100 [⟨60, true⟩, ⟨10, true⟩, ⟨30, false⟩] = true := by decide

/-- Sin un acreedor mayoritario, basta superar la mitad de los créditos. -/
example : esperaAutorizada 100 [⟨30, true⟩, ⟨21, false⟩, ⟨49, false⟩] = false ∧
    esperaAutorizada 100 [⟨30, true⟩, ⟨21, true⟩, ⟨49, false⟩] = true := by decide

/-- Art. 427: "Si las o los acreedores hipotecarios o privilegiados votan, perderán su preferencia
o privilegio." -/
def conservaPreferencia (hipotecarioOPrivilegiado voto : Bool) : Bool :=
  hipotecarioOPrivilegiado && !voto

theorem votar_pierde_preferencia (h : Bool) : conservaPreferencia h true = false := by
  cases h <;> rfl

/-! ## Art. 428: oposición a lo resuelto en la junta -/

/-- Art. 428: la oposición se deduce "dentro del término de diez días contados a partir de la
notificación a las o los acreedores con lo resuelto en la junta." Y: "en el término de diez días,
se efectuará la audiencia en la que la o el juzgador resolverá el incidente." -/
def terminoOposicionALaJunta : Nat := 10

/-- Art. 428, numeral 1: "Una espera, con capitalización de intereses ordinarios, con una duración
máxima igual a la menor que asuman las o los acreedores que hayan suscrito el convenio." -/
def esperaPropuestaAdmisible (propuesta : Nat) (esperasDeLosSuscriptores : List Nat) : Bool :=
  match esperasDeLosSuscriptores with
  | [] => false
  | e :: es => decide (propuesta ≤ es.foldr min e)

example : esperaPropuestaAdmisible 12 [24, 12, 18] = true ∧
    esperaPropuestaAdmisible 13 [24, 12, 18] = false := by decide

/-! ## Arts. 430, 432 y 435: rehabilitación, bienes nuevos e informe del síndico -/

/-- Art. 430: "Si los bienes alcanzan para pagar la totalidad de los créditos, la o el juzgador
declarará extinguida la obligación y rehabilitará a la o al deudor." Y "También se rehabilitará a la o al
fallido, persona natural contra quien haya seguido el proceso, si este se encuentra en estado de abandono por más de diez años, siempre que no se haya dado
antes la declaración de fraudulencia." `ultimoActo` es la fecha del último acto del proceso. -/
def rehabilitacionProcede (bienes creditos : Centavos) (ultimoActo hoy : Fecha)
    (esPersonaNatural declaradoFraudulento : Bool) : Bool :=
  decide (creditos ≤ bienes) ||
    (esPersonaNatural && !declaradoFraudulento && !hoy.noDespuesDe (ultimoDiaDelPlazo ultimoActo (10 * 12)))

/-- Proceso abandonado desde el 15 de marzo de 2016: el 15 de marzo de 2026 aún no han pasado
más de diez años; al día siguiente, sí. -/
example : rehabilitacionProcede 0 1 ⟨2016, 3, 15⟩ ⟨2026, 3, 15⟩ true false = false ∧
    rehabilitacionProcede 0 1 ⟨2016, 3, 15⟩ ⟨2026, 3, 16⟩ true false = true ∧
    rehabilitacionProcede 0 1 ⟨2016, 3, 15⟩ ⟨2026, 3, 16⟩ false false = false ∧
    rehabilitacionProcede 0 1 ⟨2016, 3, 15⟩ ⟨2026, 3, 16⟩ true true = false := by decide

/-- Art. 432: de los bienes que el fallido adquiera, "el 50% pasará a la masa común repartible
entre acreedores, y quedará el otro 50% para los gastos personales de la o del fallido y de su
familia". Parte que va a la masa. -/
def parteDeLaMasa (adquirido : Centavos) : Centavos := porcentaje 50 adquirido

/-- Parte que queda al fallido: el resto, para que no se pierda ningún centavo. -/
def parteDelFallido (adquirido : Centavos) : Centavos := adquirido - parteDeLaMasa adquirido

theorem bienes_nuevos_se_reparten (a : Nat) :
    parteDeLaMasa a + parteDelFallido a = a := by
  exact Nat.add_sub_of_le (Nat.div_le_of_le_mul (by simp only [Nat.mul_comm 100]; omega))

/-- Art. 435: "Quince días después de su posesión, la o el síndico informará acerca del estado de
los negocios de la o del fallido y de los bienes embargados". -/
def diasParaElInformeDelSindico : Nat := 15

end LeyesEcuador.COGEP
