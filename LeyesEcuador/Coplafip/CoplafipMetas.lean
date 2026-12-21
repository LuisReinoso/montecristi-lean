import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.FinanzasPublicas
import LeyesEcuador.Constitucion.Territorio
import LeyesEcuador.Coplafip.CoplafipRecursos

/-!
# Suspensión de las reglas y fijación de metas (COPLAFIP, innumerados 16 a 23 tras el Art. 177)

Autor: Daniel Sánchez

Cuándo y por cuánto tiempo se suspenden las reglas fiscales, quién lo aprueba,
y el calendario de abril con el que se fijan las metas totales y sectoriales.
-/

namespace LeyesEcuador.Coplafip

open Constitucion

/-! ## Causales de suspensión -/

inductive CausalDeSuspension where
  /-- Estado de excepción, con el costo del evento. -/
  | estadoDeExcepcion (costo : Nat)
  | recesionGrave
  deriving Repr, DecidableEq

/-- `innumerado-tras-177-16`: las causales son los estados de excepción "que sean eventos significativos y que
superen 1% del PIB conforme a lo establecido por Reglamento", y la "Recesión económica grave que será
definida mediante Reglamento." -/
def causalProcede (pib : Nat) : CausalDeSuspension → Bool
  | .estadoDeExcepcion costo => decide (pib < costo * 100)
  | .recesionGrave => true

/-- Un estado de excepción que cuesta justo el 1 % del PIB no basta. -/
example : causalProcede 120000 (.estadoDeExcepcion 1200) = false := by decide
example : causalProcede 120000 (.estadoDeExcepcion 1201) = true := by decide

/-- `innumerado-tras-177-16`: la suspensión es "por un periodo que no exceda de dos años fiscales", y se puede
extender "por un periodo que no exceda un año fiscal adicional." -/
def suspensionValida (anios extension : Nat) : Bool := decide (anios ≤ 2) && decide (extension ≤ 1)

/-- Nunca se suspenden las reglas más de tres años seguidos. -/
theorem suspension_maxima (a e : Nat) (h : suspensionValida a e = true) : a + e ≤ 3 := by
  simp only [suspensionValida, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- `innumerado-tras-177-16`: en el estado de excepción, "la solicitud será aprobada por la o el Presidente de la
República"; en la recesión, "elevada para aprobación de la Asamblea Nacional con la mayoría calificada
de los miembros que asistan a la sesión." La mayoría calificada son dos tercios de los asistentes
(I-1718). -/
def suspensionAprobada (c : CausalDeSuspension) (apruebaLaPresidencia : Bool)
    (votos asistentes : Nat) : Bool :=
  match c with
  | .estadoDeExcepcion _ => apruebaLaPresidencia
  | .recesionGrave => alMenos 2 3 votos asistentes

/-- Con 120 asambleístas presentes hacen falta 80 votos. -/
example : suspensionAprobada .recesionGrave true 80 120 = true := by decide
example : suspensionAprobada .recesionGrave true 79 120 = false := by decide

/-- La Presidencia no puede suspender las reglas por una recesión sin la Asamblea. -/
theorem recesion_necesita_asamblea (p : Bool) (n : Nat) (h : 0 < n) :
    suspensionAprobada .recesionGrave p 0 n = false := by
  simp [suspensionAprobada, alMenos]; omega

/-- `innumerado-tras-177-16`: el ente rector "elevará informes semestrales al Presidente de la República y a la
Asamblea Nacional según corresponda". Informes en una suspensión de tantos años. -/
def informesDeSuspension (anios : Nat) : Nat := anios * informesSemestralesAlAnio

example : informesDeSuspension 2 = 4 := by decide

/-! ## Calendario de las metas -/

/-- `innumerado-tras-177-17`: "Hasta el 15 de abril de cada año se determinará los objetivos, límites y metas
fiscales del Sector Público no Financiero y la Seguridad Social, las metas y límites para el
Presupuesto General del Estado deberán ser determinadas dentro de los 7 días siguientes." Días de
abril. -/
def ultimoDiaMetasTotales : Nat := 15
def ultimoDiaMetasDelPresupuesto : Nat := ultimoDiaMetasTotales + 7

/-- `innumerado-tras-177-18`: el ente rector envía la propuesta "en el plazo de 2 días posterior"; "El Comité
decidirá en 5 días sobre la propuesta por mayoría simple"; si observa, el ente rector "remitirá una
nueva propuesta en el plazo de dos días"; el Comité se pronuncia "en el plazo de tres (3) días"; y "al
siguiente día de la determinación de las metas fiscales sectoriales" las informa. -/
def diasMetasSectoriales : List Nat := [2, 5, 2, 3, 1]

/-- `innumerado-tras-177-20`: "Hasta el 30 de abril de cada año el ente rector de las finanzas públicas deberá
publicar las metas fiscales." -/
def publicacionDeMetasEnPlazo (mes dia : Nat) : Bool := noDespuesDe mes dia 4 30

/-- Aunque se agoten todos los plazos, las metas sectoriales quedan listas el 28 de abril, dos días antes
de la fecha de publicación (días corridos, I-1701). -/
theorem calendario_de_abril_cabe :
    ultimoDiaMetasTotales + diasMetasSectoriales.sum = 28 ∧
      publicacionDeMetasEnPlazo 4 (ultimoDiaMetasTotales + diasMetasSectoriales.sum) = true := by
  decide

/-! ## Comité Nacional de Coordinación Fiscal -/

/-- `innumerado-tras-177-21`: el Comité "estará conformado por once (11) miembros": un representante de la
Presidencia, que "lo presidirá y tendrá de ser el caso voto dirimente"; uno de la planificación; uno
del Banco Central; uno por los GAD municipales, uno por los provinciales y uno por los parroquiales;
"un representante de cada una de las Entidades de la Seguridad Social (IESS - ISSFA - ISSPOL)"; uno de
las empresas públicas; y uno de la Asamblea. -/
def miembrosDelComite : List Nat := [1, 1, 1, 1, 1, 1, 3, 1, 1]

/-- La lista suma los once que dice el texto. -/
theorem comite_de_once : miembrosDelComite.sum = 11 := by decide

/-- Los GAD y la seguridad social, a quienes se fijan las metas, tienen seis de los once votos. -/
theorem evaluados_son_mayoria : mayoriaAbsoluta (1 + 1 + 1 + 3) 11 = true := by decide

/-- Lo que hace el Comité con el segundo envío. -/
inductive ResultadoDelSegundoEnvio where
  | rigeLaPropuesta
  | rechazadaOModificada
  | fijaElEnteRector
  deriving Repr, DecidableEq

/-- `innumerado-tras-177-18`: el Comité "solo podrá rechazarla o modificarla con el voto de dos tercios de los
miembros." Y "Si en los plazos referidos el Comité Nacional de Coordinación Fiscal, no determina y
comunica las metas sectoriales referidas en este artículo, el ente rector de las finanzas públicas
fijará las metas sectoriales correspondientes." -/
def segundoEnvio (sePronunciaATiempo : Bool) (votosEnContra : Nat) : ResultadoDelSegundoEnvio :=
  if !sePronunciaATiempo then .fijaElEnteRector
  else if alMenos 2 3 votosEnContra 11 then .rechazadaOModificada
  else .rigeLaPropuesta

/-- Con once miembros, dos tercios son ocho votos: los seis de los GAD y la seguridad social no
bastan para rechazar la propuesta. -/
theorem ocho_votos_para_rechazar :
    segundoEnvio true 8 = .rechazadaOModificada ∧ segundoEnvio true 7 = .rigeLaPropuesta := by
  decide

/-- `innumerado-tras-177-18`: en el primer envío el Comité decide "por mayoría simple aceptando u observando la
propuesta." El voto de quien preside resuelve el empate (I-1702). -/
def primerEnvioAceptado (aFavor observan : Nat) (votoDeQuienPreside : Bool) : Bool :=
  resuelveConDirimente aFavor observan votoDeQuienPreside

/-- Observar es más fácil que rechazar: seis votos bastan la primera vez. -/
example : primerEnvioAceptado 5 6 true = false := by decide

/-! ## Informes -/

/-- `innumerado-tras-177-23`: el ente rector y cada nivel de gobierno "publicará informes trimestrales que
permitan evaluar el cumplimiento de los objetivos y metas en el ejercicio fiscal". Meses desde el
anterior. -/
def informeDeReglasAlDia (mesesDesdeElUltimo : Nat) : Bool := decide (mesesDesdeElUltimo ≤ 3)

example : informeDeReglasAlDia 4 = false := by decide

end LeyesEcuador.Coplafip
