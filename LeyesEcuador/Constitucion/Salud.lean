import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Educacion

/-!
# Salud (Constitución, Arts. 362 y 364 a 366)

Autor: Daniel Sánchez

La gratuidad de los servicios estatales de salud y las condiciones para que el Estado apoye a
instituciones autónomas y privadas, y a quién no se puede penar por consumir. La negativa de atención de emergencia se evalúa por separado.
-/

namespace LeyesEcuador.Constitucion

/-- Quién presta el servicio de salud. -/
inductive PrestadorDeSalud where
  | estatal
  | autonomo
  | privado
  | comunitario
  deriving Repr, DecidableEq

/-- Art. 362: "Los servicios públicos estatales de salud serán universales y gratuitos en todos
los niveles de atención y comprenderán los procedimientos de diagnóstico, tratamiento,
medicamentos y rehabilitación necesarios." El texto garantiza la gratuidad solo en los
servicios estatales. -/
def costoParaElPaciente (p : PrestadorDeSalud) (precio : Nat) : Nat :=
  match p with
  | .estatal => 0
  | _ => precio

theorem servicio_estatal_gratuito (precio : Nat) : costoParaElPaciente .estatal precio = 0 := rfl

/-- Nunca se paga más que el precio. -/
theorem costo_no_excede_el_precio (p : PrestadorDeSalud) (precio : Nat) :
    costoParaElPaciente p precio ≤ precio := by
  cases p <;> simp [costoParaElPaciente]

/-- Art. 366: el Estado "podrá apoyar financieramente a las autónomas y privadas siempre que no
tengan fines de lucro, que garanticen gratuidad en las prestaciones, cumplan las políticas
públicas y aseguren calidad, seguridad y respeto a los derechos". -/
def puedeRecibirApoyoEnSalud (sinFinesDeLucro gratuidad cumplePoliticas aseguraCalidad : Bool) :
    Bool :=
  sinFinesDeLucro && gratuidad && cumplePoliticas && aseguraCalidad

/-- En salud como en educación (Art. 348), una institución con fines de lucro no recibe fondos
públicos. -/
theorem con_lucro_sin_fondos_publicos (g c q : Bool) :
    puedeRecibirApoyoEnSalud false g c q = false ∧ lucroPermitido false true = false := by
  simp [puedeRecibirApoyoEnSalud, lucroPermitido]

/-! ## Art. 365. Atención de emergencia -/

/-- Sujetos nombrados por el Art. 365. El profesional puede estar obligado
aunque se desconozca en qué clase de establecimiento trabaja. -/
inductive ObligadoArt365 where
  | establecimientoPublico
  | establecimientoPrivado
  | profesionalDeSalud
  deriving Repr, DecidableEq

/-- En cada hecho, `none` indica que el dato aún no está acreditado (I-258). -/
structure CasoArt365 where
  obligado : ObligadoArt365
  emergencia : Option Bool
  atencionNegada : Option Bool

inductive ResultadoArt365 where
  | negativaProhibida
  | sinNegativa
  | fueraDelSupuesto
  | faltanDatos
  deriving Repr, DecidableEq

/-- Art. 365. "Por ningún motivo los establecimientos públicos o privados ni los
profesionales de la salud negarán la atención de emergencia." La calificación
de la emergencia es un dato de entrada. La sanción se remite a la ley. -/
def evaluarArt365 (caso : CasoArt365) : ResultadoArt365 :=
  match caso.emergencia, caso.atencionNegada with
  | some false, _ => .fueraDelSupuesto
  | some true, some true => .negativaProhibida
  | some true, some false => .sinNegativa
  | _, _ => .faltanDatos

theorem negativa_prohibida_iff (c : CasoArt365) :
    evaluarArt365 c = .negativaProhibida ↔
      c.emergencia = some true ∧ c.atencionNegada = some true := by
  unfold evaluarArt365
  split <;> simp_all

/-- Un cambio de prestador nunca cambia la evaluación de los mismos hechos. -/
theorem art365_independiente_del_obligado (c : CasoArt365) (otro : ObligadoArt365) :
    evaluarArt365 { c with obligado := otro } = evaluarArt365 c := rfl

theorem emergencia_desconocida (s : ObligadoArt365) (negada : Option Bool) :
    evaluarArt365 ⟨s, none, negada⟩ = .faltanDatos := rfl

example : evaluarArt365 ⟨.establecimientoPublico, some true, some true⟩ =
    .negativaProhibida := by decide
example : evaluarArt365 ⟨.establecimientoPrivado, some true, some true⟩ =
    .negativaProhibida := by decide
example : evaluarArt365 ⟨.profesionalDeSalud, some true, some true⟩ =
    .negativaProhibida := by decide
example : evaluarArt365 ⟨.establecimientoPrivado, some true, some false⟩ =
    .sinNegativa := by decide
example : evaluarArt365 ⟨.establecimientoPublico, some false, some true⟩ =
    .fueraDelSupuesto := by decide
example : evaluarArt365 ⟨.profesionalDeSalud, some true, none⟩ =
    .faltanDatos := by decide

/-! ## Art. 364: adicciones -/

/-- Quién se relaciona con la sustancia, y para qué. -/
inductive ConductaConSustancias where
  | consumoOcasional
  | consumoHabitual
  | consumoProblematico
  | trafico
  deriving Repr, DecidableEq

/-- Art. 364: al Estado le corresponde "ofrecer tratamiento y rehabilitación a los consumidores
ocasionales, habituales y problemáticos." -/
def tieneDerechoATratamiento : ConductaConSustancias → Bool
  | .trafico => false
  | _ => true

/-- Art. 364: "En ningún caso se permitirá su criminalización ni se vulnerarán sus derechos
constitucionales." "Su" se refiere a los consumidores que nombra la oración anterior (I-263). -/
def criminalizacionPermitida (c : ConductaConSustancias) : Bool := !tieneDerechoATratamiento c

/-- A quien el Estado debe tratar no lo puede penar por consumir. -/
theorem consumidor_se_trata_no_se_pena (c : ConductaConSustancias)
    (h : tieneDerechoATratamiento c = true) : criminalizacionPermitida c = false := by
  simp [criminalizacionPermitida, h]

theorem solo_el_trafico_es_criminalizable (c : ConductaConSustancias) :
    criminalizacionPermitida c = true ↔ c = .trafico := by
  cases c <;> decide

end LeyesEcuador.Constitucion
