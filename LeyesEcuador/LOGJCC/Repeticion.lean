import LeyesEcuador.LOGJCC.NormasComunes

/-!
# Acción de repetición (LOGJCC, Arts. 67 y 69)

Autor: Daniel Sánchez

Cuándo procede la repetición contra servidores públicos, su prescripción de cuatro años y el
término de la investigación previa a la demanda. Los cuatro años se cuentan en meses
calendario, como el año del Art. 78 (I-1111): el modelo recibe los meses transcurridos desde el
pago total (I-1114).
-/

namespace LeyesEcuador.LOGJCC

/-! ## Art. 67: objeto y prescripción -/

/-- La condena que obliga al Estado a reparar. -/
inductive CondenaAlEstado where
  /-- Sentencia o auto definitivo en un proceso de garantías jurisdiccionales. -/
  | garantiaJurisdiccional
  /-- Sentencia o resolución definitiva de un organismo internacional de protección de
  derechos. -/
  | organismoInternacional
  /-- Otra condena, fuera de esos dos procesos. -/
  | otra
  deriving DecidableEq, Repr

/-- Lo que el Art. 67 necesita saber de un caso. -/
structure CasoRepeticion where
  condena : CondenaAlEstado
  /-- La condena es a reparar materialmente. -/
  reparacionMaterial : Bool
  /-- El servidor actuó con dolo o culpa grave en el ejercicio de sus funciones. -/
  doloOCulpaGrave : Bool
  /-- El Estado ya hizo el pago total. -/
  pagoTotal : Bool
  /-- Meses desde el pago total. -/
  mesesDesdeElPago : Nat
  deriving Repr

/-- Art. 67: la repetición busca "hacer efectiva la responsabilidad patrimonial por dolo o culpa
grave de las servidoras y servidores públicos en el ejercicio de sus funciones, cuando el Estado
ha sido condenado a reparar materialmente mediante sentencia o auto definitivo en un proceso de
garantías jurisdiccionales o en una sentencia o resolución definitiva de un organismo
internacional de protección de derechos." -/
def materiaDeRepeticion (c : CasoRepeticion) : Bool :=
  c.condena != .otra && c.reparacionMaterial && c.doloOCulpaGrave

/-- Art. 67: "La acción de repetición prescribirá en el plazo de cuatro años, contados a partir
de la realización del pago total hecho por el Estado." -/
def mesesPrescripcionRepeticion : Nat := 4 * 12

/-- Antes del pago total el plazo no empieza a correr; después, la acción vive cuarenta y ocho
meses. -/
def repeticionNoPrescrita (c : CasoRepeticion) : Bool :=
  !c.pagoTotal || dentroDe mesesPrescripcionRepeticion c.mesesDesdeElPago

/-- Procede la repetición si el caso es de su materia y la acción no ha prescrito. -/
def procedeRepeticion (c : CasoRepeticion) : Bool :=
  materiaDeRepeticion c && repeticionNoPrescrita c

/-- Sin dolo ni culpa grave no hay repetición, por grande que sea la condena. -/
theorem sin_dolo_no_hay_repeticion (c : CasoRepeticion) (h : c.doloOCulpaGrave = false) :
    procedeRepeticion c = false := by
  simp [procedeRepeticion, materiaDeRepeticion, h]

/-- Pagado el total, a los cuarenta y nueve meses la acción ha prescrito. -/
theorem prescrita_tras_cuatro_anios (c : CasoRepeticion) (hp : c.pagoTotal = true)
    (hm : 4 * 12 < c.mesesDesdeElPago) : procedeRepeticion c = false := by
  simp only [procedeRepeticion, repeticionNoPrescrita, hp, dentroDe, mesesPrescripcionRepeticion]
  have : ¬ c.mesesDesdeElPago ≤ 4 * 12 := by omega
  simp [this]

/-! ## Art. 69: investigación previa -/

/-- Art. 69: "La investigación prevista en este artículo no podrá extenderse por más del término
de veinte días, transcurrido el cual la máxima autoridad de la entidad o la Procuradora o
Procurador General deberá presentar la demanda." -/
def diasInvestigacionPrevia : Nat := 20

/-- Art. 69: "De no determinarse la identidad de los presuntos responsables, la Procuradora o
Procurador presentarán la demanda en contra de la máxima autoridad de la entidad." -/
inductive DemandadoRepeticion where
  | presuntosResponsables
  | maximaAutoridad
  deriving DecidableEq, Repr

def demandadoRepeticion (responsablesIdentificados : Bool) : DemandadoRepeticion :=
  if responsablesIdentificados then .presuntosResponsables else .maximaAutoridad

/-- La demanda es exigible cuando venció la investigación: al día veintiuno sin demanda, la
autoridad o el Procurador está en mora. -/
def demandaRepeticionEnMora (demandaPresentada : Bool) (diasDeInvestigacion : Nat) : Bool :=
  !demandaPresentada && !dentroDe diasInvestigacionPrevia diasDeInvestigacion

example : demandaRepeticionEnMora false 20 = false ∧ demandaRepeticionEnMora false 21 = true :=
  ⟨rfl, rfl⟩

end LeyesEcuador.LOGJCC
