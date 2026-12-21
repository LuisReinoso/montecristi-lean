import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Competencias
import LeyesEcuador.Constitucion.FinanzasPublicas
import LeyesEcuador.Constitucion.Planificacion
import LeyesEcuador.Constitucion.ServicioPublico
import LeyesEcuador.Constitucion.Territorio

/-!
# Ámbito, consejos y Plan Nacional de Desarrollo (COPLAFIP, Arts. 4, 23, 25, 27, 28, 34, 37 a 40.2, 51, 70 y 75)

Autor: Daniel Sánchez

A quién se aplica el Código, cómo se clasifica el sector público, quién integra
y preside los consejos de planificación, y desde cuándo rige el Plan Nacional
de Desarrollo aunque el Consejo no lo apruebe.

La observancia del plan (Art. 34), su período (Art. 37) y las presidencias de los
consejos (Arts. 23 y 28) se prueban iguales a las de la Constitución.
-/

namespace LeyesEcuador.Coplafip

open Constitucion

/-! ## Arts. 4 y 70: ámbito -/

/-- Art. 4: "Se someterán a este código todas las entidades, instituciones y organismos
comprendidos en los artículos 225, 297 y 315 de la Constitución de la República." Basta uno de
los tres: ser sector público (225), recibir o transferir bienes o recursos públicos (297) o
ser empresa pública (315). -/
def sometidaAlCodigo (sectorPublico recibeRecursosPublicos empresaPublica : Bool) : Bool :=
  sectorPublico || recibeRecursosPublicos || empresaPublica

/-- Art. 70: "Todas las entidades, instituciones y organismos comprendidos en los artículos
225, 297 y 315 de la Constitución de la República se sujetarán al SINFIP". -/
def sujetaAlSinfip (sectorPublico recibeRecursosPublicos empresaPublica : Bool) : Bool :=
  [sectorPublico, recibeRecursosPublicos, empresaPublica].any id

/-- El ámbito del Código y el del sistema de finanzas públicas son el mismo. -/
theorem mismo_ambito (s r e : Bool) : sujetaAlSinfip s r e = sometidaAlCodigo s r e := by
  cases s <;> cases r <;> cases e <;> rfl

/-- Todo lo que el Art. 225 de la Constitución llama sector público queda sometido. -/
theorem sector_publico_sometido (f r c p x y : Bool) (h : esSectorPublico f r c p = true) :
    sometidaAlCodigo (esSectorPublico f r c p) x y = true := by
  simp [sometidaAlCodigo, h]

/-- Una fundación privada que maneja recursos públicos también. -/
example : sometidaAlCodigo false true false = true := by decide

/-! ## Clasificación del sector público (innumerado tras el Art. 8) -/

/-- Clases de entidad que distingue el innumerado. -/
inductive ClaseDeEntidad where
  /-- Actividad principal monetaria o de intermediación financiera. -/
  | financiera
  | funcionEjecutiva
  | regimenGalapagos
  | otraFuncionDelEstado
  | gobiernoAutonomo
  /-- Persona jurídica creada por acto normativo de un GAD, que no es empresa pública. -/
  | personaCreadaPorGad
  /-- Empresa pública de cualquier nivel, también la de un GAD. -/
  | empresaPublica
  | seguridadSocial
  | bancoCentral
  deriving Repr, DecidableEq

inductive SectorFiscal where
  | financiero
  | gobiernoCentral
  | otrasFunciones
  | gobiernosAutonomos
  | empresasPublicas
  | seguridadSocial
  deriving Repr, DecidableEq

/-- `innumerado-tras-8-1`: el sector financiero "Comprende todas las entidades cuya actividad
principal es monetaria, de intermediación financiera"; el gobierno central "Está constituido
por las diferentes entidades que pertenecen a la Función Ejecutiva", y "se incluye el Régimen
Especial de Galápagos"; los gobiernos autónomos incluyen a "las personas jurídicas creadas por
acto normativo de los Gobiernos Autónomos Descentralizados, a excepción de sus empresas
públicas".
`innumerado-tras-8-1`: "El Banco Central del Ecuador no forma parte del sector público
financiero y, únicamente para el efecto de planificación y finanzas públicas, pertenecerá al
Gobierno Central". -/
def sectorFiscal : ClaseDeEntidad → SectorFiscal
  | .financiera => .financiero
  | .funcionEjecutiva | .regimenGalapagos | .bancoCentral => .gobiernoCentral
  | .otraFuncionDelEstado => .otrasFunciones
  | .gobiernoAutonomo | .personaCreadaPorGad => .gobiernosAutonomos
  | .empresaPublica => .empresasPublicas
  | .seguridadSocial => .seguridadSocial

/-- `innumerado-tras-8-1`: el numeral 2 llama "Sector público no financiero" a las funciones de
gobierno y a las empresas públicas. La seguridad social va aparte, en el numeral 3. -/
def esNoFinanciero : SectorFiscal → Bool
  | .financiero | .seguridadSocial => false
  | _ => true

/-- El Banco Central es monetario, pero se cuenta en el sector no financiero. -/
theorem banco_central_no_financiero : esNoFinanciero (sectorFiscal .bancoCentral) = true := rfl

/-- La seguridad social no es ni sector financiero ni no financiero: por eso las reglas
fiscales la nombran siempre aparte. -/
theorem seguridad_social_aparte :
    esNoFinanciero (sectorFiscal .seguridadSocial) = false ∧
      sectorFiscal .seguridadSocial ≠ .financiero := by decide

/-! ## Arts. 23 y 25: Consejo Nacional de Planificación -/

/-- Art. 23: además de "La Presidenta o Presidente de la República, quien lo presidirá y tendrá
voto dirimente", el consejo tiene "Cuatro representantes de los Gobiernos Autónomos
Descentralizados", "Siete delegados de la función ejecutiva", "El Secretario Nacional de
Planificación y Desarrollo", "Cuatro representantes de la sociedad civil" y "La Presidenta o
Presidente del Consejo de Educación Superior". En ese orden. -/
def integrantesConVoto : List Nat := [1, 4, 7, 1, 4, 1]

/-- Son dieciocho votos: el empate a nueve es posible, y por eso hace falta el dirimente. -/
theorem consejo_nacional_dieciocho : integrantesConVoto.sum = 18 := rfl

/-- La Presidencia, sus siete delegados y el Secretario Nacional suman nueve de los dieciocho
votos. Con el voto dirimente, el Ejecutivo decide solo. -/
theorem ejecutivo_decide_solo : resuelveConDirimente (1 + 7 + 1) (4 + 4 + 1) true = true := by
  decide

/-- Sin el voto dirimente a favor, los mismos nueve votos no bastan. -/
example : resuelveConDirimente 9 9 false = false := by decide

/-- Quien asiste al Consejo Nacional. -/
inductive AsistenteAlConsejo where
  | miembro
  | ministroDeFinanzas
  deriving Repr, DecidableEq

/-- Art. 23: los miembros "actuarán con voz y voto"; "El Ministro de Finanzas participará en el
Consejo con voz y sin voto." -/
def tieneVoto : AsistenteAlConsejo → Bool
  | .miembro => true
  | .ministroDeFinanzas => false

/-- El Consejo lo preside quien manda el Art. 279 de la Constitución. -/
theorem consejo_nacional_conforme_279 :
    quienPreside .nacional = .presidenteDeLaRepublica := rfl

inductive QuienDirigeLaSesion where
  | presidencia
  /-- Art. 23: "El Secretario Nacional de Planificación y Desarrollo actuará como
  Vicepresidente del Consejo." -/
  | secretarioNacional
  deriving Repr, DecidableEq

/-- Art. 25, numeral 1: "En su ausencia delegar la presidencia al vicepresidente del Consejo con
voz y voto dirimente". -/
def quienDirigeLaSesion (presidenciaPresente : Bool) : QuienDirigeLaSesion :=
  if presidenciaPresente then .presidencia else .secretarioNacional

example : quienDirigeLaSesion false = .secretarioNacional := by decide

/-! ## Arts. 27 y 75: delegación de facultades -/

inductive ResponsablePorElActo where
  | titular
  | delegado
  deriving Repr, DecidableEq

/-- Art. 27: los actos de los delegados del Secretario Nacional "tendrán la misma fuerza y
efecto que si los hubiere hecho el titular o la titular de dicha Secretaría y la
responsabilidad corresponderá al funcionario delegado." -/
def responsablePlanificacion (actuoUnDelegado : Bool) : ResponsablePorElActo :=
  if actuoUnDelegado then .delegado else .titular

/-- Art. 75: los del ministro de finanzas "tendrán la misma fuerza y efecto que si los hubiere
hecho el titular o la titular de esta Cartera de Estado y la responsabilidad corresponderá al
funcionario delegado." La delegación tiene que constar "por escrito"; sin ella no hay
delegado. -/
def responsableFinanzas (delegacionPorEscrito actuoUnDelegado : Bool) :
    Option ResponsablePorElActo :=
  if !actuoUnDelegado then some .titular
  else if delegacionPorEscrito then some .delegado else none

/-- Con delegación escrita, las dos entidades rectoras siguen la misma regla. -/
theorem misma_regla_de_delegacion (d : Bool) :
    responsableFinanzas true d = some (responsablePlanificacion d) := by
  cases d <;> rfl

/-! ## Art. 28: consejos de planificación de los GAD -/

/-- Art. 28: integran el consejo la máxima autoridad (1), "Un representante del legislativo
local", el servidor de planificación "y tres funcionarios del gobierno autónomo descentralizado
designados por la máxima autoridad del ejecutivo local" y "Tres representantes delegados por
las instancias de participación".
Art. 28, numeral 5: "Un representante de los niveles de gobierno parroquial rural, provincial y
regional en el caso de los municipios; y parroquial rural, municipal y provincial en el caso de
las regiones." Es uno solo por todos los niveles, y las provincias no lo tienen (I-1703).
Art. 28: en las parroquias, el Presidente de la Junta, "Un representante de los demás vocales de
la Junta Parroquial", un técnico y tres delegados de participación. -/
def integrantesDelConsejo : NivelGobierno → Option Nat
  | .central => none
  | .regional | .municipal => some (1 + 1 + (1 + 3) + 3 + 1)
  | .provincial => some (1 + 1 + (1 + 3) + 3)
  | .parroquial => some (1 + 1 + 1 + 3)

example : integrantesDelConsejo .municipal = some 10 := by decide
example : integrantesDelConsejo .provincial = some 9 := by decide
example : integrantesDelConsejo .parroquial = some 6 := by decide

/-- La máxima autoridad y los cuatro servidores que dependen de ella son la mitad del consejo
municipal: con el voto dirimente les basta. En la provincia ya son mayoría. -/
theorem ejecutivo_local_decide :
    resuelveConDirimente (1 + 4) (10 - 5) true = true ∧ mayoriaAbsoluta (1 + 4) 9 = true := by
  decide

/-- En la parroquia la participación ciudadana tiene la mitad de los votos. -/
theorem participacion_parroquial : 3 * 2 = 1 + 1 + 1 + 3 := rfl

/-- La presidencia es la del Art. 279 de la Constitución. -/
theorem consejo_local_conforme_279 :
    quienPreside .gobiernoAutonomo = .maximoRepresentanteDelGobierno := rfl

/-! ## Arts. 34 y 40: a quién obligan el plan y los lineamientos -/

/-- Art. 34: "Su observancia es obligatoria para el sector público e indicativa para los demás
sectores." -/
def observanciaArt34 (sectorPublico : Bool) : Observancia :=
  if sectorPublico then .obligatoria else .indicativa

/-- Es la regla del Art. 280 de la Constitución. -/
theorem art34_conforme_280 (s : Bool) : observanciaArt34 s = observanciaDelPlan s := rfl

/-- Art. 34: "Los presupuestos de los gobiernos autónomos descentralizados y sus empresas
públicas se sujetarán a sus propios planes, en el marco del Plan Nacional de Desarrollo". Es
la condición del Art. 293 de la Constitución. -/
def presupuestoDeGadConforme (sujetoASuPlan enElMarcoDelPlanNacional : Bool) : Bool :=
  enElMarcoDelPlanNacional && sujetoASuPlan

theorem presupuesto_de_gad_conforme_293 (p m : Bool) :
    presupuestoDeGadConforme p m = presupuestoAjustadoAPlan p m := by
  cases p <;> cases m <;> rfl

/-- A quién se dirigen los lineamientos del Consejo Nacional. -/
inductive Destinatario where
  | gobiernoCentral
  | gobiernoAutonomo
  | otraEntidadPublica
  | sectorPrivado
  deriving Repr, DecidableEq

/-- Art. 40: los lineamientos "serán de cumplimiento obligatorio para el gobierno central, los
gobiernos autónomos descentralizados e indicativos para las demás entidades del sector público
y otros sectores." -/
def observanciaDeLineamientos : Destinatario → Observancia
  | .gobiernoCentral | .gobiernoAutonomo => .obligatoria
  | .otraEntidadPublica | .sectorPrivado => .indicativa

/-- El plan obliga a más entidades que los lineamientos: una entidad pública que no es del
gobierno central ni de un GAD debe cumplir el plan, y los lineamientos solo la orientan. -/
theorem plan_obliga_mas_que_lineamientos :
    observanciaArt34 true = .obligatoria ∧
      observanciaDeLineamientos .otraEntidadPublica = .indicativa := ⟨rfl, rfl⟩

/-! ## Arts. 37 a 40.2 y 51: período, aprobación y seguimiento -/

/-- Art. 37: el plan se formula "para un período de cuatro años, en coherencia y correspondencia
con el programa de gobierno de la Presidenta o Presidente electo". -/
def aniosDelPlanNacional : Nat := 4

/-- Dura lo mismo que la programación cuatrianual del Art. 294 de la Constitución. -/
theorem plan_y_programacion_coinciden : aniosDelPlanNacional = aniosProgramacion := rfl

/-- Art. 38: "Si el Plan Nacional de Desarrollo con su Estrategia Territorial Nacional no es
aprobado por el Consejo Nacional de Planificación, hasta noventa días después de iniciada la
gestión de la Presidenta o Presidente de la República, entrará en vigencia por mandato de esta
Ley." El plan rige desde el mismo día noventa (I-1704). -/
def planVigente (aprobadoPorElConsejo : Bool) (diasDeGestion : Nat) : Bool :=
  aprobadoPorElConsejo || decide (90 ≤ diasDeGestion)

/-- Art. 38: "Mientras no sea aprobado el Plan Nacional de Desarrollo con su Estrategia
Territorial Nacional, no se podrá presentar la programación presupuestaria cuatrianual ni la
proforma presupuestaria." El plan que entra en vigencia por mandato de la ley cuenta como
aprobado para este efecto. -/
def puedePresentarProforma (aprobadoPorElConsejo : Bool) (diasDeGestion : Nat) : Bool :=
  planVigente aprobadoPorElConsejo diasDeGestion

/-- Aunque el Consejo nunca apruebe el plan, la proforma puede presentarse el último día que da
el Art. 295 de la Constitución. -/
theorem proforma_siempre_a_tiempo (a : Bool) :
    puedePresentarProforma a diasParaPresentarPrimerAnio = true := by
  cases a <;> decide

/-- Un día antes, sin aprobación, no. -/
example : puedePresentarProforma false 89 = false := by decide
example : puedePresentarProforma true 20 = true := by decide

/-- Art. 39: las modificaciones al plan se ponen a consideración del Consejo, "que será conocida y
aprobada en un plazo no mayor de diez días." -/
def modificacionDelPlanEnPlazo (diasDesdeLaPropuesta : Nat) : Bool :=
  decide (diasDesdeLaPropuesta ≤ 10)

example : modificacionDelPlanEnPlazo 10 = true := by decide
example : modificacionDelPlanEnPlazo 11 = false := by decide

/-- Art. 40.2: los planes sectoriales "contendrán, al menos, un diagnóstico del sector, la
propuesta, el modelo de gestión, la planificación de los servicios públicos y el presupuesto
respectivo del plan." -/
structure PlanSectorial where
  diagnostico : Bool
  propuesta : Bool
  modeloDeGestion : Bool
  planificacionDeServicios : Bool
  presupuesto : Bool
  deriving Repr, DecidableEq

def PlanSectorial.completo (p : PlanSectorial) : Bool :=
  p.diagnostico && p.propuesta && p.modeloDeGestion && p.planificacionDeServicios &&
    p.presupuesto

/-- Art. 40.2: "Para la actualización de los planes sectoriales del Ejecutivo con incidencia en
el territorio se requerirá el informe favorable de El Ente rector de la planificación
nacional". -/
def puedeActualizarse (p : PlanSectorial) (informeFavorable : Bool) : Bool :=
  p.completo && informeFavorable

theorem sin_informe_no_se_actualiza (p : PlanSectorial) :
    puedeActualizarse p false = false := by simp [puedeActualizarse]

example : puedeActualizarse ⟨true, true, true, true, false⟩ true = false := by decide

/-- Art. 51: los GAD "reportarán anualmente al Ente rector de la planificación nacional el
cumplimiento de las metas propuestas en sus respectivos planes." Meses desde el reporte
anterior. -/
def reporteDeMetasAlDia (mesesDesdeElUltimo : Nat) : Bool := decide (mesesDesdeElUltimo ≤ 12)

example : reporteDeMetasAlDia 12 = true := by decide
example : reporteDeMetasAlDia 13 = false := by decide

end LeyesEcuador.Coplafip
