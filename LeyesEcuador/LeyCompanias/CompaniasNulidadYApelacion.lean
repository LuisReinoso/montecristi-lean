import LeyesEcuador.LeyCompanias.CompaniasAdministracionYControl
import LeyesEcuador.LeyCompanias.CompaniasImpugnacionYJuntas

/-!
# Voto prohibido, nulidad, apelación y opresión (Ley de Compañías, Arts. 243, 244, 246, 247, 249, 249.1, 249.2 y 249.3)

Autor: Daniel Sánchez

Quién no puede votar en la junta de la anónima y cómo se cuenta entonces la mayoría, quién la
preside, el plazo del acta, las causas de nulidad de sus resoluciones, la apelación, la acción
de opresión de los minoritarios y el procurador común.

El capital y los votos van en enteros, el dinero en centavos y los plazos ya contados (I-1227).
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Quién no vota (Art. 243) -/

/-- Asuntos que trata la junta general. -/
inductive AsuntoDeJunta where
  | estadosFinancierosDeModificacionEstructural
  | remocionDelAdministrador
  | accionSocialContraElAdministrador
  | responsabilidadDelAdministrador
  | operacionConInteresOpuesto
  | otro
  deriving Repr, DecidableEq

/-- Art. 243: administradores y miembros de los órganos de administración y fiscalización no pueden
votar "En la aprobación de los estados financieros y balances requeridos para las modificaciones
estructurales de las compañías, así como en las mociones formuladas para su remoción o para
promover una acción social de responsabilidad en su contra", ni en "las deliberaciones respecto a
su responsabilidad", ni "En las operaciones en las que tengan intereses opuestos a los de la
compañía." -/
def asuntoConVotoProhibido : AsuntoDeJunta → Bool
  | .otro => false
  | _ => true

/-- Voto de un accionista presente en la junta. -/
structure VotoEnJunta where
  capitalPagado : Nat
  /-- Integra o integró en el período la administración o la fiscalización. -/
  administra : Bool
  aFavor : Bool
  deriving Repr, DecidableEq

/-- Art. 243: la prohibición "no se aplicará a los casos en que, al tiempo de la votación, la compañía
tuviere un solo accionista, ni en los casos en que todos los accionistas de ella fueren también
miembros de los órganos de administración, de fiscalización o administradores."
`accionistas` dice de cada accionista de la compañía, presente o no, si administra. -/
def prohibicionDeVotoRige (asunto : AsuntoDeJunta) (accionistas : List Bool) : Bool :=
  asuntoConVotoProhibido asunto && decide (1 < accionistas.length) && !accionistas.all id

/-- Art. 243: "los accionistas que no tuvieren prohibición de votar constituirán el cien por ciento del
capital pagado concurrente a la reunión, por lo que cualquier voto proferido por un accionista
incurso en la prohibición prevista en este artículo no será computado." -/
def votosHabilitados (rige : Bool) (votos : List VotoEnJunta) : List VotoEnJunta :=
  if rige then votos.filter (!·.administra) else votos

def capitalAFavorEnJunta (votos : List VotoEnJunta) : Nat :=
  ((votos.filter (·.aFavor)).map (·.capitalPagado)).sum

def capitalEnContraEnJunta (votos : List VotoEnJunta) : Nat :=
  ((votos.filter (!·.aFavor)).map (·.capitalPagado)).sum

def mocionAprobada (votos : List VotoEnJunta) : Bool :=
  resolucionAprobada (capitalAFavorEnJunta votos) (capitalEnContraEnJunta votos)

/-- Art. 243: si vota quien no debe, la resolución "adolecerá de nulidad, salvo que incluso sin el voto de
ese accionista igual se hubiere obtenido el mismo resultado." Es nula si el resultado cambia al
quitar los votos prohibidos. -/
def nulaPorVotoProhibido (rige : Bool) (votos : List VotoEnJunta) : Bool :=
  mocionAprobada votos != mocionAprobada (votosHabilitados rige votos)

/-- El administrador con el 60 % no puede salvarse de su propia remoción. -/
example : nulaPorVotoProhibido (prohibicionDeVotoRige .remocionDelAdministrador [true, false])
    [⟨60, true, false⟩, ⟨40, false, true⟩] = true := by decide
/-- Si el resultado es el mismo sin su voto, no hay nulidad. -/
example : nulaPorVotoProhibido true
    [⟨30, true, false⟩, ⟨60, false, false⟩, ⟨10, false, true⟩] = false := by decide
/-- Si todos los accionistas administran, todos votan. -/
example : prohibicionDeVotoRige .remocionDelAdministrador [true, true] = false := by decide

/-- Donde la prohibición no rige, no hay nulidad por esta causa. -/
theorem sin_prohibicion_no_hay_nulidad (v : List VotoEnJunta) :
    nulaPorVotoProhibido false v = false := by
  simp [nulaPorVotoProhibido, votosHabilitados]

/-! ## Presidencia y acta (Arts. 244 y 246) -/

/-- Art. 244: preside "la persona designada por el estatuto social, sin perjuicio de que los accionistas,
por mayoría de votos de los presentes, designen un presidente ad-hoc para dirigir una sesión en
particular." Lo mismo vale para el secretario, que a falta de designación es el representante
legal. La mayoría es más de la mitad del capital presente (I-1235). Devuelve a quien ejerce. -/
def quienDirigeLaJunta (titular : Nat) (adHoc : Option Nat) (capitalAFavor capitalPresente : Nat) :
    Nat :=
  match adHoc with
  | some p => if mayoriaAbsoluta capitalAFavor capitalPresente then p else titular
  | none => titular

example : quienDirigeLaJunta 1 (some 2) 51 100 = 2 := by decide
example : quienDirigeLaJunta 1 (some 2) 50 100 = 1 := by decide

/-- Art. 246: "Las actas serán extendidas y firmadas a más tardar dentro de los quince días posteriores a
la reunión de la junta." -/
def actaATiempo (diasDesdeLaJunta : Nat) : Bool := decide (diasDesdeLaJunta ≤ 15)

example : actaATiempo 15 = true ∧ actaATiempo 16 = false := by decide

/-! ## Nulidad de las resoluciones (Art. 247) -/

/-- Los vicios que el Art. 247 toma en cuenta. -/
structure ViciosDeLaResolucion where
  fueraDeLaFinalidadSocial : Bool := false
  infringeLosArticulosDeLaJunta : Bool := false
  faltaElQuorum : Bool := false
  objetoIlicitoOImposible : Bool := false
  /-- Art. 247, numeral 5: "Cuando fueren incompatibles con la naturaleza de la compañía anónima". -/
  incompatibleConLaNaturalezaDeLaAnonima : Bool := false
  violaLaProteccionDeAcreedores : Bool := false
  comisariosNoConvocados : Bool := false
  otroMotivoLegal : Bool := false

/-- Cómo se convocó o reunió la junta, en lo que toca al numeral 6. -/
structure JuntaYComisarios where
  /-- El estatuto creó el cargo de comisario. -/
  estatutoCreaComisarios : Bool
  /-- Junta de los Arts. 212, 213 (inciso segundo), 238 o 238.1. -/
  juntaExceptuada : Bool

/-- Art. 247: "Las resoluciones de la junta general serán nulas" si se toman "con infracción de lo dispuesto
en los artículos 221, 233, 236, 237, 238, 240 y 243", si falta el quórum, si tienen "un objeto
ilícito, imposible o contrario a las buenas costumbres", y "Cuando se hubiere omitido la
convocatoria a los comisarios si es que, por disposición estatutaria, se hubiere acordado su
creación, excepto en los casos de los Arts. 212, 213, inciso segundo, 238 y 238.1". -/
def resolucionNula (v : ViciosDeLaResolucion) (j : JuntaYComisarios) : Bool :=
  v.fueraDeLaFinalidadSocial || v.infringeLosArticulosDeLaJunta || v.faltaElQuorum ||
    v.objetoIlicitoOImposible || v.incompatibleConLaNaturalezaDeLaAnonima || v.violaLaProteccionDeAcreedores ||
    (v.comisariosNoConvocados && j.estatutoCreaComisarios && !j.juntaExceptuada) ||
    v.otroMotivoLegal

/-- Sin comisarios en el estatuto, no convocarlos no anula nada. -/
example : resolucionNula { comisariosNoConvocados := true } ⟨false, false⟩ = false := by decide
example : resolucionNula { comisariosNoConvocados := true } ⟨true, false⟩ = true := by decide
/-- En la junta universal, tampoco. -/
example : resolucionNula { comisariosNoConvocados := true } ⟨true, true⟩ = false := by decide

/-! ## Apelación (Art. 249) -/

/-- Art. 249: la demanda se presenta "dentro del término de treinta días contado a partir de la fecha de la
clausura de la junta general", y quienes reclaman no deben haber asistido "o, concurriendo, hubieren
dado su voto en contra de la decisión"; tienen que señalar la norma o el perjuicio y demostrar que
son accionistas. "Los accionistas no podrán apelar de las resoluciones que establezcan la
responsabilidad de los administradores o comisarios." -/
structure Apelacion where
  diasHabiles : Nat
  concurrio : Bool
  votoEnContra : Bool
  senalaLaInfraccion : Bool
  demuestraSerAccionista : Bool
  resolucionSobreResponsabilidad : Bool

def apelacionAdmisible (a : Apelacion) : Bool :=
  decide (a.diasHabiles ≤ 30) && (!a.concurrio || a.votoEnContra) && a.senalaLaInfraccion &&
    a.demuestraSerAccionista && !a.resolucionSobreResponsabilidad

example : apelacionAdmisible ⟨30, true, true, true, true, false⟩ = true := by decide
example : apelacionAdmisible ⟨31, false, false, true, true, false⟩ = false := by decide

/-- Quien votó a favor no apela. -/
theorem quien_voto_a_favor_no_apela (a : Apelacion) (hc : a.concurrio = true)
    (hv : a.votoEnContra = false) : apelacionAdmisible a = false := by
  simp [apelacionAdmisible, hc, hv]

/-- Art. 249: "Si el administrador no presentare la acción solicitada en el plazo de un mes, cualquier
accionista podrá entablar, de manera derivada, la acción de repetición". Los Arts. 272, 272.1 y 272.8
repiten el mismo mes. -/
def accionistaPuedeAccionarPorLaCompania (administradorDemando : Bool) (mesesCompletos : Nat) :
    Bool :=
  !administradorDemando && decide (1 ≤ mesesCompletos)

example : accionistaPuedeAccionarPorLaCompania false 0 = false := by decide
example : accionistaPuedeAccionarPorLaCompania false 1 = true := by decide

/-- Art. 249: por una demanda abusiva, "una multa que podrá ascender hasta el 5% del patrimonio de la
compañía. Si el patrimonio neto de la compañía es negativo, se podrá imponer una sanción pecuniaria de
hasta doce salarios básicos unificados del trabajador en general." Tope de la multa; `sbu` es el
salario básico en centavos. -/
def topeDeMultaPorDemandaAbusiva (patrimonioNeto : Int) (sbu : Nat) : Nat :=
  if patrimonioNeto < 0 then 12 * sbu else porcentaje 5 patrimonioNeto.toNat

example : topeDeMultaPorDemandaAbusiva 10000000 48200 = usd 5000 := by decide
/-- Con patrimonio negativo, en 2026 el tope es de US$ 5.784, el del Art. 457. -/
example : (Acuerdos.salarioBasico 2026).map (topeDeMultaPorDemandaAbusiva (-1)) = topeDeMulta 2026 := by
  decide

/-! ## Carga de la prueba (Art. 249.1) -/

/-- Lo que el juez mira antes de mover la carga de la prueba. -/
structure PedidoDeDesplazarLaCarga where
  parteEnDificultad : Bool
  contraparteMejorUbicada : Bool
  pedidoEnDemandaOContestacion : Bool
  /-- La ley ya puso esa carga sobre una parte en concreto. -/
  cargaFijadaPorLaLey : Bool

/-- Art. 249.1: el juez, "bajo solicitud de parte, podrá desplazar la carga de la prueba a la parte que tenga
más posibilidad de brindar tal evidencia". El pedido va "en el escrito de demanda o de contestación a la
misma" y es improcedente cuando "esta Ley ha impuesto la carga probatoria para demostrar o desvirtuar
un hecho sobre una parte procesal en concreto." -/
def cargaPuedeDesplazarse (p : PedidoDeDesplazarLaCarga) : Bool :=
  p.parteEnDificultad && p.contraparteMejorUbicada && p.pedidoEnDemandaOContestacion &&
    !p.cargaFijadaPorLaLey

example : cargaPuedeDesplazarse ⟨true, true, true, true⟩ = false := by decide

/-! ## Opresión de minoritarios (Art. 249.2) -/

/-- Art. 249.2: es minoritario "aquel que no detente el control sobre la compañía", y la acción "prescribirá
en el plazo de un año desde que se aprobó la resolución opresiva en la junta general de accionistas." -/
def accionDeOpresionProcede (controlaLaCompania : Bool) (aniosCompletos : Nat) : Bool :=
  !controlaLaCompania && decide (aniosCompletos < 1)

example : accionDeOpresionProcede false 0 = true ∧ accionDeOpresionProcede false 1 = false := by decide

/-- Art. 249.2: el juez puede suspender la resolución "siempre que dicha suspensión no paralice las
actividades de la compañía, existan motivos graves que justifiquen dicha suspensión y no mediaren
perjuicios a terceros", y "siempre que la resolución recurrida no se hubiere ejecutado al momento de la
recepción de la demanda." -/
def suspensionPorOpresionProcede (paralizaLaCompania motivosGraves perjudicaATerceros
    ejecutada : Bool) : Bool :=
  !paralizaLaCompania && motivosGraves && !perjudicaATerceros && !ejecutada

/-- El acuerdo que se impugna por el Art. 215 tiene el mismo año que la acción de opresión. -/
theorem opresion_como_impugnacion_ordinaria (a : Nat) :
    accionDeOpresionProcede false a = puedeImpugnar false true a := by
  simp [accionDeOpresionProcede, puedeImpugnar, legitimadoParaImpugnar, aniosParaImpugnar]

/-! ## Procurador común (Art. 249.3) -/

/-- Art. 249.3: "Si son dos o más los accionistas demandantes o demandados, siempre que pertenezcan a una misma
clase de acciones y sus derechos o pretensiones no sean diversos o contrapuestos, el juzgador
correspondiente dispondrá que los accionistas designen un procurador común". `clases` es la clase de
acciones de cada litigante. -/
def debenDesignarProcuradorComun (clases : List Nat) (pretensionesContrapuestas : Bool) : Bool :=
  decide (2 ≤ clases.length) && decide (clases.eraseDups.length = 1) && !pretensionesContrapuestas

example : debenDesignarProcuradorComun [1, 1, 1] false = true := by decide
example : debenDesignarProcuradorComun [1, 2] false = false := by decide
example : debenDesignarProcuradorComun [1] false = false := by decide

/-- Art. 249.3: "Si los accionistas no efectúan dicha designación en el término conferido para el efecto, el
juzgador designará, entre ellos, a la persona que actuará como procuradora". -/
def procuradorComun (designado : Option Nat) (elegidoPorElJuez : Nat) : Nat :=
  designado.getD elegidoPorElJuez

end LeyesEcuador.LeyCompanias
