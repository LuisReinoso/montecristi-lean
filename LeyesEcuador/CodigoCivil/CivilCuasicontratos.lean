import LeyesEcuador.CodigoCivil.CivilSociedad
import LeyesEcuador.CodigoCivil.CivilCondiciones

/-!
# Gestión, pago de lo no debido, comunidad, delitos y cuasidelitos (Código Civil, Arts. 2191 a 2237)

Autor: Daniel Sánchez

> Las acciones que concede este Título por daño o dolo prescriben en cuatro
> años, contados desde la perpetración del acto.

Los montos están en centavos y se redondean hacia abajo (I-01). Los cuatro años del Art. 2235
se cuentan en meses completos (I-1505).

Lean prueba que los frutos y la cuota del insolvente en la comunidad se reparten
como en la sociedad (Arts. 2205, 2210 y 2211), que quien aprovecha el dolo ajeno
responde como el aprovechado del Art. 1474 (Art. 2216) y que el reembolso del
gerente nunca pasa de la utilidad que existe (Arts. 2191 y 2192).
-/

namespace LeyesEcuador.CodigoCivil.Cuasicontratos

open LeyesEcuador.CodigoCivil

/-! ## Arts. 2191 y 2192: gestión sin mandato -/

/-- Art. 2192: "tiene derecho para ser reembolsado hasta el valor de la utilidad
efectiva que hubiere resultado a dicha persona y que existiere al tiempo de la
demanda." Art. 2191: el que gestionó contra la prohibición del interesado "no
tiene acción contra él, sino en cuanto esa gestión le hubiere sido efectivamente
útil, y existiere la utilidad al tiempo de la demanda." -/
def reembolsoAlGerente (gastado utilidadExistente : Nat) : Nat := min gastado utilidadExistente

theorem hasta_la_utilidad (g u : Nat) : reembolsoAlGerente g u ≤ u := Nat.min_le_right g u

/-! ## Art. 2200: pago de lo no debido -/

/-- Art. 2200: "El que ha recibido dinero o cosa fungible que no se le debía,
está obligado a la restitución de otro tanto del mismo género y calidad. Si ha
recibido de mala fe, debe también los intereses corrientes." -/
def restitucionDeLoNoDebido (recibido tasaCorriente anios : Nat) (malaFe : Bool) : Nat :=
  recibido + if malaFe then interesSimple recibido tasaCorriente anios else 0

example : restitucionDeLoNoDebido (usd 1000) 1000 1 true = usd 1100 := by decide

/-! ## Arts. 2205, 2207, 2210 y 2211: comunidad -/

/-- Art. 2207: deuda contraída colectivamente "sin expresión de cuotas, todos
ellos, no habiendo estipulado solidaridad, están obligados para con el acreedor,
por partes iguales". -/
def parteFrenteAlAcreedor (deuda comuneros : Nat) : Nat := deuda / comuneros

/-- Art. 2210: "Los frutos de la cosa común deben dividirse entre los comuneros, a
prorrata de sus cuotas." Art. 2205: el derecho de cada comunero "es el mismo que
el de los socios en el haber social." -/
def frutosDelComunero (frutos cuota sumaDeCuotas : Nat) : Nat := frutos * cuota / sumaDeCuotas

theorem frutos_como_en_la_sociedad (f c s : Nat) :
    frutosDelComunero f c s = Sociedad.parteDelSocio f c s := rfl

/-- Art. 2211: "En las prestaciones a que están obligados entre sí los comuneros,
la cuota del insolvente gravará a los otros." -/
def prestacionDelComunero (monto cuota cuotasSolventes : Nat) : Nat :=
  monto * cuota / cuotasSolventes

theorem insolvente_como_en_la_sociedad (m c s : Nat) :
    prestacionDelComunero m c s = Sociedad.cuotaDeLaDeudaSocial m c s := rfl

/-! ## Arts. 2216, 2219, 2223, 2228 y 2230: responsabilidad -/

/-- Art. 2216: "El que recibe provecho del dolo ajeno, sin ser cómplice en él,
sólo está obligado hasta lo que valga el provecho." -/
def respondeQuienAprovecha (danio provecho : Nat) : Nat := min danio provecho

theorem como_el_aprovechado_del_art_1474 (d p : Nat) :
    respondeQuienAprovecha d p = Condiciones.respondeDelDolo d p false := rfl

/-- Capacidad de delito o cuasidelito. -/
inductive Capacidad where
  | incapaz
  /-- Queda al juez decidir si obró con discernimiento. -/
  | aJuicioDelJuez
  | capaz
  deriving DecidableEq, Repr

/-- Art. 2219: "No son capaces de delito o cuasidelito los menores de siete años,
ni las personas con trastornos mentales "persona con demencia"". "Queda a la
prudencia del juez determinar si el menor de diez y seis años ha cometido el
delito o cuasidelito sin discernimiento". -/
def capacidadDeDelito (edad : Nat) (demencia : Bool) : Capacidad :=
  if demencia || edad < 7 then .incapaz else if edad < 16 then .aJuicioDelJuez else .capaz

example : capacidadDeDelito 6 false = .incapaz ∧ capacidadDeDelito 15 false = .aJuicioDelJuez ∧
    capacidadDeDelito 16 false = .capaz := by decide

/-- Art. 2223: "Si el edificio perteneciere a dos o más personas proindiviso, se
dividirá entre ellas la indemnización, a prorrata de su cuota de dominio." -/
def parteDelCondueño (indemnizacion cuota sumaDeCuotas : Nat) : Nat :=
  indemnizacion * cuota / sumaDeCuotas

/-- Art. 2228: el daño por cosa que cae "es imputable a todas las personas que
habitan esa parte del edificio, y la indemnización se dividirá entre todas
ellas; a menos que se pruebe que el hecho se debe a la culpa o mala intención de
alguna persona exclusivamente". Parte de cada habitante. -/
def parteDeCadaHabitante (indemnizacion habitantes : Nat) (culpableIdentificado : Bool) : Nat :=
  if culpableIdentificado then 0 else indemnizacion / habitantes

/-- Art. 2230: "La apreciación del daño está sujeta a reducción, si el que lo ha
sufrido se expuso a él imprudentemente." La reducción la fija el juez (dato). -/
def danioApreciado (danio reduccion : Nat) (seExpusoImprudentemente : Bool) : Nat :=
  if seExpusoImprudentemente then danio - reduccion else danio

/-! ## Arts. 2233 y 2235: acciones -/

/-- Art. 2233: "La acción por daño moral corresponde exclusivamente a la víctima o a su
representante legal." En caso de imposibilidad física de la víctima la ejercen "su
representante legal, cónyuge o parientes hasta el segundo grado de consanguinidad." La
acción de los herederos cuando la víctima muere no está en el modelo. -/
def puedeDemandarDanioMoral (esVictimaORepresentante imposibilidadFisica esConyuge : Bool)
    (grado : Option Nat) : Bool :=
  esVictimaORepresentante || (imposibilidadFisica && (esConyuge ||
    match grado with
    | none => false
    | some g => decide (1 ≤ g ∧ g ≤ 2)))

/-- El cónyuge no demanda por una víctima que puede hacerlo. -/
example : puedeDemandarDanioMoral false false true none = false ∧
    puedeDemandarDanioMoral false true true none = true := by decide

/-- Art. 2235: prescripción en cuatro años desde la perpetración del acto. -/
def accionPorDanioPrescrita (mesesDesdeElActo : Nat) : Bool := decide (48 ≤ mesesDesdeElActo)

end LeyesEcuador.CodigoCivil.Cuasicontratos
