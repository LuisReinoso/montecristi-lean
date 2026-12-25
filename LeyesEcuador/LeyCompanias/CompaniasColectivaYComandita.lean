import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.LeyCompanias.CompaniasSociosYCapital

/-!
# Compañías en nombre colectivo y en comandita simple (Ley de Compañías, Arts. 39, 44, 46, 47, 48, 50, 51, 53, 54, 56, 63, 65, 66, 72, 73, 74, 77, 79, 83, 86, 87, 88, 89 y 90)

Autor: Daniel Sánchez

Quién administra, cómo se vota, qué pasa con el socio que compite con la
compañía, hasta dónde responde cada clase de socio y los plazos del cambio de
razón social.

En la colectiva las resoluciones se votan por aportes, pero la ley cuenta
cabezas cuando pide la mayoría "de los socios" (I-1228). Los términos van en
días hábiles y los plazos en días de calendario (I-1227).
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Publicación del extracto (Art. 39) -/

/-- Art. 39: la publicación del extracto se pide al juez "dentro del término de
quince días, contados a partir de la fecha de celebración de la escritura
pública, por los socios que tengan la administración o por el notario, si fuere
autorizado para ello." Días hábiles. -/
def extractoPedidoATiempo (diasHabilesDesdeLaEscritura : Nat) : Bool :=
  decide (diasHabilesDesdeLaEscritura ≤ 15)

/-- Art. 39: si no lo hacen, lo puede pedir cualquier socio, "en cuyo caso las
expensas de la publicación, así como todos los gastos y costas, serán de cuenta
de los administradores." -/
def gastosACargoDeLosAdministradores (diasHabiles : Nat) (loPidioOtroSocio : Bool) : Bool :=
  loPidioOtroSocio && !extractoPedidoATiempo diasHabiles

example : gastosACargoDeLosAdministradores 15 true = false := by decide
example : gastosACargoDeLosAdministradores 16 true = true := by decide

/-! ## Quién administra (Arts. 44, 46, 47, 48 y 65) -/

/-- Art. 44: "A falta de disposición especial en el contrato se entiende que todos
los socios tienen la facultad de administrar la compañía y firmar por ella. Si en
el acto constitutivo de la compañía solo alguno o algunos de los socios hubieren
sido autorizados para obrar, administrar y firmar por ella, solo la firma y los
actos de éstos, bajo la razón social, obligarán a la compañía." -/
def puedeFirmarPorLaColectiva (autorizados : List Nat) (socio : Nat) : Bool :=
  autorizados.isEmpty || autorizados.contains socio

/-- Sin designados firma cualquiera; con designados, solo ellos. -/
theorem sin_designados_firma_cualquiera (s : Nat) : puedeFirmarPorLaColectiva [] s = true := rfl

example : puedeFirmarPorLaColectiva [1, 2] 3 = false := by decide

/-- Art. 46: "Salvo estipulación en contrario, los administradores podrán gravar o
enajenar los bienes inmuebles de la compañía solo con el consentimiento de la
mayoría de los socios." Se cuentan socios, no aportes (I-1228). -/
def puedeEnajenarInmuebles (sociosQueConsienten socios : Nat) : Bool :=
  mayoriaAbsoluta sociosQueConsienten socios

/-- Art. 47: para delegar su cargo el administrador "necesitará, en todo caso, la
autorización de la mayoría de socios. La delegación deberá recaer en uno de
ellos." -/
def delegacionValida (sociosQueAutorizan socios : Nat) (elDelegadoEsSocio : Bool) : Bool :=
  mayoriaAbsoluta sociosQueAutorizan socios && elDelegadoEsSocio

example : puedeEnajenarInmuebles 2 4 = false := by decide
example : puedeEnajenarInmuebles 3 4 = true := by decide
example : delegacionValida 4 4 false = false := by decide

/-! ## Votación en la colectiva (Arts. 48, 50 y 51) -/

/-- Un voto en la colectiva: el aporte del socio y si está a favor. -/
structure VotoColectiva where
  aporte : Nat
  aFavor : Bool
  deriving Repr, DecidableEq

def aportesAFavor (vs : List VotoColectiva) : Nat :=
  ((vs.filter (·.aFavor)).map (·.aporte)).sum

def aportesTotales (vs : List VotoColectiva) : Nat := (vs.map (·.aporte)).sum

/-- Art. 50: "En las compañías en nombre colectivo las resoluciones se tomarán por
mayoría de votos, a menos que en el contrato social se hubiere adoptado el
sistema de unanimidad. Más si un solo socio representare el mayor aporte, se
requerirá el voto adicional de otro." Los votos se pesan por aporte y nunca
decide un socio solo, salvo que la compañía sea unipersonal (I-1228). -/
def resolucionDeColectiva (unanimidadPactada : Bool) (vs : List VotoColectiva) : Bool :=
  if unanimidadPactada then !vs.isEmpty && vs.all (·.aFavor)
  else
    mayoriaAbsoluta (aportesAFavor vs) (aportesTotales vs) &&
      (decide (2 ≤ (vs.filter (·.aFavor)).length) || decide (vs.length = 1))

/-- El socio con el 80 % del capital no decide solo; con un socio más, sí. -/
example : resolucionDeColectiva false [⟨80, true⟩, ⟨10, false⟩, ⟨10, false⟩] = false := by decide
example : resolucionDeColectiva false [⟨80, true⟩, ⟨10, true⟩, ⟨10, false⟩] = true := by decide

/-- Dos socios pequeños no vencen al que tiene la mayoría del capital. -/
example : resolucionDeColectiva false [⟨80, false⟩, ⟨10, true⟩, ⟨10, true⟩] = false := by decide

/-- Con dos o más socios, un solo voto a favor nunca aprueba. -/
theorem un_solo_voto_no_aprueba (vs : List VotoColectiva) (h2 : 2 ≤ vs.length)
    (h1 : (vs.filter (·.aFavor)).length ≤ 1) : resolucionDeColectiva false vs = false := by
  have ha : decide (2 ≤ (vs.filter (·.aFavor)).length) = false := by
    simp only [decide_eq_false_iff_not]; omega
  have hb : decide (vs.length = 1) = false := by
    simp only [decide_eq_false_iff_not]; omega
  simp only [resolucionDeColectiva, Bool.false_eq_true, ↓reduceIte, ha, hb, Bool.or_self,
    Bool.and_false]

/-- Art. 48: el nombramiento posterior de los administradores se hace "por acuerdo
entre los socios y, salvo pacto en contrario, por mayoría de votos." Es la regla
de votación del Art. 50. -/
def nombramientoEnColectiva (vs : List VotoColectiva) : Bool := resolucionDeColectiva false vs

/-- Art. 65, comandita simple: "Salvo pacto en contrario, la designación de
administradores se hará por mayoría de votos de los socios solidariamente
responsables y la designación solo podrá recaer en uno de éstos." Los
comanditarios no entran en la lista de votos. -/
def nombramientoEnComandita (votosDeLosSolidarios : List VotoColectiva)
    (elDesignadoEsSolidario : Bool) : Bool :=
  resolucionDeColectiva false votosDeLosSolidarios && elDesignadoEsSolidario

/-- Un comanditario nunca puede ser designado administrador. -/
theorem comanditario_no_administra (vs : List VotoColectiva) :
    nombramientoEnComandita vs false = false := by
  simp [nombramientoEnComandita]

/-- Art. 51: "El acuerdo de la mayoría obliga a la minoría solo cuando recae sobre
actos de simple administración o sobre disposiciones comprendidas dentro del
giro del negocio social. Si en las deliberaciones se enunciaren pareceres que no
tuvieren mayoría absoluta, los administradores se abstendrán de llevar a efecto
el acto o contrato proyectado." -/
def acuerdoObligaALaMinoria (vs : List VotoColectiva) (administracionOGiro : Bool) : Bool :=
  resolucionDeColectiva false vs && administracionOGiro

/-! ## Cuentas (Arts. 53 y 66) -/

/-- Art. 53: "Los administradores están obligados a rendir cuenta de la
administración por períodos semestrales, si no hubiere pacto en contrario, y
además en cualquier tiempo, por resolución de los socios." Meses desde la última
rendición. -/
def debeRendirCuentas (mesesDesdeLaUltima : Nat) (periodoPactado : Option Nat)
    (loPidenLosSocios : Bool) : Bool :=
  loPidenLosSocios || decide (periodoPactado.getD 6 ≤ mesesDesdeLaUltima)

example : debeRendirCuentas 5 none false = false := by decide
example : debeRendirCuentas 6 none false = true := by decide
example : debeRendirCuentas 6 (some 12) false = false := by decide

/-- Art. 66: en la comandita se comunica el balance a los socios "poniéndoles de
manifiesto, durante un plazo que no será inferior de treinta días contados desde
la fecha de la comunicación respectiva, los antecedentes y los documentos para
comprobarlo y juzgar de las operaciones." -/
def exhibicionDelBalanceSuficiente (dias : Nat) : Bool := decide (30 ≤ dias)

/-! ## El socio que compite (Arts. 54 y 56) -/

/-- Art. 54, letra b): el socio no puede hacer el mismo comercio que la compañía
sin consentimiento de los demás. "Se presume el consentimiento si, preexistiendo
ese interés al celebrarse el contrato, era conocido de los otros socios y no se
convino expresamente en que cesara". -/
structure InteresEnCompetencia where
  consentimientoExpreso : Bool
  preexistiaAlContrato : Bool
  conocidoPorLosSocios : Bool
  seConvinoQueCesara : Bool

def consentimientoDeLosSocios (i : InteresEnCompetencia) : Bool :=
  i.consentimientoExpreso ||
    (i.preexistiaAlContrato && i.conocidoPorLosSocios && !i.seConvinoQueCesara)

/-- Art. 54, letra b): sin consentimiento, "el beneficio será para la compañía y el
perjuicio para el socio". Resultado de la operación, `(compañía, socio)`. -/
def repartoDeLaOperacion (i : InteresEnCompetencia) (beneficio perjuicio : Nat) :
    (Nat × Nat) × (Nat × Nat) :=
  if consentimientoDeLosSocios i then ((0, 0), (beneficio, perjuicio))
  else ((beneficio, 0), (0, perjuicio))

/-- Quien compite sin permiso nunca se queda con el beneficio. -/
theorem sin_permiso_no_hay_beneficio (i : InteresEnCompetencia)
    (h : consentimientoDeLosSocios i = false) (b p : Nat) :
    repartoDeLaOperacion i b p = ((b, 0), (0, p)) := by
  simp [repartoDeLaOperacion, h]

example : consentimientoDeLosSocios ⟨false, true, true, false⟩ = true := rfl
example : consentimientoDeLosSocios ⟨false, true, true, true⟩ = false := rfl

/-- Art. 56: la compañía puede tomar la operación como propia o pedir los
perjuicios, pero "Este derecho se extingue por el transcurso de tres meses
contados desde el día en que la compañía tuvo noticia de la operación." Meses
completos. -/
def puedeTomarLaOperacion (i : InteresEnCompetencia) (mesesDesdeLaNoticia : Nat) : Bool :=
  !consentimientoDeLosSocios i && decide (mesesDesdeLaNoticia < 3)

example : puedeTomarLaOperacion ⟨false, false, false, false⟩ 2 = true := by decide
example : puedeTomarLaOperacion ⟨false, false, false, false⟩ 3 = false := by decide

/-! ## Responsabilidad (Arts. 72, 73, 74 y 83) -/

/-- Art. 74: los socios colectivos y comanditados "estarán sujetos a
responsabilidad solidaria e ilimitada por todos los actos que ejecutaren ellos o
cualquiera de ellos bajo la razón social, siempre que la persona que los
ejecutare estuviere autorizada para obrar por la compañía." Monto que puede
cobrarse a uno solo de ellos. -/
def respondeElSolidario (deuda : Nat) (ejecutorAutorizado : Bool) : Nat :=
  if ejecutorAutorizado then deuda else 0

/-- Art. 72: "Los socios comanditarios responden por los actos de la compañía
solamente con el capital que pusieron o debieron poner en ella." Art. 73: si
hacen gestión, intervención o administración, o amplían los poderes de los
comanditados, "los comanditarios quedarán obligados solidariamente por todas las
deudas de la compañía." Art. 59: "El comanditario que tolerare la inclusión de su
nombre en la razón social quedará solidaria e ilimitadamente responsable de las
obligaciones contraídas por la compañía." -/
def respondeElComanditario (deuda capitalPuestoODebido : Nat)
    (contravinoElArt73 toleraSuNombreEnLaRazonSocial : Bool) : Nat :=
  if contravinoElArt73 || toleraSuNombreEnLaRazonSocial then deuda else min deuda capitalPuestoODebido

/-- El comanditario que no interviene ni tolera su nombre en la razón social nunca
pierde más que su capital. -/
theorem comanditario_limitado (d c : Nat) : respondeElComanditario d c false false ≤ c := by
  simp only [respondeElComanditario, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact Nat.min_le_right _ _

/-- El que interviene responde como el comanditado. -/
theorem comanditario_que_interviene (d c : Nat) (t : Bool) :
    respondeElComanditario d c true t = respondeElSolidario d true := rfl

example : respondeElComanditario (usd 50000) (usd 10000) false false = usd 10000 := by decide

/-- Art. 83: "El socio excluido queda sujeto a las pérdidas hasta el día de la
exclusión." Y "También queda obligado a terceros por las obligaciones que la
compañía contraiga hasta el día en que el acto o la sentencia de exclusión sea
registrada." Las fechas van como día. -/
def excluidoSoportaLaPerdida (diaDeLaPerdida diaDeLaExclusion : Nat) : Bool :=
  decide (diaDeLaPerdida ≤ diaDeLaExclusion)

def excluidoRespondeATerceros (diaDeLaObligacion diaDelRegistro : Nat) : Bool :=
  decide (diaDeLaObligacion ≤ diaDelRegistro)

/-- Como el registro es posterior a la exclusión, quien soporta una pérdida
responde también a terceros por lo contraído ese día. -/
theorem excluido_responde_mas_tiempo (d e r : Nat) (her : e ≤ r)
    (h : excluidoSoportaLaPerdida d e = true) : excluidoRespondeATerceros d r = true := by
  simp only [excluidoSoportaLaPerdida, excluidoRespondeATerceros, decide_eq_true_eq] at *
  omega

/-! ## Utilidades (Art. 77) -/

/-- Art. 77: "En estas compañías se prohíbe el reparto de utilidades a los socios, a
menos que sean líquidas y realizadas." Y "si ocurriere disminución del capital
social, éste debe reintegrarse con las utilidades sucesivas, antes de que se
hagan ulteriores pagos." -/
def utilidadRepartibleEnPersonas (utilidadLiquidaYRealizada capitalSocial capitalActual : Nat) :
    Nat :=
  utilidadLiquidaYRealizada - (capitalSocial - capitalActual)

/-- Mientras la utilidad no reponga el capital, no se reparte nada. -/
theorem primero_se_repone_el_capital (u c a : Nat) (h : u ≤ c - a) :
    utilidadRepartibleEnPersonas u c a = 0 := by
  simp only [utilidadRepartibleEnPersonas]
  omega

example : utilidadRepartibleEnPersonas (usd 500) (usd 1000) (usd 800) = usd 300 := by decide

/-- Art. 77: los dividendos pagados a los comanditarios "no estarán sujetas a
repetición si de los balances sociales hechos de buena fe, según los cuales se
acordó el pago, resultaren beneficios suficientes para efectuarlos." -/
def dividendoSujetoARepeticion (balanceDeBuenaFe : Bool) (beneficioSegunBalance pagado : Nat) :
    Bool :=
  !(balanceDeBuenaFe && decide (pagado ≤ beneficioSegunBalance))

/-! ## Cesión y reforma del contrato (Arts. 63 y 79) -/

/-- Art. 63: "El socio comanditario no podrá ceder ni traspasar a otras personas sus
derechos en la compañía ni sus aportaciones, sin el consentimiento de los demás".
Hacen falta todos los demás socios. -/
def comanditarioPuedeCeder (consienten socios : Nat) : Bool := decide (socios ≤ consienten + 1)

example : comanditarioPuedeCeder 3 4 = true := by decide
example : comanditarioPuedeCeder 2 4 = false := by decide

/-- Art. 79: "El contrato social no podrá modificarse sino con el consentimiento
unánime de los socios, a menos que se hubiere pactado que para la modificación
baste el acuerdo de una mayoría". `mayoriaPactada` es el número de socios que
fijó el pacto. -/
def reformaDelContratoValida (consienten socios : Nat) (mayoriaPactada : Option Nat) : Bool :=
  decide (mayoriaPactada.getD socios ≤ consienten)

/-- Art. 79: "los socios no conformes con la modificación podrán separarse dentro de
los treinta días posteriores a la resolución". -/
def disconformePuedeSepararse (diasDesdeLaResolucion : Nat) : Bool :=
  decide (diasDesdeLaResolucion ≤ 30)

example : reformaDelContratoValida 4 5 none = false := by decide
example : reformaDelContratoValida 3 5 (some 3) = true := by decide

/-! ## Cambio de razón social (Arts. 86 a 90) -/

/-- Art. 86: el extracto se publica "durante tres días seguidos en uno de los
periódicos de mayor circulación en el lugar." Los días son las fechas de las
publicaciones, en orden. -/
def publicacionCompleta (dias : List Nat) : Bool :=
  match dias with
  | [a, b, c] => decide (b = a + 1) && decide (c = b + 1)
  | _ => false

example : publicacionCompleta [10, 11, 12] = true := by decide
example : publicacionCompleta [10, 11, 13] = false := by decide

/-- Art. 87: los acreedores se oponen "dentro de seis días, contados desde la última
publicación del extracto". Y "La oposición presentada fuera de término no será
admitida." -/
def oposicionAdmisible (diasHabilesDesdeLaUltimaPublicacion : Nat) : Bool :=
  decide (diasHabilesDesdeLaUltimaPublicacion ≤ 6)

/-- Art. 88: el administrador contesta "en el término de dos días improrrogables" y,
si hay hechos que probar, "se recibirá la causa a prueba por el término
perentorio de cuatro días". Art. 90: esos términos "no podrán ser suspendidos ni
prorrogados por el juez ni por las partes." Días hábiles hasta la resolución,
desde el traslado. -/
def terminoDeLaOposicion (hayHechosQueProbar : Bool) : Nat :=
  2 + (if hayHechosQueProbar then 4 else 0)

example : terminoDeLaOposicion true = 6 := rfl

/-- Art. 89: "Si no se hubiere presentado solicitud alguna de oposición, el juez
ordenará la inscripción vencido el término fijado en el Art. 87." -/
def juezOrdenaLaInscripcion (diasHabilesDesdeLaUltimaPublicacion : Nat)
    (hayOposicionATiempo : Bool) : Bool :=
  !hayOposicionATiempo && !oposicionAdmisible diasHabilesDesdeLaUltimaPublicacion

/-- El juez no puede ordenar la inscripción mientras alguien pueda oponerse. -/
theorem no_se_inscribe_con_termino_abierto (d : Nat) (o : Bool)
    (h : oposicionAdmisible d = true) : juezOrdenaLaInscripcion d o = false := by
  simp [juezOrdenaLaInscripcion, h]

example : juezOrdenaLaInscripcion 6 false = false := by decide
example : juezOrdenaLaInscripcion 7 false = true := by decide

end LeyesEcuador.LeyCompanias
