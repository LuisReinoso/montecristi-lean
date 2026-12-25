import LeyesEcuador.LeyCompanias.CompaniasDeberesDelAdministrador

/-!
# Acciones de responsabilidad, gastos de defensa y exoneración (Ley de Compañías, Arts. 272, 272.1, 272.2, 272.8 a 272.12 y 272.14)

Autor: Daniel Sánchez

Quién demanda a los administradores por la compañía y cuándo puede hacerlo un accionista, la
prescripción, la multa por demandas abusivas, el reembolso de los gastos de defensa y los casos en que
el estatuto no puede exonerar al administrador.
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Acción social y acción derivada (Arts. 272, 272.1 y 272.2) -/

/-- Art. 272: la junta puede transigir, renunciar a la acción o ir a mediación "siempre que no se opusiere a ello ningún
accionista de la compañía." -/
def puedeTransigirse (oposiciones : List Bool) : Bool := !oposiciones.any id

/-- Art. 272: "El acuerdo de promover la acción, de transigir o de acudir a la mediación de un centro especializado, implica la
destitución de los respectivos administradores." -/
inductive AcuerdoSobreLaAccion where
  | promover
  | transigir
  | mediar
  | renunciar
  deriving Repr, DecidableEq

def destituyeAlAdministrador : AcuerdoSobreLaAccion → Bool
  | .renunciar => false
  | _ => true

/-- Art. 272: cualquier accionista entabla la acción social si la persona designada "no la presentare dentro del plazo de un
mes, contado desde la fecha en que la junta general acordó ejercer la acción correspondiente", o directamente "cuando se
fundamente en la infracción del deber de lealtad, sin necesidad de someter la decisión de la junta general." -/
def accionistaPuedeEjercerLaAccionSocial (infraccionDeLealtad juntaAcordoDemandar seDemando : Bool)
    (mesesDesdeElAcuerdo : Nat) : Bool :=
  infraccionDeLealtad ||
    (juntaAcordoDemandar && accionistaPuedeAccionarPorLaCompania seDemando mesesDesdeElAcuerdo)

example : accionistaPuedeEjercerLaAccionSocial false true false 0 = false := by decide
example : accionistaPuedeEjercerLaAccionSocial false true false 1 = true := by decide
example : accionistaPuedeEjercerLaAccionSocial true false false 0 = true := by decide

/-- Art. 272.1: contra un accionista con conflicto de interés, "Si el administrador de la compañía no entablare la acción
solicitada en el plazo de un mes, cualquier accionista podrá entablar, de manera derivada, la acción de
responsabilidad". La acción sigue "aún después que éste hubiere dejado de ostentar tal calidad", por los hechos de su
período. -/
def accionDerivadaContraAccionista (eraAccionistaAlOcurrir administradorDemando : Bool)
    (mesesDesdeLaSolicitud : Nat) : Bool :=
  eraAccionistaAlOcurrir && accionistaPuedeAccionarPorLaCompania administradorDemando mesesDesdeLaSolicitud

/-- Art. 272.2: las acciones sociales, individuales y derivadas "prescribirán a los cinco años a contar desde el día en que
hubiera podido ejercerse." -/
def accionDeResponsabilidadPrescrita (aniosDesdeQuePudoEjercerse : Nat) : Bool :=
  decide (5 ≤ aniosDesdeQuePudoEjercerse)

example : accionDeResponsabilidadPrescrita 4 = false ∧ accionDeResponsabilidadPrescrita 5 = true := by decide

/-- La remoción prescribe mucho antes: a los tres meses en la limitada (Art. 134). -/
example : accionDeRemocionPrescrita 3 = true ∧ accionDeResponsabilidadPrescrita 0 = false := by decide

/-! ## Administradores de hecho y ocultos (Art. 272.8) -/

/-- Art. 272.8: "La compañía quedará obligada frente a terceros de buena fe por todos los actos o contratos ejecutados o
celebrados por un administrador de hecho u oculto", salvo que "demuestra que el tercero conocía que el acto o contrato no
fue celebrado por un administrador legalmente designado o no podía ignorar dicha realidad". -/
def companiaObligadaPorAdministradorDeHecho (terceroConocia terceroNoPodiaIgnorar : Bool) : Bool :=
  !terceroConocia && !terceroNoPodiaIgnorar

/-- Art. 272.8: el accionista acciona "si el administrador de la compañía no hubiere entablado la acción en el plazo de un mes
contado a partir de la recepción de la solicitud del accionista." Solo hay administrador de hecho si lo declara una sentencia
"o, cuando correspondiere, mediante laudo arbitral." -/
def declaradoAdministradorDeHecho (sentencia laudo : Bool) : Bool := sentencia || laudo

/-! ## Costas y multas (Arts. 272.9 y 272.10) -/

/-- Art. 272.9: solo si el proceso fue iniciado "sin una justificación razonable, con el propósito de perseguir un fin ilegítimo
o de forma abusiva, maliciosa, temeraria o con deslealtad", el juez puede imponer "una multa que podrá ascender hasta el 5%
del patrimonio de la compañía." Es la multa del Art. 249. -/
def multaPorProcesoAbusivoValida (fueAbusivo : Bool) (multa : Nat) (patrimonioNeto : Int) (sbu : Nat) :
    Bool :=
  decide (multa ≤ if fueAbusivo then topeDeMultaPorDemandaAbusiva patrimonioNeto sbu else 0)

example : multaPorProcesoAbusivoValida true (usd 5000) 10000000 (usd 482) = true := by decide
example : multaPorProcesoAbusivoValida true (usd 5001) 10000000 (usd 482) = false := by decide
example : multaPorProcesoAbusivoValida false 1 10000000 (usd 482) = false := by decide

/-- Art. 272.10: "el demandante contará con quince días para efectuar el pago correspondiente." Si no paga y lo hace la compañía,
ella "podrá deducir las sumas pagadas de las utilidades o cualquier otra suma que le debiere al accionista." Devuelve
`(lo que recibe el accionista, lo que aún debe a la compañía)`. -/
def cobroDelReembolsoContraUtilidades (pagadoPorLaCompania utilidadesDelAccionista : Nat) : Nat × Nat :=
  (utilidadesDelAccionista - pagadoPorLaCompania, pagadoPorLaCompania - utilidadesDelAccionista)

def reembolsoEnMora (diasDesdeLaOrden : Nat) : Bool := decide (15 < diasDesdeLaOrden)

example : cobroDelReembolsoContraUtilidades (usd 300) (usd 1000) = (usd 700, 0) := by decide
example : cobroDelReembolsoContraUtilidades (usd 1000) (usd 300) = (0, usd 700) := by decide

/-- La deducción no crea ni pierde dinero. -/
theorem deduccion_conserva (p u : Nat) :
    (cobroDelReembolsoContraUtilidades p u).1 + p = (cobroDelReembolsoContraUtilidades p u).2 + u := by
  simp only [cobroDelReembolsoContraUtilidades]
  omega

/-! ## Seguro y reembolso de la defensa (Arts. 272.11 y 272.12) -/

/-- Art. 272.11: la póliza para los administradores la aprueba la junta sin que ellos voten; "La contratación de una póliza en
beneficio de los accionistas requerirá de la aprobación de la totalidad del capital social." Para que la compañía cubra los
gastos sin póliza "se requerirá la misma aprobación prevista en el literal h) del artículo 261 de esta Ley". -/
inductive CoberturaDeDefensa where
  | polizaParaAdministradores
  | polizaParaAccionistas
  | gastosSinPoliza
  deriving Repr, DecidableEq

/-- `aFavor` y `enContra` son capital habilitado presente; `capitalSocial` es el total. -/
def coberturaAprobada (c : CoberturaDeDefensa) (aFavor enContra capitalSocial : Nat) : Bool :=
  match c with
  | .polizaParaAdministradores => resolucionAprobada aFavor enContra
  | .polizaParaAccionistas => pactoEstatutarioUnanime aFavor capitalSocial
  | .gastosSinPoliza => autorizadaPorLaJunta aFavor (aFavor + enContra)

example : coberturaAprobada .polizaParaAdministradores 60 40 100 = true ∧
    coberturaAprobada .gastosSinPoliza 60 40 100 = false ∧
    coberturaAprobada .polizaParaAccionistas 99 0 100 = false := by decide

/-- Art. 272.12: si prospera alguna pretensión contra el demandado, "se deducirá porcentualmente del valor reembolsado el monto
que corresponda a la pretensión en la que no hubiere resultado victorioso." El modelo reparte el gasto según el monto de
las pretensiones (I-1238). La compañía no paga nada si el demandado actuó "de manera dolosa o de mala fe" o recibió un
beneficio indebido. Si no perdió ninguna pretensión se reembolsa todo, aunque las pretensiones no tengan monto; una pretensión
perdida sin monto queda fuera de la función. -/
def reembolsoDeDefensa (gastos montoGanado montoPerdido : Nat) (doloOBeneficioIndebido : Bool) : Nat :=
  if doloOBeneficioIndebido then 0 else if montoPerdido = 0 then gastos
  else gastos * montoGanado / (montoGanado + montoPerdido)

example : reembolsoDeDefensa (usd 1000) (usd 75) (usd 25) false = usd 750 := by decide
example : reembolsoDeDefensa (usd 1000) (usd 75) (usd 25) true = 0 := by decide
example : reembolsoDeDefensa (usd 1000) 0 0 false = usd 1000 := by decide

/-- Nunca se reembolsa más de lo gastado. -/
theorem reembolso_no_excede (g a b : Nat) (d : Bool) : reembolsoDeDefensa g a b d ≤ g := by
  cases d
  · simp only [reembolsoDeDefensa, Bool.false_eq_true, ↓reduceIte]
    split
    · exact Nat.le_refl _
    · exact Nat.div_le_of_le_mul (by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right g (Nat.le_add_right a b))
  · simp [reembolsoDeDefensa]

/-! ## Exoneración estatutaria (Art. 272.14) -/

/-- Conductas del administrador que el Art. 272.14 no deja exonerar. -/
structure ConductaDelAdministrador where
  beneficioIndebido : Bool := false
  dolo : Bool := false
  faltaALaLealtad : Bool := false
  repartoIlegalDeUtilidades : Bool := false
  delitoRelacionadoConElCargo : Bool := false

/-- Art. 272.14: puede pactarse en "cualquier compañía cuyos valores no estén inscritos en el Catastro Público de Mercado de
Valores", salvo las que hagan "operaciones financieras, de mercado de valores o de seguros." La exoneración no procede "Si el
administrador hubiere infringido el deber de lealtad" ni en las otras cuatro conductas. -/
def exoneracionProcede (pactada valoresInscritos actividadFinanciera : Bool)
    (c : ConductaDelAdministrador) : Bool :=
  pactada && !valoresInscritos && !actividadFinanciera && !c.beneficioIndebido && !c.dolo &&
    !c.faltaALaLealtad && !c.repartoIlegalDeUtilidades && !c.delitoRelacionadoConElCargo

/-- Art. 272.14: "Alternativamente, podrá pactarse un límite cuantitativo respecto de la misma responsabilidad." Lo que paga el
administrador: nada si el pacto es total (`none`), hasta el límite si lo hay, y todo si la exoneración no procede. -/
def responsabilidadConPacto (danio : Nat) (procede : Bool) (limite : Option Nat) : Nat :=
  if procede then min danio (limite.getD 0) else danio

example : responsabilidadConPacto (usd 900) (exoneracionProcede true false false {}) (some (usd 500)) =
    usd 500 := by decide
example : responsabilidadConPacto (usd 900) (exoneracionProcede true false false { dolo := true })
    (some (usd 500)) = usd 900 := by decide

/-- El pacto nunca agrava la responsabilidad. -/
theorem pacto_no_agrava (d : Nat) (p : Bool) (l : Option Nat) : responsabilidadConPacto d p l ≤ d := by
  cases p <;> simp [responsabilidadConPacto, Nat.min_le_left]

end LeyesEcuador.LeyCompanias
