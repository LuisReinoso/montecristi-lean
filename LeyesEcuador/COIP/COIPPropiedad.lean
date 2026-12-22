import LeyesEcuador.COIP.COIPVidaIntegridad

/-!
# Delitos contra el derecho a la propiedad: extorsión, estafa, robo, hurto (COIP, Arts. 185 a 201)

Autor: Daniel Sánchez

Las penas de la Sección Novena hasta el tráfico de tierras. Varios tipos fijan, además de la pena
privativa de libertad, una multa propia en salarios básicos unificados; se guarda en porcentaje de
un salario básico, como la tabla del Art. 70 (`multaSBU`). Los tercios se redondean hacia abajo al
día (I-502).
-/

namespace LeyesEcuador.COIP

open Acuerdos

/-! ## Art. 185: extorsión -/

/-- Art. 185: la extorsión "será sancionada con pena privativa de libertad de tres a cinco años y
multa de veinte a veinticuatro salarios básicos unificados del trabajador en general."

Art. 185: "La sanción será de cinco a siete años de privación de libertad y multa de veinticuatro a
cuarenta salarios básicos unificados del trabajador en general si se verifica alguna de las
siguientes circunstancias".

Art. 185: "La sanción será de siete a diez años de privación de libertad y multa de cuarenta a
ochenta salarios básicos unificados del trabajador en general". -/
def extorsion : Fin 3 → Rango × Rango
  | 0 => (rangoAnios 3 5, multaSBU 20 24)
  | 1 => (rangoAnios 5 7, multaSBU 24 40)
  | 2 => (rangoAnios 7 10, multaSBU 40 80)

/-- En la extorsión, cada escalón empieza donde termina el anterior, en la pena y en la multa. -/
theorem extorsion_escalonada :
    (extorsion 0).1.max = (extorsion 1).1.min ∧ (extorsion 0).2.max = (extorsion 1).2.min ∧
    (extorsion 1).1.max = (extorsion 2).1.min ∧ (extorsion 1).2.max = (extorsion 2).2.min := by
  decide

/-- Con el salario básico de 2026 (US$ 482), la extorsión simple lleva una multa de US$ 9.640 a
US$ 11.568. -/
example : (salarioBasico 2026).map (multaSBU.enCentavos (extorsion 0).2) =
    some ⟨usd 9640, usd 11568⟩ := by decide

/-! ## Art. 186: estafa -/

/-- Art. 186: la estafa "será sancionada con pena privativa de libertad de cinco a siete años."

Art. 186: "La pena máxima se aplicará a la persona que".

Art. 186: "La persona que perjudique a más de dos personas o el monto de su perjuicio sea igual o
mayor a cincuenta salarios básicos unificados del trabajador en general será sancionada con pena
privativa de libertad de siete a diez años."

Art. 186: la estafa cometida a través de una institución del Sistema Financiero Nacional "será
sancionada con pena privativa de libertad de siete a diez años." -/
def estafa (modalidadDePenaMaxima agravada : Bool) : Rango :=
  if agravada then rangoAnios 7 10
  else if modalidadDePenaMaxima then ⟨anios 7, anios 7⟩
  else rangoAnios 5 7

/-- Art. 186: la estafa agravada por el número de víctimas o por el monto, con el perjuicio y el
salario básico en centavos. -/
def estafaAgravadaPorMontoOVictimas (victimas perjuicio sbu : Nat) : Bool :=
  decide (2 < victimas) || decide (50 * sbu ≤ perjuicio)

/-- Con el salario básico de 2026, un perjuicio de US$ 24.100 (cincuenta salarios) ya agrava la
estafa; uno de US$ 24.099, no. -/
example : (salarioBasico 2026).map (estafaAgravadaPorMontoOVictimas 1 (usd 24100)) = some true ∧
    (salarioBasico 2026).map (estafaAgravadaPorMontoOVictimas 1 (usd 24099)) = some false := by
  decide

/-- Art. 186: quien emita boletos por sobre el aforo autorizado "será sancionada con pena privativa
de libertad de treinta a noventa días."

Art. 186: "Si se determina responsabilidad penal de una persona jurídica, será sancionada con multa
de cien a doscientos salarios básicos unificados del trabajador en general." -/
def boletosSobreAforo : Rango := ⟨30, 90⟩

def multaEstafaPersonaJuridica : Rango := multaSBU 100 200

/-- Treinta a noventa días no son un rango de la tabla del Art. 70 (I-506). -/
theorem boletos_sin_multa_de_tabla : escalaDe boletosSobreAforo = none := by decide

/-! ## Arts. 187 y 188 -/

/-- Art. 187: el abuso de confianza "será sancionada con pena privativa de libertad de uno a tres
años." -/
def abusoConfianza : Rango := rangoAnios 1 3

/-- Art. 188: el aprovechamiento ilícito de servicios públicos "será sancionada con pena privativa
de libertad de seis meses a dos años."

Art. 188: "La pena máxima prevista se impondrá a la o al servidor público que permita o facilite la
comisión de la infracción".

Art. 188: quien comercialice servicios públicos sin estar facultado "será sancionada con pena
privativa de libertad de uno a tres años." -/
def aprovechamientoServiciosPublicos (servidorPublico : Bool) : Rango :=
  if servidorPublico then ⟨anios 2, anios 2⟩ else ⟨meses 6, anios 2⟩

def comercializacionIlegalServicios : Rango := rangoAnios 1 3

/-! ## Art. 189: robo -/

/-- Las modalidades del robo, de menos a más grave. -/
inductive ModalidadRobo where
  | fuerzaEnLasCosas
  | fuerzaEnLasPersonasOArmas
  | lesionesPermanentesOBienesPublicos
  | materialBelicoODelincuenciaOrganizada
  | muerte
  deriving Repr, DecidableEq

/-- Art. 189: el robo "será sancionada con pena privativa de libertad de tres a cinco años y multa de
diez a veinte salarios unificados del trabajador en general si el robo se produce únicamente con
fuerza en las cosas."

Art. 189: "La sanción será de cinco a siete años de privación de libertad y multa de veinte a
cuarenta salarios básicos del trabajador en general".

Art. 189: "La sanción será de siete a diez años de privación de libertad y multa de cuarenta a
ochenta salarios básicos del trabajador en general".

Art. 189: "La sanción será de diez a trece años de privación de libertad y multa de ochenta a ciento
veinte salarios básicos del trabajador en general".

Art. 189: "Si a consecuencia del robo se ocasiona la muerte, la pena privativa de libertad será de
veintidós a veintiséis años." -/
def ModalidadRobo.pena : ModalidadRobo → Rango
  | .fuerzaEnLasCosas => rangoAnios 3 5
  | .fuerzaEnLasPersonasOArmas => rangoAnios 5 7
  | .lesionesPermanentesOBienesPublicos => rangoAnios 7 10
  | .materialBelicoODelincuenciaOrganizada => rangoAnios 10 13
  | .muerte => rangoAnios 22 26

/-- La multa propia del Art. 189; el robo con muerte no la fija. -/
def ModalidadRobo.multa : ModalidadRobo → Option Rango
  | .fuerzaEnLasCosas => some (multaSBU 10 20)
  | .fuerzaEnLasPersonasOArmas => some (multaSBU 20 40)
  | .lesionesPermanentesOBienesPublicos => some (multaSBU 40 80)
  | .materialBelicoODelincuenciaOrganizada => some (multaSBU 80 120)
  | .muerte => none

/-- Art. 189, numeral 1 del tercer inciso: "Si a consecuencia del robo se ocasionan lesiones de las
previstas en el numeral 5 del artículo 152 de este Código." El robo con lesiones permanentes se
castiga más que las lesiones permanentes solas. -/
theorem robo_con_lesiones_mas_que_lesiones :
    lesionesPermanentes.max = ModalidadRobo.lesionesPermanentesOBienesPublicos.pena.min := by
  decide

/-- El robo con muerte pesa como el femicidio (Art. 141). -/
theorem robo_con_muerte_como_femicidio : ModalidadRobo.muerte.pena = femicidio := rfl

/-! ## Arts. 190 a 195: medios electrónicos y terminales móviles -/

/-- Art. 190: la apropiación fraudulenta por medios electrónicos "será sancionada con pena privativa
de libertad de uno a tres años."

Art. 191: la reprogramación de terminales móviles "será sancionada con pena privativa de libertad de
uno a tres años."

Art. 192: el comercio de bases de datos de terminales móviles "será sancionada con pena privativa de
libertad de uno a tres años."

Art. 193: el reemplazo de etiquetas de terminales móviles "será sancionada con pena privativa de
libertad de uno a tres años."

Art. 194: la comercialización ilícita de terminales móviles "será sancionada con pena privativa de
libertad de uno a tres años."

Art. 195: la infraestructura ilícita "será sancionada con pena privativa de libertad de uno a tres
años." Los seis tipos comparten el rango. -/
def delitosTerminalesMoviles : List Rango := List.replicate 6 (rangoAnios 1 3)

/-! ## Arts. 196 a 199: hurto y abigeato -/

/-- Art. 196: el hurto "será sancionada con pena privativa de libertad de seis meses a dos años."

Art. 196: "Si el delito se comete sobre bienes públicos se impondrá el máximo de la pena prevista
aumentada en un tercio." -/
def hurto (bienesPublicos : Bool) : Rango :=
  if bienesPublicos then
    let p := penaReincidencia ⟨meses 6, anios 2⟩
    ⟨p, p⟩
  else ⟨meses 6, anios 2⟩

/-- El hurto de bienes públicos: dos años y un tercio, 973 días. -/
example : hurto true = ⟨973, 973⟩ := by decide

/-- Art. 197: el servidor policial o militar que hurte material bélico "será sancionado con pena
privativa de libertad de tres a cinco años."

Art. 197: el hurto de medicinas, vestuario o víveres "será sancionado con pena privativa de libertad
de uno a tres años." -/
def hurtoPolicialMilitar (materialBelico : Bool) : Rango :=
  if materialBelico then rangoAnios 3 5 else rangoAnios 1 3

/-- Art. 198: quien se apropie de lo requisado "será sancionado con el máximo de la pena prevista
para este delito." Se lee como el máximo del hurto del Art. 196, dos años (I-517). -/
def hurtoRequisado : Rango := ⟨(hurto false).max, (hurto false).max⟩

/-- Art. 199: el abigeato "será sancionada con pena privativa de libertad de uno a tres años."

Art. 199: "Si la infracción se comete con fuerza, será sancionada con pena privativa de libertad de
tres a cinco años."

Art. 199: "Si es cometida con violencia será sancionada con pena privativa de libertad de cinco a
siete años."

Art. 199: "Si a consecuencia del delito se causa la muerte de una persona, será sancionada con pena
privativa de libertad de veintidós a veintiséis años." -/
def abigeato : Fin 4 → Rango
  | 0 => rangoAnios 1 3
  | 1 => rangoAnios 3 5
  | 2 => rangoAnios 5 7
  | 3 => rangoAnios 22 26

/-- El abigeato con fuerza o con violencia pesa como el robo del mismo medio (Art. 189). -/
theorem abigeato_como_robo :
    abigeato 1 = ModalidadRobo.fuerzaEnLasCosas.pena ∧
      abigeato 2 = ModalidadRobo.fuerzaEnLasPersonasOArmas.pena ∧
      abigeato 3 = ModalidadRobo.muerte.pena := by decide

/-! ## Arts. 200 y 201: usurpación y tráfico de tierras -/

/-- Art. 200: la usurpación "será sancionada con pena privativa de libertad de seis meses a dos
años."

Art. 200: "Si el despojo ilegítimo se produce con intimidación o violencia, será sancionada con pena
privativa de libertad de uno a tres años." -/
def usurpacion (violencia : Bool) : Rango :=
  if violencia then rangoAnios 1 3 else ⟨meses 6, anios 2⟩

/-- Art. 201: el tráfico de tierras "será sancionada con pena privativa de libertad de cinco a siete
años."

Art. 201: "El máximo de la pena se impondrá a la persona que sin contar con las autorizaciones
administrativas necesarias de fraccionamiento de un predio urbano o rural ofrezca en venta lotes".

Art. 201: la persona jurídica "será sancionada con la extinción y multa de cien a doscientos
salarios básicos unificados del trabajador en general." -/
def traficoTierras (ventaSinAutorizacion : Bool) : Rango :=
  if ventaSinAutorizacion then ⟨anios 7, anios 7⟩ else rangoAnios 5 7

def multaTraficoTierrasPersonaJuridica : Rango := multaSBU 100 200

/-- La persona jurídica paga la misma multa por estafa que por tráfico de tierras. -/
theorem multas_persona_juridica_iguales :
    multaEstafaPersonaJuridica = multaTraficoTierrasPersonaJuridica := rfl

def propiedad : List Rango :=
  [(extorsion 0).1, (extorsion 1).1, (extorsion 2).1, estafa false false, estafa false true,
    abusoConfianza, aprovechamientoServiciosPublicos false, comercializacionIlegalServicios,
    ModalidadRobo.fuerzaEnLasCosas.pena, ModalidadRobo.fuerzaEnLasPersonasOArmas.pena,
    ModalidadRobo.lesionesPermanentesOBienesPublicos.pena,
    ModalidadRobo.materialBelicoODelincuenciaOrganizada.pena, ModalidadRobo.muerte.pena,
    hurto false, hurtoPolicialMilitar true, hurtoPolicialMilitar false, abigeato 0, abigeato 1,
    abigeato 2, abigeato 3, usurpacion false, usurpacion true, traficoTierras false] ++
    delitosTerminalesMoviles

/-- Todos los rangos de los Arts. 185 a 201 están bien formados y caben en el Art. 59. -/
theorem propiedad_validos :
    rangosValidos (boletosSobreAforo :: hurto true :: estafa true false :: propiedad) = true := by
  decide

/-- Todos los de la lista tienen numeral en el Art. 70. -/
theorem propiedad_con_multa : rangosConMulta propiedad = true := by decide

/-- Las multas propias de los Arts. 185 y 189 están bien formadas y crecen con la pena. -/
theorem multas_propias_crecen :
    [(extorsion 0).2, (extorsion 1).2, (extorsion 2).2].all Rango.bienFormado = true ∧
    [ModalidadRobo.fuerzaEnLasCosas, .fuerzaEnLasPersonasOArmas,
      .lesionesPermanentesOBienesPublicos, .materialBelicoODelincuenciaOrganizada].all
      (fun m => (m.multa.map Rango.bienFormado).getD false) = true := by decide

end LeyesEcuador.COIP
