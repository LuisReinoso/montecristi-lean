import LeyesEcuador.CodigoCivil.CivilFideicomiso
import LeyesEcuador.CodigoCivil.CivilParticion
import LeyesEcuador.CodigoCivil.CivilPatrimonioFamiliar

/-!
# Usufructo, uso, habitación y constitución del patrimonio familiar (Código Civil, Arts. 781 a 837)

Autor: Daniel Sánchez

> Art. 804: "Los frutos civiles pertenecen al usufructuario, día por día."

Los montos están en centavos y se redondean hacia abajo (I-01). La edad del Art. 818 se cuenta de
fecha a fecha (Art. 33).

Lean prueba que el usufructo de una corporación nunca pasa de treinta años (Art. 784), que la muerte
del usufructuario nunca lo alarga (Art. 820), que los frutos civiles de un período se reparten sin
pasar de la renta (Art. 804) y que quien paga una obra mayor recupera lo mismo que el Art. 1384 da por
las deudas (Art. 811).
-/

namespace LeyesEcuador.CodigoCivil.Usufructo

open LeyesEcuador.CodigoCivil

/-! ## Arts. 781 a 786: constitución y duración -/

/-- Art. 781: el usufructo sobre inmuebles, "por acto entre vivos, no valdrá si no se otorgare por instrumento
público inscrito." Art. 782: "Se prohíbe constituir usufructo bajo una condición o a un plazo cualquiera que
suspenda su ejercicio." Vale si es por testamento "y la condición se hubiere cumplido, o el plazo hubiere
expirado antes del fallecimiento del testador". -/
def constitucionValida (inmueble porTestamento instrumentoInscrito suspendido cumplidoAntesDeMorir : Bool) :
    Bool :=
  (porTestamento || !inmueble || instrumentoInscrito) &&
    (!suspendido || (porTestamento && cumplidoAntesDeMorir))

example : constitucionValida true false false false false = false ∧
    constitucionValida false false false true true = false ∧
    constitucionValida true true false true true = true := by decide

/-- Art. 783: constituidos usufructos sucesivos, "los usufructuarios posteriores se considerarán como sustitutos,
para el caso de faltar los anteriores antes de deferirse el primer usufructo. El primer usufructo que tenga efecto
hará caducar los otros". Es la regla de los fideicomisos sucesivos. -/
def usufructuarioEntreSucesivos (llamados : List Fideicomiso.Llamado) : Option Nat :=
  Fideicomiso.quienRecibe llamados

/-- Quién es el usufructuario. -/
inductive Titular where
  | persona
  | corporacionOFundacion
  deriving DecidableEq, Repr

/-- Cuánto dura. -/
inductive Duracion where
  | anios (n : Nat)
  | todaLaVida
  deriving DecidableEq, Repr

/-- Art. 784: "Cuando en la constitución del usufructo no se fija tiempo alguno para su duración, se entenderá
constituido por toda la vida del usufructuario. El usufructo constituido a favor de una corporación o fundación
cualquiera, no podrá pasar de treinta años." Un plazo mayor se reduce a treinta, y sin plazo dura treinta
(I-1531). -/
def duracion (t : Titular) (pactada : Option Nat) : Duracion :=
  match t, pactada with
  | .persona, none => .todaLaVida
  | .persona, some n => .anios n
  | .corporacionOFundacion, p => .anios (min (p.getD 30) 30)

theorem corporacion_hasta_treinta (p : Option Nat) :
    ∃ n, duracion .corporacionOFundacion p = .anios n ∧ n ≤ 30 :=
  ⟨_, rfl, Nat.min_le_right _ _⟩

example : duracion .corporacionOFundacion (some 50) = .anios 30 ∧ duracion .persona (some 50) = .anios 50 ∧
    duracion .persona none = .todaLaVida := by decide

/-- Art. 785: puede agregarse una condición que consolide el usufructo con la propiedad; si no se cumple "antes de la
expiración de dicho tiempo o antes de la muerte del usufructuario, según los casos, se mirará como no escrita." Día en
que termina, dado el día en que terminaría sin ella. -/
def finConCondicion (finOrdinario : Nat) (seCumplioElDia : Option Nat) : Nat :=
  match seCumplioElDia with
  | some d => min d finOrdinario
  | none => finOrdinario

/-- Art. 786: varios usufructuarios lo tienen "simultáneamente por igual, o según las cuotas determinadas por el
constituyente". -/
def parteDelUsufructuario (frutos cuota sumaDeCuotas : Nat) : Nat := frutos * cuota / sumaDeCuotas

/-- Art. 794: entre varios usufructuarios hay derecho de acrecer "y durará la totalidad del usufructo hasta la expiración
del derecho del último de los usufructuarios." Art. 763: entre fiduciarios "habrá entre ellos derecho de acrecer, según lo
dispuesto para el usufructo". Días en que expira el derecho de cada uno. Rige si el constituyente no dispuso
otra cosa (ver `finDeLaParte`). -/
def finDeLaTotalidad (fines : List Nat) : Nat := fines.foldl max 0

/-- Art. 794: "Lo cual se entiende si el constituyente no hubiere dispuesto que, terminado un usufructo parcial, se
consolide con la propiedad." Día en que el propietario recupera la parte de quien tenía derecho hasta el día `propio`. -/
def finDeLaParte (fines : List Nat) (propio : Nat) (consolidaCadaParte : Bool) : Nat :=
  if consolidaCadaParte then propio else finDeLaTotalidad fines

example : finDeLaParte [100, 250, 80] 80 true = 80 ∧ finDeLaParte [100, 250, 80] 80 false = 250 := by decide

example : finDeLaTotalidad [100, 250, 80] = 250 := by decide

/-! ## Arts. 789 a 791: caución e inventario -/

/-- Quién está obligado a la caución. -/
structure Caucion where
  exoneradoPorElConstituyenteOPropietario : Bool := false
  /-- Donante que se reserva el usufructo de lo donado. -/
  donanteConReserva : Bool := false
  rendida : Bool := false
  deriving DecidableEq, Repr

/-- Art. 789: el usufructuario no tiene la cosa "sin haber prestado caución suficiente de conservación y restitución, y sin
previo inventario solemne a su costa"; el constituyente y el propietario "podrán exonerar de la caución al usufructuario. No
está obligado a ella el donante que se reserva el usufructo de la cosa donada." -/
def debeCaucion (c : Caucion) : Bool :=
  !c.exoneradoPorElConstituyenteOPropietario && !c.donanteConReserva

/-- Art. 790: mientras no rinda la caución "y se termine el inventario, tendrá el propietario la administración". ¿Administra
el usufructuario? -/
def administraElUsufructuario (c : Caucion) (inventarioTerminado : Bool) : Bool :=
  inventarioTerminado && (!debeCaucion c || c.rendida)

/-- La exoneración es de la caución, no del inventario. -/
example : administraElUsufructuario { exoneradoPorElConstituyenteOPropietario := true } false = false ∧
    administraElUsufructuario { exoneradoPorElConstituyenteOPropietario := true } true = true := by decide

/-- Art. 790: el propietario que administra entrega "el valor líquido de los frutos al usufructuario." Art. 791: vencido el
plazo que fija el juez para la caución, se deduce "la suma que el juez prefijare por el trabajo y cuidados de la
administración." -/
def liquidoParaElUsufructuario (frutos gastos remuneracion : Nat) (vencioElPlazoParaLaCaucion : Bool) : Nat :=
  frutos - gastos - if vencioElPlazoParaLaCaucion then remuneracion else 0

example : liquidoParaElUsufructuario (usd 1000) (usd 200) (usd 80) true = usd 720 := by decide

/-! ## Arts. 795, 802 y 804: frutos y ganado -/

/-- Art. 795: el usufructuario percibe los frutos naturales, "inclusos los pendientes al tiempo de deferirse el usufructo.
Recíprocamente, los frutos que aún estén pendientes a la terminación del usufructo pertenecerán al propietario." Días de
inicio, fin y cosecha. -/
def cosechaDelUsufructuario (inicio fin cosecha : Nat) : Bool :=
  decide (inicio ≤ cosecha) && decide (cosecha < fin)

/-- No importa cuándo se sembró: cosechada dentro del usufructo es del usufructuario, y después, del propietario. -/
example : cosechaDelUsufructuario 100 200 100 = true ∧ cosechaDelUsufructuario 100 200 200 = false := by
  decide

/-- Art. 804: "Los frutos civiles pertenecen al usufructuario, día por día." Parte de la renta de un período según los días de
usufructo que tuvo. -/
def rentaDelUsufructuario (renta diasDeUsufructo diasDelPeriodo : Nat) : Nat :=
  renta * diasDeUsufructo / diasDelPeriodo

theorem la_renta_no_se_excede (r d p : Nat) (h : d ≤ p) :
    rentaDelUsufructuario r d p + rentaDelUsufructuario r (p - d) p ≤ r := by
  simp only [rentaDelUsufructuario]
  refine Nat.le_trans (div_add_div_le _ _ _) ?_
  rw [← Nat.mul_add, Nat.add_sub_cancel' h]
  exact Nat.div_le_of_le_mul (Nat.le_of_eq (Nat.mul_comm _ _))

/-- El usufructo empieza el día 21 de un mes de treinta: de una renta de US$ 600 le tocan US$ 200. La cosecha, en cambio, no
se prorratea. -/
example : rentaDelUsufructuario (usd 600) 10 30 = usd 200 := by decide

/-- Art. 802: el usufructuario de ganado repone los animales que mueren "pero sólo con el incremento natural de los mismos
ganados o rebaños; salvo que la muerte o pérdida fueren imputables a hecho o culpa suyos", caso en que indemniza. Por epidemia
u otro caso fortuito que mate todo o gran parte "no estará obligado a reponer los animales perdidos". Animales que repone con
las crías. -/
def animalesQueRepone (muertos crias : Nat) (granPerdidaFortuita : Bool) : Nat :=
  if granPerdidaFortuita then 0 else min muertos crias

/-- Animales que indemniza además: solo los perdidos por su culpa. -/
def animalesQueIndemniza (muertosPorSuCulpa : Nat) : Nat := muertosPorSuCulpa

example : animalesQueRepone 10 4 false = 4 ∧ animalesQueRepone 3 4 false = 3 ∧ animalesQueRepone 90 4 true = 0 := by
  decide

/-! ## Arts. 806 y 807: arriendo y cesión -/

/-- Art. 806: el usufructuario respeta los arriendos contratados por el propietario "antes de constituirse el usufructo por
acto entre vivos, o de fallecer la persona que lo ha constituido por testamento." Días. -/
def respetaElArriendo (diaDelArriendo diaDeLaConstitucionOMuerte : Nat) : Bool :=
  decide (diaDelArriendo < diaDeLaConstitucionOMuerte)

/-- Art. 807: puede arrendar o ceder el usufructo salvo "si se lo hubiese prohibido el constituyente; a menos que el
propietario le releve de la prohibición. El usufructuario que contraviniere a esta disposición perderá el derecho de
usufructo." ¿Pierde el usufructo por haber cedido? -/
def pierdePorCeder (prohibidoPorElConstituyente relevadoPorElPropietario : Bool) : Bool :=
  prohibidoPorElConstituyente && !relevadoPorElPropietario

/-! ## Arts. 809 a 811: quién paga -/

/-- Gasto sobre la cosa dada en usufructo. -/
inductive Gasto where
  | conservacionYCultivoOrdinarios
  | cargasPeriodicasAnteriores
  | cargaNuevaDelNudoPropietario
  | impuestosPeriodicos
  | obraMayor
  deriving DecidableEq, Repr

/-- Art. 809: "Corresponden al usufructuario todas las expensas ordinarias de conservación y cultivo." Art. 810: también "las
cargas periódicas con que de antemano haya sido gravada la cosa y que durante el usufructo se devenguen" y "el pago de los
impuestos periódicos fiscales y municipales"; el nudo propietario no puede "imponer cargas nuevas sobre ella, en perjuicio del
usufructo." Art. 811: "Las obras o refecciones mayores, necesarias para la conservación de la cosa, serán de cargo del
propietario". -/
def pagaElUsufructuario : Gasto → Bool
  | .conservacionYCultivoOrdinarios | .cargasPeriodicasAnteriores | .impuestosPeriodicos => true
  | .cargaNuevaDelNudoPropietario | .obraMayor => false

/-- Art. 811: por la obra mayor que pagó el propietario, el usufructuario le paga "mientras dure el usufructo, el interés legal
de los dineros invertidos en ellas." -/
def interesPorLaObraMayor (invertido tasaLegal aniosQueDuraElUsufructo : Nat) : Nat :=
  interesSimple invertido tasaLegal aniosQueDuraElUsufructo

/-- Art. 811: si la hace el usufructuario porque el propietario rehúsa o retarda, "el propietario se las reembolsará sin
interés." -/
def reembolsoPorLaObraMayor (invertido : Nat) : Nat := invertido

theorem como_las_deudas_del_art_1384 (i t a : Nat) :
    interesPorLaObraMayor i t a = Particion.interesesDelUsufructuario i t a ∧
    reembolsoPorLaObraMayor i = Particion.reintegroAlUsufructuario i := ⟨rfl, rfl⟩

/-- Art. 813: "Si un edificio viene todo a tierra, por vejez o por caso fortuito, ni el propietario ni el usufructuario están
obligados a reponerlo." -/
def hayQueReponerElEdificio (porVejezOCasoFortuito : Bool) : Bool := !porVejezOCasoFortuito

/-! ## Arts. 815 y 817: mejoras y acreedores -/

/-- Art. 815: el usufructuario no cobra las mejoras voluntarias, "pero le será lícito alegarlas en compensación por el valor de los
deterioros que se le puedan imputar". Es la regla del fiduciario del Art. 772. -/
def debePorDeteriorosTrasCompensar (deterioros mejoras : Nat) : Nat := deterioros - mejoras

theorem como_el_fiduciario (d m : Nat) :
    debePorDeteriorosTrasCompensar d m = Fideicomiso.debeTrasCompensar d m := rfl

/-- Art. 817: los acreedores del usufructuario piden que se embargue el usufructo "y se les pague con él hasta el valor de sus
créditos, prestando la competente caución". -/
def cobranLosAcreedores (valorDelUsufructo creditos : Nat) (prestanCaucion : Bool) : Nat :=
  if prestanCaucion then min valorDelUsufructo creditos else 0

/-! ## Arts. 818 a 822: extinción -/

/-- Art. 818: constituido hasta que otra persona llegue a cierta edad, si ella fallece antes "durará dicho usufructo hasta el día en
que esa persona hubiera cumplido esa edad, si hubiese vivido." La fecha no depende de esa muerte. -/
def finPorEdadDeOtro (nacimientoDeEsaPersona : Fecha) (edad : Nat) : Fecha :=
  finPlazoAnios nacimientoDeEsaPersona edad

example : finPorEdadDeOtro ⟨2015, 5, 10⟩ 18 = ⟨2033, 5, 10⟩ := by decide

/-- Art. 820: el usufructo se extingue "Por la muerte del usufructuario, aunque ocurra antes del día o condición prefijados para su
terminación". Art. 819: en la duración "se cuenta aún el tiempo en que el usufructuario no ha gozado de él, por ignorancia o despojo
o cualquiera otra causa", así que ese tiempo no entra en la cuenta. Días. -/
def finDelUsufructo (diaPrefijado : Option Nat) (diaDeLaMuerte : Nat) : Nat :=
  match diaPrefijado with
  | some d => min d diaDeLaMuerte
  | none => diaDeLaMuerte

theorem nunca_sobrevive_al_usufructuario (p : Option Nat) (m : Nat) : finDelUsufructo p m ≤ m := by
  cases p with
  | none => exact Nat.le_refl _
  | some d => exact Nat.min_le_right _ _

/-- Qué se destruyó de la cosa dada en usufructo. -/
inductive Destruccion where
  | parcial
  | totalDeLaCosa
  /-- Un edificio; dice si el usufructo recae también sobre la heredad a que pertenece. -/
  | delEdificio (usufructoDeLaHeredad : Bool)
  /-- Art. 822: inundación; dice si las aguas se retiraron. -/
  | inundacion (seRetiraron : Bool)
  deriving DecidableEq, Repr

/-- Art. 821: "Si sólo se destruye una parte, subsiste el usufructo en lo restante." Si está reducido a un edificio destruido "cesará
para siempre", y no queda derecho sobre el suelo; si el edificio pertenece a una heredad, el usufructuario "conservará su derecho
sobre toda ella." Art. 822: si la heredad se inunda "y las aguas se retiran después, revivirá el usufructo por el tiempo que falte
para su terminación." -/
def subsiste : Destruccion → Bool
  | .parcial => true
  | .totalDeLaCosa => false
  | .delEdificio h => h
  | .inundacion r => r

/-! ## Arts. 827, 829 y 832: uso y habitación -/

/-- Derecho de uso o de habitación. -/
inductive DerechoLimitado where
  /-- Dice si recae sobre cosas que deban restituirse en especie. -/
  | uso (seRestituyeEnEspecie : Bool)
  | habitacion
  deriving DecidableEq, Repr

/-- Art. 827: "Ni el usuario, ni el habitador estarán obligados a prestar caución. Pero el habitador está obligado a formar
inventario; y la misma obligación se extenderá al usuario, si el uso se constituye sobre cosas que deban restituirse en especie." -/
def debeInventario : DerechoLimitado → Bool
  | .uso r => r
  | .habitacion => true

/-- Quien vive con el usuario o habitador. -/
inductive Conviviente where
  /-- Existente o posterior a la constitución del derecho. -/
  | mujerOHijo
  /-- Dice si ya vivía con él, y a su costa, a la fecha de la constitución. -/
  | dependiente (desdeLaConstitucion : Bool)
  | acreedorDeAlimentos
  deriving DecidableEq, Repr

/-- Art. 829: la familia comprende la mujer y los hijos, "tanto los que existen al momento de la constitución, como los que sobrevienen
después"; "además, las personas que a la misma fecha vivían con el habitador o usuario, y a costa de éstos; y las personas a quienes
éstos deben alimentos." -/
def esDeLaFamilia : Conviviente → Bool
  | .mujerOHijo | .acreedorDeAlimentos => true
  | .dependiente antes => antes

/-- Art. 832: el usuario y el habitador contribuyen a las expensas ordinarias "a prorrata del beneficio que reporten. Esta última
obligación no se extiende al uso o la habitación que se dan caritativamente a personas necesitadas." -/
def contribuyeALasExpensas (expensas beneficio beneficioTotal : Nat) (porCaridad : Bool) : Nat :=
  if porCaridad then 0 else expensas * beneficio / beneficioTotal

example : contribuyeALasExpensas (usd 400) 1 4 false = usd 100 ∧ contribuyeALasExpensas (usd 400) 1 4 true = 0 := by
  decide

/-! ## Art. 834: habitación del cónyuge sobreviviente -/

/-- La sucesión con una sola vivienda. -/
structure Vivienda where
  inmueblesHabitables : Nat
  fueHogarConyugal : Bool
  /-- Avalúo catastral a la fecha de la muerte, en centavos. -/
  avaluo : Nat
  concurrenOtrosHerederosOLegatarios : Bool
  conyugeTieneOtrosBienesParaVivir : Bool
  deriving DecidableEq, Repr

/-- Art. 834: hay derecho real de habitación, vitalicio y gratuito, si el causante deja "un solo inmueble habitable como integrante del
haber hereditario y que hubiera constituido el hogar conyugal cuya estimación no sobrepase el indicado como límite máximo para constituir
patrimonio familiar", concurren otros herederos o legatarios y el cónyuge no posee "otros bienes que le permitan satisfacer sus
necesidades de habitación." El límite es el del Art. 843 según los hijos del causante (I-1533). -/
def habitacionVitalicia (v : Vivienda) (hijos : Nat) : Bool :=
  decide (v.inmueblesHabitables = 1) && v.fueHogarConyugal && decide (v.avaluo ≤ PatrimonioFamiliar.limite hijos) &&
    v.concurrenOtrosHerederosOLegatarios && !v.conyugeTieneOtrosBienesParaVivir

/-- Una casa de US$ 52.000 pasa del límite sin hijos y cabe con uno. -/
example : habitacionVitalicia ⟨1, true, usd 48000, true, false⟩ 0 = true ∧
    habitacionVitalicia ⟨1, true, usd 52000, true, false⟩ 0 = false ∧
    habitacionVitalicia ⟨1, true, usd 52000, true, false⟩ 1 = true ∧
    habitacionVitalicia ⟨2, true, usd 30000, true, false⟩ 1 = false := by decide

/-! ## Arts. 835 a 837: quién constituye el patrimonio familiar -/

/-- Quien quiere constituir el patrimonio familiar. -/
inductive Constituyente where
  /-- Un cónyuge sobre bienes propios; su edad. -/
  | conyugeConBienesPropios (edad : Nat)
  /-- Bienes del haber social: edades y si ambos intervienen. -/
  | conBienesSociales (edadA edadB : Nat) (ambosIntervienen : Bool)
  /-- Viuda, divorciada o célibe. -/
  | solo
  deriving DecidableEq, Repr

/-- Art. 835: el marido, la mujer o ambos, "si son mayores de edad", constituyen el patrimonio con bienes raíces propios, "mediante
escritura pública otorgada ante notaria o notario público". Art. 836: si los inmuebles son del haber social, "será necesario que
intervengan, de común acuerdo, ambos cónyuges". Art. 837: "También podrá una persona viuda, divorciada o célibe constituir un patrimonio
familiar en beneficio suyo o de sus hijos." -/
def puedeConstituirPatrimonio (c : Constituyente) (escrituraPublica : Bool) : Bool :=
  escrituraPublica &&
    match c with
    | .conyugeConBienesPropios e => esMayorDeEdad e
    | .conBienesSociales a b ambos => esMayorDeEdad a && esMayorDeEdad b && ambos
    | .solo => true

example : puedeConstituirPatrimonio (.conyugeConBienesPropios 17) true = false ∧
    puedeConstituirPatrimonio (.conBienesSociales 30 28 false) true = false ∧
    puedeConstituirPatrimonio (.conBienesSociales 30 28 true) true = true := by decide

end LeyesEcuador.CodigoCivil.Usufructo
