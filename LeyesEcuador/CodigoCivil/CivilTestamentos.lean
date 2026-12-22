import LeyesEcuador.CodigoCivil.Matrimonio

/-!
# Testamentos y asignaciones testamentarias (Código Civil, Arts. 1043 a 1190)

Autor: Daniel Sánchez

> Art. 1059: "El testamento solemne cerrado debe otorgarse ante un notario y
> cinco testigos."

Los montos están en centavos y cada división se redondea hacia abajo (I-01).
Los plazos de días no cuentan el día en que empiezan (I-1503).

Lean prueba, entre otras cosas, que la edad para testar es la mayoría de edad
del Art. 21, que nadie puede otorgar testamento solemne si es ciego y además
no puede entender ni ser entendido de viva voz, que el legado de un predio
con agregaciones inseparables vale siempre lo mismo que el predio (Art. 1147)
y que una condición válida de no casarse nunca alcanza a un mayor de edad
(Art. 1102).
-/

namespace LeyesEcuador.CodigoCivil.Testamentos

open LeyesEcuador.CodigoCivil

/-! ## Arts. 1043 y 1044: habilidad para testar -/

/-- Art. 1043: "No son hábiles para testar: 1. El menor de dieciocho años;"
los numerales 2 a 4 (interdicción, falta de sano juicio, no poder expresar
la voluntad) llegan como datos. "Las personas no comprendidas en esta
enumeración son hábiles para testar." -/
structure Testador where
  edad : Nat
  interdiccion : Bool := false
  sinSanoJuicio : Bool := false
  noPuedeExpresarse : Bool := false
  deriving Repr

/-- Art. 1043: hábil para testar. -/
def habilParaTestar (t : Testador) : Bool :=
  esMayorDeEdad t.edad && !t.interdiccion && !t.sinSanoJuicio && !t.noPuedeExpresarse

/-- Sin las causas de los numerales 2 a 4, testa quien es mayor de edad. -/
theorem testar_es_mayoria (e : Nat) :
    habilParaTestar { edad := e } = esMayorDeEdad e := by
  simp [habilParaTestar]

/-- Art. 1044: el testamento otorgado durante una causa de inhabilidad "es
nulo, aunque posteriormente deje de existir la causa", y "el testamento válido
no deja de serlo por el hecho de sobrevenir después alguna de estas causas de
inhabilidad." Solo cuenta el testador al otorgar. -/
def validoPorHabilidad (alOtorgar _despues : Testador) : Bool := habilParaTestar alOtorgar

theorem lo_posterior_no_cuenta (a d d' : Testador) :
    validoPorHabilidad a d = validoPorHabilidad a d' := rfl

/-! ## Arts. 1051, 1052, 1057, 1059, 1060 y 1062: testamento solemne -/

/-- Art. 1051: "Pero la habilidad putativa no podrá servir sino a uno solo de
los testigos." Testigos hábiles, testigos solo putativamente hábiles y número
requerido. -/
def testigosSuficientes (habiles putativos requeridos : Nat) : Bool :=
  decide (requeridos ≤ habiles + min putativos 1)

/-- Forma del testamento solemne (Art. 1046). -/
inductive Forma where
  | abierto
  | cerrado
  deriving Repr, DecidableEq

/-- Ante quién se otorga. -/
inductive Autoridad where
  | soloTestigos
  | notario
  /-- Art. 1052: "Podrá hacer las veces de notario un juez de lo civil". -/
  | juez
  deriving Repr, DecidableEq

/-- Art. 1052: "el testamento solemne y abierto debe otorgarse ante notario y
tres testigos, o ante cinco testigos." Art. 1059: "El testamento solemne
cerrado debe otorgarse ante un notario y cinco testigos." "En este testamento
ningún juez podrá hacer las veces de notario." `none`: la forma no admite esa
autoridad. -/
def testigosRequeridos : Forma → Autoridad → Option Nat
  | .abierto, .soloTestigos => some 5
  | .abierto, _ => some 3
  | .cerrado, .notario => some 5
  | .cerrado, _ => none

/-- Se cumple el número de testigos. -/
def testigosEnRegla (f : Forma) (a : Autoridad) (habiles putativos : Nat) : Bool :=
  match testigosRequeridos f a with
  | some n => testigosSuficientes habiles putativos n
  | none => false

/-- Un juez no puede autorizar un testamento cerrado, con cualquier número de
testigos. -/
theorem juez_no_autoriza_cerrado (h p : Nat) : testigosEnRegla .cerrado .juez h p = false := rfl

/-- Con cuatro hábiles y un putativo bastan para el cerrado; con tres hábiles
y dos putativos, no. -/
example : testigosEnRegla .cerrado .notario 4 1 = true ∧
    testigosEnRegla .cerrado .notario 3 2 = false := by decide

/-- Quien otorga. -/
structure Otorgante where
  ciego : Bool := false
  sabeLeerYEscribir : Bool := true
  /-- Art. 1062: "Cuando el testador no pudiere entender o ser entendido de
  viva voz, sólo podrá otorgar testamento cerrado." -/
  entiendeDeVivaVoz : Bool := true
  deriving Repr

/-- Art. 1057: "El ciego sólo podrá otorgar testamento nuncupativo, y ante
notario o empleado que haga veces de tal." Art. 1060: "El que no sepa leer y
escribir no podrá otorgar testamento cerrado." Art. 1062: quien no puede
entender o ser entendido de viva voz otorga solo cerrado. -/
def formaPermitida (o : Otorgante) : Forma → Autoridad → Bool
  | .abierto, a => o.entiendeDeVivaVoz && (!o.ciego || a != .soloTestigos)
  | .cerrado, _ => !o.ciego && o.sabeLeerYEscribir

/-- Art. 1057: "Su testamento será leído en alta voz dos veces". -/
def lecturasRequeridas (o : Otorgante) : Nat := if o.ciego then 2 else 1

/-- Un ciego que tampoco puede entender ni ser entendido de viva voz no tiene
forma solemne de testar. -/
theorem ciego_sin_viva_voz (o : Otorgante) (hc : o.ciego = true) (hv : o.entiendeDeVivaVoz = false)
    (f : Forma) (a : Autoridad) : formaPermitida o f a = false := by
  cases f <;> simp [formaPermitida, hc, hv]

/-- Tampoco quien no sabe leer ni escribir y no se comunica de viva voz. -/
theorem analfabeto_sin_viva_voz (o : Otorgante) (hl : o.sabeLeerYEscribir = false)
    (hv : o.entiendeDeVivaVoz = false) (f : Forma) (a : Autoridad) :
    formaPermitida o f a = false := by
  cases f <;> simp [formaPermitida, hl, hv]

/-! ## Art. 1066: testamento ante cónsul -/

/-- Art. 1066, numeral 1: "No podrá testar de este modo sino un ecuatoriano, o
un extranjero que tenga su domicilio en el Ecuador;" numeral 2: "No podrán
autorizar este testamento sino un funcionario consular o diplomático."
Numeral 3: "Los testigos serán ecuatorianos, o extranjeros domiciliados en la
ciudad donde se otorgue el testamento;" numeral 5: "El instrumento llevará el
sello de la legación o consulado." -/
structure TestamentoConsular where
  testadorEcuatoriano : Bool
  testadorDomiciliadoEnEcuador : Bool
  autorizaConsulODiplomatico : Bool
  testigosEcuatorianosODomiciliados : Bool
  /-- Numeral 4: las reglas del testamento solemne otorgado en el Ecuador. -/
  reglasDelSolemne : Bool
  sello : Bool
  deriving Repr

/-- Art. 1066: vale en el Ecuador. -/
def TestamentoConsular.vale (t : TestamentoConsular) : Bool :=
  (t.testadorEcuatoriano || t.testadorDomiciliadoEnEcuador) && t.autorizaConsulODiplomatico &&
    t.testigosEcuatorianosODomiciliados && t.reglasDelSolemne && t.sello

/-! ## Arts. 1069, 1072, 1074, 1077 y 1081: testamentos privilegiados -/

/-- Art. 1069: "podrá servir de testigo cualquiera persona de sano juicio,
mayor de dieciocho años, que vea, oiga y entienda al testador". "Se requerirá,
además, para los testamentos privilegiados escritos, que los testigos sepan
leer y escribir." Mayor de dieciocho años se lee como mayor de edad (I-1508). -/
def testigoPrivilegiado (edad : Nat) (sanoJuicioYPercibe escrito sabeLeer : Bool) : Bool :=
  esMayorDeEdad edad && sanoJuicioYPercibe && (!escrito || sabeLeer)

/-- La edad del testigo privilegiado es la del testigo del matrimonio (Art. 103). -/
theorem testigo_privilegiado_como_matrimonio (e : Nat) :
    testigoPrivilegiado e true false false = puedeSerTestigo e false := by
  simp [testigoPrivilegiado, puedeSerTestigo]

/-- Art. 1072: "El testamento será firmado por el testador, si supiere y
pudiere escribir, por el empleado ante quien se ha otorgado y por tres
testigos." Art.
1077: el marítimo "Será otorgado ante el comandante o su segundo, a presencia
de tres testigos." -/
def testigosDelPrivilegiado : Nat := 3

theorem privilegiado_pide_menos_testigos :
    testigosRequeridos .abierto .notario = some testigosDelPrivilegiado := rfl

/-- Art. 1074: "Si el testador falleciere antes de expirar los noventa días
subsiguientes a aquél en que hubieren cesado, con respecto a él, las
circunstancias que habilitan para testar militarmente, valdrá su testamento".
"Si el testador sobreviviere a este plazo, caducará el testamento." Días
después del cese en que murió; el día del cese no cuenta (I-1503). -/
def militarVale (murioAntesDelCese : Bool) (diasDesdeElCese : Nat) : Bool :=
  murioAntesDelCese || decide (diasDesdeElCese ≤ 90)

/-- Art. 1081: "El testamento marítimo no valdrá sino cuando el testador
hubiere fallecido antes de desembarcar, o antes de expirar los noventa días
subsiguientes al desembarco." -/
def maritimoVale (murioAntesDeDesembarcar : Bool) (diasDesdeElDesembarco : Nat) : Bool :=
  murioAntesDeDesembarcar || decide (diasDesdeElDesembarco ≤ 90)

/-- Los dos privilegiados caducan con la misma regla de noventa días. -/
theorem militar_y_maritimo_iguales (b : Bool) (d : Nat) : militarVale b d = maritimoVale b d := rfl

example : militarVale false 90 = true ∧ militarVale false 91 = false := by decide

/-! ## Art. 1092: asignación a los parientes -/

/-- Art. 1092: lo dejado "indeterminadamente a los parientes, se entenderá
dejado a los consanguíneos del grado más próximo", "salvo que a la fecha del
testamento haya habido uno solo en ese grado; pues entonces se entenderán
llamados al mismo tiempo los del grado inmediato." -/
def gradosLlamados (gradoMasProximo parientesEnEseGrado : Nat) : List Nat :=
  if parientesEnEseGrado = 1 then [gradoMasProximo, gradoMasProximo + 1] else [gradoMasProximo]

example : gradosLlamados 2 1 = [2, 3] ∧ gradosLlamados 2 4 = [2] := by decide

/-! ## Arts. 1102, 1103 y 1115: condiciones y plazos de las asignaciones -/

/-- Art. 1102: "La condición impuesta al heredero o legatario, de no contraer
matrimonio, se tendrá por no escrita; salvo que se limite a no contraerlo
antes de la edad de dieciocho años." `some e`: limitada hasta los `e` años. -/
def condicionDeNoCasarseVale : Option Nat → Bool
  | some e => decide (e ≤ 18)
  | none => false

/-- Una condición válida de no casarse no alcanza a quien ya es mayor de edad,
que es quien puede casarse (Art. 83). -/
theorem condicion_no_alcanza_al_mayor {e x : Nat} (h : condicionDeNoCasarseVale (some e) = true)
    (hx : puedeCasarsePorEdad x = true) : e ≤ x := by
  simp only [condicionDeNoCasarseVale, puedeCasarsePorEdad, decide_eq_true_eq] at h hx
  omega

/-- Art. 1103: "Se tendrá, asimismo, por no puesta la condición de permanecer
en estado de viudedad; a menos que el asignatario tenga uno o más hijos del
anterior matrimonio, al tiempo de deferírsele la asignación." -/
def condicionDeViudedadVale (hijosDelAnteriorMatrimonio : Nat) : Bool :=
  decide (1 ≤ hijosDelAnteriorMatrimonio)

/-- Art. 1115: la asignación de prestaciones periódicas, "Si es a favor de una
corporación o fundación, no podrá durar más de treinta años." Años que dura. -/
def duracionDePrestaciones (aniosOrdenados : Nat) (corporacionOFundacion : Bool) : Nat :=
  if corporacionOFundacion then min aniosOrdenados 30 else aniosOrdenados

theorem prestaciones_tope (a : Nat) : duracionDePrestaciones a true ≤ 30 := Nat.min_le_right _ _

/-! ## Arts. 1122 y 1124: asignaciones modales -/

/-- Art. 1122: el juez determina el modo "dejando al asignatario modal un
beneficio que ascienda, por lo menos a la quinta parte del valor de la cosa
asignada." -/
def beneficioModalSuficiente (beneficio valorDeLaCosa : Nat) : Bool :=
  decide (valorDeLaCosa ≤ 5 * beneficio)

/-- Lo más que el juez puede destinar al modo. -/
def cargaMaximaDelModo (valorDeLaCosa : Nat) : Nat := valorDeLaCosa - (valorDeLaCosa + 4) / 5

theorem carga_maxima_deja_la_quinta (v : Nat) :
    beneficioModalSuficiente (v - cargaMaximaDelModo v) v = true := by
  unfold beneficioModalSuficiente cargaMaximaDelModo
  simp only [decide_eq_true_eq]
  omega

/-- Art. 1124: ejecutada la cláusula resolutoria, el beneficiario del modo
recibe "una cantidad proporcionada al objeto, y el resto del valor de la cosa
asignada acrecerá a la herencia". -/
def restoQueAcrece (valorDeLaCosa cantidadDelModo : Nat) : Nat := valorDeLaCosa - cantidadDelModo

/-! ## Arts. 1126 a 1130: herederos universales y de cuota -/

/-- Suma de los numeradores de las cuotas designadas, sobre un denominador
común `d` (Art. 1130). -/
def sumaDeCuotas (cuotas : List Nat) : Nat := cuotas.foldr (· + ·) 0

/-- Art. 1126: el heredero sin cuota que concurre con herederos de cuota "se
entenderá heredero de aquella cuota que con las designadas en el testamento
completen la unidad o entero." "Si fueren muchos los herederos instituidos sin
designación de cuota, dividirán entre sí por partes iguales". Art. 1127: "Si
algunas de las otras asignaciones son de cuotas, el asignatario del remanente
es heredero de la cuota que reste para completar la unidad." Art. 1129: "Si
las cuotas designadas en el testamento completan o exceden la unidad, el
heredero universal se entenderá instituido en una cuota cuyo numerador sea la
unidad y el denominador el número total de herederos; a menos que sea
instituido como heredero del remanente, pues entonces nada tendrá." Art.
1130: "se representará la herencia por la suma de los numeradores, y la cuota
efectiva de cada heredero por su numerador respectivo."

Devuelve lo que recibe cada heredero de cuota (en orden) y cada heredero
universal. -/
def repartoPorCuotas (herencia d : Nat) (cuotas : List Nat) (universales : Nat)
    (delRemanente : Bool) : List Nat × Nat :=
  let s := sumaDeCuotas cuotas
  if s < d then
    (cuotas.map (fun a => herencia * a / d),
      if universales = 0 then 0 else herencia * (d - s) / d / universales)
  else if delRemanente || universales = 0 then
    (cuotas.map (fun a => herencia * a / s), 0)
  else
    let n := cuotas.length + universales
    let total := n * s + universales * d
    (cuotas.map (fun a => herencia * (n * a) / total), herencia * d / total)

/-- Art. 1128: "Si no hubiere herederos universales, sino de cuota, y las
designadas en el testamento no componen todas juntas unidad entera, los
herederos abintestato se entienden llamados como herederos del remanente." -/
def remanenteAbintestato (herencia d : Nat) (cuotas : List Nat) (universales : Nat) : Nat :=
  if universales = 0 ∧ sumaDeCuotas cuotas < d then
    herencia * (d - sumaDeCuotas cuotas) / d
  else 0

/-- Un tercio y un cuarto designados: el universal toma los cinco doceavos. -/
example : repartoPorCuotas 1200 12 [4, 3] 1 false = ([400, 300], 500) := by decide

/-- Tres cuotas de un medio y un universal: cuatro herederos, el universal
entra con un cuarto (Art. 1129) y, en cuartos, la herencia se representa por
2 + 2 + 2 + 1 = 7 (Art. 1130). -/
example : repartoPorCuotas 1400 2 [1, 1, 1] 1 false = ([400, 400, 400], 200) := by decide

/-- El heredero del remanente nada tiene si las cuotas completan la unidad. -/
example : repartoPorCuotas 1200 2 [1, 1] 1 true = ([600, 600], 0) := by decide

/-- Cuotas que no llegan a la unidad, sin universal: el resto va a los
herederos abintestato. -/
example : remanenteAbintestato 1200 12 [4, 3] 0 = 500 := by decide

/-! ## Arts. 1140, 1147 y 1159: cuantía de ciertos legados -/

/-- Art. 1140: legada una cosa fungible "señalando el lugar en que ha de
hallarse, se deberá la cantidad que allí se encuentre al tiempo de la muerte
del testador, dado el caso que el testador no haya determinado la cantidad; o
hasta la determinada por el testador, y no más." Salvo que se trate de las
personas del Art. 1135 o que el lugar no forme "una cláusula indivisible" con
el legado: entonces vale la cantidad determinada (numerales 1 y 2). -/
def fungibleDebido (encontrada : Nat) (determinada : Option Nat) (excepcion : Bool) : Nat :=
  match determinada with
  | none => encontrada
  | some q => if excepcion then q else min encontrada q

theorem fungible_no_mas (e q : Nat) : fungibleDebido e (some q) false ≤ q := Nat.min_le_right _ _

/-- Art. 1147: si las agregaciones forman con el predio "un todo que no pueda
dividirse sin grave pérdida, y las agregaciones valieren más que el predio en
su estado anterior, sólo se deberá este segundo valor al legatario. Si valieren
menos, se deberá todo ello al legatario, con el cargo de pagar el valor de las
agregaciones." Valor neto que recibe el legatario. -/
def netoDelLegadoDePredio (valorDelPredio valorDeLasAgregaciones : Nat) : Nat :=
  if valorDelPredio < valorDeLasAgregaciones then valorDelPredio
  else (valorDelPredio + valorDeLasAgregaciones) - valorDeLasAgregaciones

/-- En los dos casos el legatario recibe, neto, lo que valía el predio. -/
theorem legado_de_predio_neto (p a : Nat) : netoDelLegadoDePredio p a = p := by
  unfold netoDelLegadoDePredio
  split <;> omega

/-- Art. 1159: "Si en razón de una deuda determinada se manda pagar más de lo
que ella importa, no se deberá el exceso, a menos que aparezca la intención de
donarlo." -/
def debidoPorLaDeuda (deuda mandado : Nat) (intencionDeDonar : Bool) : Nat :=
  if intencionDeDonar then mandado else min deuda mandado

/-! ## Art. 1161: pensión para la educación -/

/-- Art. 1161: "Si se legare una pensión anual para la educación del
legatario, durará hasta que cumpla dieciocho años, y cesará si muere antes de
cumplir esa edad." -/
def pensionDeEducacionVigente (edad : Nat) (vive : Bool) : Bool := vive && decide (edad < 18)

theorem pension_mientras_es_menor (e : Nat) :
    pensionDeEducacionVigente e true = esMenorDeEdad e := by
  simp only [pensionDeEducacionVigente, esMenorDeEdad, esMayorDeEdad, Bool.true_and]
  by_cases h : 18 ≤ e <;> simp [h] <;> omega

/-! ## Arts. 1170 y 1171: donaciones revocables -/

/-- Art. 1170: "Las donaciones revocables caducan por el mero hecho de morir el
donatario antes que el donante." Art. 1171: se confirman "por el mero hecho de
morir el donante sin haberlas revocado, y sin que haya sobrevenido en el
donatario alguna causa de incapacidad o indignidad". -/
def donacionConfirmada (murioPrimeroElDonatario revocada incapacidadOIndignidad : Bool) : Bool :=
  !murioPrimeroElDonatario && !revocada && !incapacidadOIndignidad

/-! ## Arts. 1175, 1180, 1182, 1187 y 1190: acrecimiento y sustitución -/

/-- Art. 1175: el acrecimiento "no tendrá lugar entre los asignatarios de
distintas partes o cuotas en que el testador haya dividido el objeto
asignado". Art. 1182: "El testador podrá en todo caso prohibir el
acrecimiento." -/
def hayAcrecimiento (mismaParteOCuota prohibido : Bool) : Bool := mismaParteOCuota && !prohibido

/-- A dónde va la porción del asignatario que falta. -/
inductive Destino where
  | transmision
  | sustitucion
  | acrecimiento
  | otrosHerederos
  deriving Repr, DecidableEq

/-- Art. 1190: "El derecho de transmisión excluye al de sustitución y el de
sustitución al de acrecimiento." Art. 1180: "El derecho de transmisión
establecido por el Art. 999, excluye el derecho de acrecer." -/
def destinoDeLaPorcion (transmision haySustituto acrecimiento : Bool) : Destino :=
  if transmision then .transmision
  else if haySustituto then .sustitucion
  else if acrecimiento then .acrecimiento
  else .otrosHerederos

theorem transmision_excluye_acrecer (s a : Bool) :
    destinoDeLaPorcion true s a ≠ .acrecimiento := by
  cases s <;> cases a <;> decide

/-- Art. 1187: "Si se sustituyen recíprocamente tres o más asignatarios, y
falta uno de ellos, la porción de éste se dividirá entre los otros, a prorrata
de los valores de sus respectivas asignaciones." -/
def parteDelSustituto (porcionQueFalta valorPropio sumaDeLosOtros : Nat) : Nat :=
  porcionQueFalta * valorPropio / sumaDeLosOtros

/-- Dos sustitutos que valen 100 y 300 se reparten 400 como 100 y 300. -/
example : parteDelSustituto 400 100 400 = 100 ∧ parteDelSustituto 400 300 400 = 300 := by decide

end LeyesEcuador.CodigoCivil.Testamentos
