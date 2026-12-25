import LeyesEcuador.CodigoCivil.CivilPago

/-!
# Prelación de créditos (Código Civil, Arts. 2367 a 2391)

Autor: Daniel Sánchez

> No habiendo lo necesario para satisfacerlos íntegramente, preferirán unos a otros, en el orden de su
> numeración, cualquiera que sea su fecha. Los comprendidos en cada número concurrirán a prorrata.

Los montos están en centavos y se redondean hacia abajo (I-01). La cita es del Art. 2375.

Lean prueba que el concurso nunca paga más que los bienes, que las hipotecas quedan intactas si los demás
bienes cubren la primera clase (Art. 2380), que el déficit repartido entre varias fincas nunca se duplica
y que leer el Art. 2388 como un orden nuevo dentro de la primera clase daría un círculo (I-1540).
-/

namespace LeyesEcuador.CodigoCivil.Prelacion

open LeyesEcuador.CodigoCivil

/-! ## Arts. 2367 y 2368: bienes del deudor -/

/-- Lo que está en poder del deudor. -/
inductive BienDelDeudor where
  /-- Suyo, presente o futuro; dice si es de los no embargables del Art. 1634 o de otra ley. -/
  | propio (noEmbargable : Bool)
  /-- Especie identificable de otra persona. -/
  | ajenoIdentificable
  /-- Usufructo legal de la sociedad conyugal o de los padres. -/
  | usufructoLegal
  | derechoDeUsoOHabitacion
  /-- Derecho del deudor como usufructuario, prendario o con retención, arrendador o arrendatario. -/
  | derechoSobreCosaAjena
  deriving DecidableEq, Repr

/-- Art. 2367: el acreedor cobra "en todos los bienes raíces o muebles del deudor, sean presentes o futuros, exceptuándose solamente los no
embargables, designados en el Art. 1634 y los demás casos previstos en la ley." Art. 2368: sobre las especies ajenas "conservarán sus derechos los
respectivos dueños", y en los derechos del deudor sobre ellas "podrán subrogarse los acreedores." "Sin embargo, no será embargable el usufructo
legal, sea de la sociedad conyugal o de los padres sobre los bienes de los hijos, ni tampoco los derechos reales de uso o de habitación." -/
def respondePorLasDeudas : BienDelDeudor → Bool
  | .propio noEmbargable => !noEmbargable
  | .derechoSobreCosaAjena => true
  | .ajenoIdentificable | .usufructoLegal | .derechoDeUsoOHabitacion => false

/-! ## Arts. 2369 y 2370: actos del deudor -/

/-- Un acto del deudor insolvente. -/
structure ActoDelDeudor where
  /-- Posterior a la cesión de bienes o a la apertura del concurso. -/
  posteriorAlConcurso : Bool
  /-- Contrato oneroso, hipoteca, prenda, anticresis o patrimonio familiar (Art. 2370, numeral 1). -/
  delNumeralUno : Bool
  perjudicaALosAcreedores : Bool
  malaFeDelDeudor : Bool
  malaFeDelAdquirente : Bool
  /-- Meses desde la fecha del acto. -/
  meses : Nat
  deriving DecidableEq, Repr

inductive SuerteDelActo where
  | nulo
  | rescindible
  | firme
  deriving DecidableEq, Repr

/-- Art. 2369: "Son nulos todos los actos ejecutados por el deudor relativamente a los bienes de que ha hecho cesión, o de que se ha abierto
concurso a los acreedores." Art. 2370: antes, se rescinden los onerosos y las garantías "estando de mala fe el otorgante y el adquirente, esto
es, conociendo ambos el mal estado de los negocios del primero"; los demás, "probándose la mala fe del deudor y el perjuicio de los
acreedores"; y las acciones "expiran en un año, contado desde la fecha del acto o contrato." -/
def suerteDelActo (a : ActoDelDeudor) : SuerteDelActo :=
  if a.posteriorAlConcurso then .nulo
  else if a.perjudicaALosAcreedores && a.malaFeDelDeudor && (!a.delNumeralUno || a.malaFeDelAdquirente) &&
    decide (a.meses < 12) then .rescindible
  else .firme

/-- La donación se rescinde aunque el donatario no supiera nada; la venta, no. -/
example : suerteDelActo ⟨false, false, true, true, false, 11⟩ = .rescindible ∧
    suerteDelActo ⟨false, true, true, true, false, 11⟩ = .firme ∧
    suerteDelActo ⟨false, true, true, true, true, 12⟩ = .firme := by decide

/-! ## Arts. 2372 a 2374 y 2388: clases y números -/

/-- Las cinco clases de créditos. -/
inductive Clase where
  | primera
  | segunda
  | tercera
  | cuarta
  | quinta
  deriving DecidableEq, Repr

inductive Causa where
  | privilegio
  | hipoteca
  deriving DecidableEq, Repr

/-- Art. 2372: "Las causas de preferencia son solamente el privilegio y la hipoteca." Art. 2373: "Gozan de privilegio los créditos de la primera,
segunda y cuarta clase." Art. 2379: "La tercera clase de créditos comprende los hipotecarios." Art. 2389: "La quinta clase comprende los créditos
que no gozan de preferencia." -/
def causaDePreferencia : Clase → Option Causa
  | .primera | .segunda | .cuarta => some .privilegio
  | .tercera => some .hipoteca
  | .quinta => none

/-- Los créditos de la primera clase, por su número en el Art. 2374. -/
inductive Primera where
  | costasJudiciales
  | funerales
  | ultimaEnfermedad
  | peculado
  | laboral
  | alimentosDeMenores
  | seguridadSocial
  | otrosDelEstado
  | subsistencia
  deriving DecidableEq, Repr

/-- Art. 2374: "La primera clase de créditos comprende los que nacen de las causas que enseguida se enumeran". Numeral 1: "Las costas judiciales
que se causen en el interés común de los acreedores"; 2: "Las expensas necesarias para los funerales del deudor difunto"; 3: "Los gastos de la
enfermedad de que haya fallecido el deudor"; 4: los del Estado contra sentenciados por peculado; 5: "Todo lo que deba por ley el empleador al
trabajador por razón del trabajo"; 6: "Los créditos de alimentos a favor de menores"; 7: "Los derechos del Instituto Ecuatoriano de Seguridad
Social"; 8: los demás del Estado que consten en leyes especiales; 9: "Los artículos necesarios de subsistencia suministrados al deudor y su
familia durante los últimos tres meses." -/
def numero : Primera → Nat
  | .costasJudiciales => 1
  | .funerales => 2
  | .ultimaEnfermedad => 3
  | .peculado => 4
  | .laboral => 5
  | .alimentosDeMenores => 6
  | .seguridadSocial => 7
  | .otrosDelEstado => 8
  | .subsistencia => 9

/-- Art. 2374, numeral 3: "Si la enfermedad hubiera durado más de seis meses, fijará el juez según las circunstancias, la cantidad hasta la cual se
extienda la preferencia". Meses completos de enfermedad y si pasó algún día más. -/
def gastoDeEnfermedadPreferente (gasto mesesCompletos : Nat) (algunDiaMas : Bool) (fijadoPorElJuez : Nat) : Nat :=
  if decide (6 < mesesCompletos) || (mesesCompletos == 6 && algunDiaMas) then min gasto fijadoPorElJuez else gasto

example : gastoDeEnfermedadPreferente (usd 9000) 6 false (usd 4000) = usd 9000 ∧
    gastoDeEnfermedadPreferente (usd 9000) 6 true (usd 4000) = usd 4000 ∧
    gastoDeEnfermedadPreferente (usd 9000) 7 false (usd 4000) = usd 4000 := by decide

/-- Art. 2374, numeral 9: solo los "últimos tres meses", y el juez puede "tasar este cargo, si le pareciere exagerado." Suministros por mes, del más
reciente al más antiguo. -/
def subsistenciaPreferente (porMes : List Nat) (tasacion : Option Nat) : Nat :=
  let total := (porMes.take 3).sum
  min total (tasacion.getD total)

example : subsistenciaPreferente [100, 200, 300, 400] none = 600 ∧ subsistenciaPreferente [100, 200, 300] (some 450) = 450 := by
  decide

/-- Créditos del Estado o de sus instituciones. El numeral 8 no se ordena por dentro (I-1541). -/
def esPublico : Primera → Bool
  | .peculado | .seguridadSocial | .otrosDelEstado => true
  | _ => false

/-- Art. 2388: "No se reconocen otras causas de preferencia que las indicadas en la ley. Con relación a los créditos públicos no hay más derechos
preferentes que la hipoteca, la prenda, la pensión alimenticia y lo que se deba a los trabajadores". Dentro de la primera clase sigue mandando el
número (Art. 2375); lo que añade es que el crédito público no pasa por delante de la hipoteca ni de la prenda (I-1540). -/
def alcanzaAPrendaEHipoteca (p : Primera) : Bool := !esPublico p

/-- La lectura descartada: entre un crédito público y otro que no lo es, solo pasan antes los alimentos y lo laboral. -/
def lecturaDescartada (a b : Primera) : Bool :=
  let nombrado (p : Primera) := p == .alimentosDeMenores || p == .laboral
  if esPublico b && !esPublico a then nombrado a
  else if esPublico a && !esPublico b then !nombrado b
  else decide (numero a < numero b)

/-- Con ella las costas van antes que lo laboral, lo laboral antes que el tributo y el tributo antes que las costas: no hay orden de pago. -/
theorem la_lectura_descartada_es_circular :
    lecturaDescartada .costasJudiciales .laboral = true ∧ lecturaDescartada .laboral .otrosDelEstado = true ∧
      lecturaDescartada .otrosDelEstado .costasJudiciales = true := by decide

/-! ## Arts. 2371, 2375, 2389 y 2391: pagar -/

/-- Pago en orden: cada crédito cobra de lo que dejó el anterior. -/
def pagarEnOrden : Nat → List Nat → List Nat
  | _, [] => []
  | fondo, c :: cs => min fondo c :: pagarEnOrden (fondo - c) cs

theorem suma_en_orden (f : Nat) (cs : List Nat) : (pagarEnOrden f cs).sum = min f cs.sum := by
  induction cs generalizing f with
  | nil => simp [pagarEnOrden]
  | cons c cs ih =>
    simp only [pagarEnOrden, List.sum_cons, ih]
    omega

theorem alcanza_para_todos (f : Nat) (cs : List Nat) (h : cs.sum ≤ f) : pagarEnOrden f cs = cs := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.sum_cons] at h
    simp only [pagarEnOrden, ih (f - c) (by omega)]
    congr 1
    omega

/-- Art. 2371: se paga "íntegramente, si fueren suficientes los bienes, y en caso de no serlo, a prorrata". Art. 2375: "Los comprendidos en cada número
concurrirán a prorrata." Art. 2389: los de la quinta "se pagarán a prorrata con el sobrante de la masa concursada, sin consideración a su
fecha." -/
def aProrrata (fondo : Nat) (creditos : List Nat) : List Nat :=
  if creditos.sum ≤ fondo then creditos else repartir fondo creditos

theorem prorrata_no_pasa_del_fondo (f : Nat) (cs : List Nat) : (aProrrata f cs).sum ≤ f := by
  simp only [aProrrata]
  split
  · assumption
  · exact repartir_sum_le f cs

example : aProrrata (usd 300) [usd 400, usd 200] = [usd 200, usd 100] ∧ aProrrata (usd 700) [usd 400, usd 200] = [usd 400, usd 200] := by
  decide

/-- Art. 2371: se venden bienes "hasta el valor de sus créditos, inclusos los intereses y los costos de la cobranza". Art. 2391: los intereses "se
cubrirán con la preferencia que corresponda a sus respectivos capitales": entran en el mismo renglón. -/
def creditoConAccesorios (capital intereses costos : Nat) : Nat := capital + intereses + costos

/-! ## Arts. 2376 y 2378: segunda clase -/

/-- Quién tiene el efecto en su poder. -/
inductive Segunda where
  /-- Hotel; si los efectos siguen en él. -/
  | hotelero (permanecenEnElHotel : Bool)
  /-- Transportista; si los tiene él o sus agentes y si se probó que no son del deudor. -/
  | acarreador (enSuPoder noSonDelDeudor : Bool)
  | prendario
  deriving DecidableEq, Repr

/-- Art. 2376: el hotelero prefiere sobre los efectos "mientras permanezcan en él y hasta el valor de lo que se deba por alojamiento, expensas y
daños"; el acarreador, sobre los que tenga en su poder "con tal que dichos efectos sean de propiedad del deudor", lo que "Se presume"; y el tercero es
"El acreedor prendario sobre la prenda." Lo que cobra con preferencia sobre la especie. -/
def preferenteSobreLaEspecie (s : Segunda) (valorDeLaEspecie debido : Nat) : Nat :=
  let hay := match s with
    | .hotelero permanecen => permanecen
    | .acarreador enSuPoder noSonDelDeudor => enSuPoder && !noSonDelDeudor
    | .prendario => true
  if hay then min valorDeLaEspecie debido else 0

/-- Art. 2378: los créditos de la segunda clase excluyen a los de la primera, "pero si fueren insuficientes los demás bienes para satisfacer los créditos
de la primera clase, tendrán éstos la preferencia en cuanto al déficit". Lo que cobra la segunda clase: el déficit es el de los créditos que alcanzan a
la prenda (I-1540). -/
def cobraLaSegunda (valorDeLaEspecie deficitDeLaPrimera debido : Nat) : Nat :=
  min (valorDeLaEspecie - deficitDeLaPrimera) debido

theorem sin_deficit_cobra_primero (v d : Nat) : cobraLaSegunda v 0 d = preferenteSobreLaEspecie .prendario v d := rfl

example : cobraLaSegunda (usd 1000) 0 (usd 900) = usd 900 ∧ cobraLaSegunda (usd 1000) (usd 400) (usd 900) = usd 600 := by decide

/-! ## Arts. 2379 a 2381: tercera clase -/

/-- Una hipoteca sobre la finca. -/
structure HipotecaInscrita where
  fecha : Nat
  /-- Orden de inscripción dentro del mismo día. -/
  orden : Nat
  monto : Nat
  deriving DecidableEq, Repr

/-- Art. 2379: se paga "según el orden de las fechas de sus hipotecas. Las hipotecas de una misma fecha que gravan una misma finca preferirán unas a
otras, en el orden de su inscripción." -/
def vaAntes (a b : HipotecaInscrita) : Bool :=
  decide (a.fecha < b.fecha) || (a.fecha == b.fecha && decide (a.orden < b.orden))

/-- Art. 2379: "En este concurso se pagarán primeramente las costas judiciales causadas en él." Las hipotecas van ya en su orden. -/
def concursoParticular (finca costas : Nat) (hipotecas : List HipotecaInscrita) : List Nat :=
  (pagarEnOrden (finca - costas) (hipotecas.map (·.monto)))

/-- Finca de US$ 50.000, 2.000 de costas y dos hipotecas de 40.000: la segunda cobra 8.000. -/
example : concursoParticular (usd 50000) (usd 2000) [⟨1, 1, usd 40000⟩, ⟨1, 2, usd 40000⟩] = [usd 40000, usd 8000] ∧
    vaAntes ⟨1, 1, usd 40000⟩ ⟨1, 2, usd 40000⟩ = true := by decide

/-- Art. 2380: el déficit de la primera clase "se dividirá entonces entre las fincas hipotecadas, a proporción de los valores de éstas". -/
def deficitPorFinca (deficit : Nat) (valores : List Nat) : List Nat := repartir deficit valores

theorem el_deficit_no_se_duplica (d : Nat) (v : List Nat) : (deficitPorFinca d v).sum ≤ d := repartir_sum_le d v

example : deficitPorFinca (usd 9000) [60000, 30000] = [usd 6000, usd 3000] := by decide

/-- Art. 2380: la primera clase no se extiende a las fincas hipotecadas "sino en el caso de no poder pagarse en su totalidad con los otros bienes del
deudor, salvo lo dispuesto en el numeral 5o. del Art. 2374", que da a lo laboral "preferencia aún a los hipotecarios". ¿Puede ir ya contra la
finca? -/
def puedeIrContraLaFinca (p : Primera) (hayDeficit : Bool) : Bool :=
  p == .laboral || (alcanzaAPrendaEHipoteca p && hayDeficit)

example : puedeIrContraLaFinca .laboral false = true ∧ puedeIrContraLaFinca .funerales false = false ∧
    puedeIrContraLaFinca .funerales true = true ∧ puedeIrContraLaFinca .otrosDelEstado true = false := by decide

/-- Art. 2381: los hipotecarios ejecutan sin esperar el concurso general; "bastará que consignen o afiancen una cantidad prudencial para el pago de los
créditos de la primera clase", "y que restituyan a la masa lo que sobrare después de satisfechas sus acciones." -/
def restituyenALaMasa (producto cobrado : Nat) : Nat := producto - cobrado

/-! ## Arts. 2382, 2383, 2386 y 2387: cuarta clase -/

/-- Crédito de la cuarta clase. Art. 2382: "Los de los hijos de familia por los bienes de su propiedad que fueren administrados por el padre, o por la
madre en su caso" y "Los de las personas que están bajo tutela o curaduría, contra sus respectivos tutores o curadores." Días numerados. -/
inductive Cuarta where
  /-- Art. 2382, numeral 1: del hijo contra los padres que administraron sus bienes; día en que nació. -/
  | hijoDeFamilia (nacimiento : Nat)
  /-- Art. 2382, numeral 2: del pupilo contra su guardador; día del discernimiento. -/
  | pupilo (discernimiento : Nat)
  deriving DecidableEq, Repr

/-- Art. 2383: prefieren unos a otros "según las fechas de sus causas": "La del nacimiento del hijo en el caso del numeral 1o. La del discernimiento de
la tutela o curaduría, en los del numeral 2o." -/
def fechaDeLaCausa : Cuarta → Nat
  | .hijoDeFamilia n => n
  | .pupilo d => d

def prefiereEnLaCuarta (a b : Cuarta) : Bool := decide (fechaDeLaCausa a < fechaDeLaCausa b)

/-- Da igual que sea hijo o pupilo: cuenta la fecha. -/
example : prefiereEnLaCuarta (.pupilo 100) (.hijoDeFamilia 200) = true ∧
    prefiereEnLaCuarta (.hijoDeFamilia 50) (.pupilo 100) = true := by decide

/-- Art. 2387: las preferencias de la primera y la cuarta clase sobre los bienes del difunto pasan a los del heredero, "salvo que éste haya aceptado con
beneficio de inventario, o que los acreedores gocen del beneficio de separación; pues en ambos casos afectarán solamente los bienes inventariados o
separados." Valor afectado. -/
def afectadoEnElHeredero (inventariados propios : Nat) (beneficioDeInventario beneficioDeSeparacion : Bool) : Nat :=
  if beneficioDeInventario || beneficioDeSeparacion then inventariados else inventariados + propios

/-! ## Arts. 2386 y 2390: el concurso completo -/

/-- Un concurso con una sola finca hipotecada. -/
structure Concurso where
  /-- Bienes sin prenda ni hipoteca. -/
  libres : Nat
  finca : Nat
  /-- Créditos de la primera clase, en el orden de su número: total de cada número. -/
  primera : List (Primera × Nat)
  /-- Hipotecas en su orden. -/
  hipotecas : List Nat
  /-- Cuarta clase, por la fecha de su causa. -/
  cuarta : List Nat
  quinta : List Nat
  deriving DecidableEq, Repr

structure Pagos where
  /-- Lo que cobra cada número de la primera clase de los bienes libres. -/
  primeraConLibres : List Nat
  /-- Lo que cobra de la finca. -/
  primeraConLaFinca : List Nat
  hipotecas : List Nat
  /-- Lo que los créditos públicos cobran de lo que sobra de la finca. -/
  publicosConElSobrante : List Nat
  cuarta : List Nat
  /-- La quinta clase; los dos últimos son los déficit de las hipotecas y de la cuarta clase. -/
  quinta : List Nat
  deriving DecidableEq, Repr

/-- Lo que falta a cada número, separado según alcance o no a la finca. -/
def faltantes (primera : List (Primera × Nat)) (pagado : List Nat) (publicos : Bool) : List Nat :=
  List.zipWith (fun c p => if esPublico c.1 == publicos then c.2 - p else 0) primera pagado

/-- Art. 2380: la primera clase cobra de los bienes libres y su déficit va a la finca antes que las hipotecas. Art. 2386: la cuarta clase cobra "después de
pagados los créditos de las tres primeras clases, de cualquiera fecha que éstos sean." Art. 2390: los preferentes que no se paguen "pasarán por el
déficit a la lista de los créditos de la quinta clase, con los cuales concurrirán a prorrata." -/
def liquidar (c : Concurso) : Pagos :=
  let p1 := pagarEnOrden c.libres (c.primera.map (·.2))
  let p1f := pagarEnOrden c.finca (faltantes c.primera p1 false)
  let quedaFinca := c.finca - p1f.sum
  let p3 := pagarEnOrden quedaFinca c.hipotecas
  let masa := (c.libres - p1.sum) + (quedaFinca - p3.sum)
  let p1p := pagarEnOrden masa (faltantes c.primera p1 true)
  let masa4 := masa - p1p.sum
  let p4 := pagarEnOrden masa4 c.cuarta
  let p5 := aProrrata (masa4 - p4.sum) (c.quinta ++ [c.hipotecas.sum - p3.sum, c.cuarta.sum - p4.sum])
  ⟨p1, p1f, p3, p1p, p4, p5⟩

def totalPagado (p : Pagos) : Nat :=
  p.primeraConLibres.sum + p.primeraConLaFinca.sum + p.hipotecas.sum + p.publicosConElSobrante.sum + p.cuarta.sum + p.quinta.sum

/-- El concurso nunca paga más que los bienes. -/
theorem no_paga_mas_que_los_bienes (c : Concurso) : totalPagado (liquidar c) ≤ c.libres + c.finca := by
  simp only [totalPagado, liquidar]
  have h1 := suma_en_orden c.libres (c.primera.map (·.2))
  generalize pagarEnOrden c.libres (c.primera.map (·.2)) = p1 at *
  have h2 := suma_en_orden c.finca (faltantes c.primera p1 false)
  generalize pagarEnOrden c.finca (faltantes c.primera p1 false) = p1f at *
  have h3 := suma_en_orden (c.finca - p1f.sum) c.hipotecas
  generalize pagarEnOrden (c.finca - p1f.sum) c.hipotecas = p3 at *
  generalize hm : (c.libres - p1.sum) + (c.finca - p1f.sum - p3.sum) = masa at *
  have h4 := suma_en_orden masa (faltantes c.primera p1 true)
  generalize pagarEnOrden masa (faltantes c.primera p1 true) = p1p at *
  have h5 := suma_en_orden (masa - p1p.sum) c.cuarta
  generalize pagarEnOrden (masa - p1p.sum) c.cuarta = p4 at *
  have h6 := prorrata_no_pasa_del_fondo (masa - p1p.sum - p4.sum)
    (c.quinta ++ [c.hipotecas.sum - p3.sum, c.cuarta.sum - p4.sum])
  omega

theorem sin_faltantes (l : List (Primera × Nat)) (b : Bool) : (faltantes l (l.map (·.2)) b).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [faltantes, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split <;> simp

/-- Art. 2380: si los bienes libres cubren la primera clase, la finca paga primero las hipotecas. -/
theorem hipotecas_intactas (c : Concurso) (h : (c.primera.map (·.2)).sum ≤ c.libres) :
    (liquidar c).hipotecas = pagarEnOrden c.finca c.hipotecas := by
  simp only [liquidar]
  rw [alcanza_para_todos _ _ h, suma_en_orden, sin_faltantes]
  simp

/-- Bienes libres de US$ 10.000 y una finca de 50.000. Se deben 8.000 a trabajadores y 6.000 de tributos, una hipoteca de 45.000, 3.000 a un hijo y
7.000 comunes. Lo laboral cobra entero; los tributos cobran 2.000 de los bienes libres y 4.000 de lo que sobra de la finca tras la hipoteca; el
hijo recibe los 1.000 que quedan. -/
example : liquidar ⟨usd 10000, usd 50000, [(.laboral, usd 8000), (.otrosDelEstado, usd 6000)], [usd 45000], [usd 3000], [usd 7000]⟩ =
    ⟨[usd 8000, usd 2000], [0, 0], [usd 45000], [0, usd 4000], [usd 1000], [0, 0, 0]⟩ := by decide

/-- Sin bienes libres, lo laboral sale de la finca antes que la hipoteca, y el déficit de esta concurre con los créditos comunes. -/
example : liquidar ⟨0, usd 50000, [(.laboral, usd 8000)], [usd 45000], [], [usd 7000]⟩ =
    ⟨[0], [usd 8000], [usd 42000], [0], [], [0, 0, 0]⟩ := by decide

end LeyesEcuador.CodigoCivil.Prelacion
