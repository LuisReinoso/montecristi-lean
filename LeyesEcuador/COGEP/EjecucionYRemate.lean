import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.CodigoTrabajo.ConflictoColectivo

/-!
# Ejecución, embargo y remate (COGEP, Arts. 363, 366, 372, 373, 375, 377, 379, 390, 393, 399 a 402, 404, 407 a 409, 412 y 413)

Autor: Daniel Sánchez

Los títulos de ejecución, el mandamiento y la oposición, el orden del embargo y el remate en
línea: el aviso, la consignación de las posturas, la base del remate, el pago a plazo, la
calificación, la adjudicación, la quiebra del remate y el pago al acreedor.

El Art. 404 repite para el remate de cualquier ejecución la regla del Art. 495 del Código del
Trabajo para los trabajadores; aquí se prueba que da el mismo depósito. Los montos van en
centavos y los porcentajes se redondean hacia abajo (I-01), salvo la base del remate, que se
compara sin redondear (I-611).
-/

namespace LeyesEcuador.COGEP

/-! ## Art. 363: títulos de ejecución -/

/-- Art. 363: "Son títulos de ejecución los siguientes". -/
inductive TituloDeEjecucion where
  | sentenciaEjecutoriada
  | laudoArbitral
  | actaDeMediacion
  | prendaOReservaDeDominio
  | extranjeroHomologado
  /-- Laudo arbitral expedido en el extranjero: no necesita homologación. -/
  | laudoExtranjero
  | transaccionAprobada
  | transaccionSinProceso
  | conciliacionParcial
  | ordenDePagoMonitoria
  | hipoteca
  | otroDeLaLey
  deriving Repr, DecidableEq

/-- Numeral del Art. 363 de cada título. -/
def TituloDeEjecucion.numeral : TituloDeEjecucion → Nat
  | .sentenciaEjecutoriada => 1
  | .laudoArbitral => 2
  | .actaDeMediacion => 3
  | .prendaOReservaDeDominio => 4
  | .extranjeroHomologado => 5
  | .laudoExtranjero => 5
  | .transaccionAprobada => 6
  | .transaccionSinProceso => 7
  | .conciliacionParcial => 8
  | .ordenDePagoMonitoria => 9
  | .hipoteca => 10
  | .otroDeLaLey => 11

/-- Documentos expedidos en el extranjero que trata el numeral 5. -/
inductive DocumentoExtranjero where
  | sentencia
  | laudoArbitral
  | actaDeMediacion
  deriving Repr, DecidableEq

/-- Art. 363, numeral 5: si un documento extranjero es título de ejecución. La sentencia y el acta de
mediación necesitan homologación. El laudo no: la Corte Constitucional condicionó el numeral en ese
sentido (sentencia 6-22-IN/25, R.O.-S. 47, 7-VII-2025). -/
def extranjeroEsTitulo (d : DocumentoExtranjero) (homologado : Bool) : Option TituloDeEjecucion :=
  match d, homologado with
  | .laudoArbitral, _ => some .laudoExtranjero
  | _, true => some .extranjeroHomologado
  | _, false => none

/-- Sin homologación, el laudo es el único documento extranjero que se ejecuta. -/
theorem sin_homologar_solo_el_laudo (d : DocumentoExtranjero) :
    (extranjeroEsTitulo d false).isSome = true ↔ d = .laudoArbitral := by
  cases d <;> simp [extranjeroEsTitulo]

/-! ## Arts. 366, 372, 373, 375 y 379: mandamiento y oposición -/

/-- Art. 372, numeral 3: el mandamiento ordena "pagar o cumplir con la obligación en el término de
cinco días, bajo prevención que de no hacerlo, se procederá a la ejecución forzosa." Art. 366: en
la obligación de dar especie o cuerpo cierto, el deudor "lo entregue en el término de cinco días."
-/
def terminoParaCumplirElMandamiento : Nat := 5

/-- Art. 373: las causas de oposición al mandamiento de ejecución. -/
inductive CausaDeOposicion where
  | pagoODacion
  | transaccion
  | remision
  | novacion
  | confusion
  | compensacion
  | perdidaDeLaCosa
  | convenioArbitral
  deriving Repr, DecidableEq

/-- Art. 373, numeral 8: "Excepción de existencia de convenio arbitral para los casos del artículo
363 numerales 3, 4, 6, 7 y 10." -/
def admiteConvenioArbitral (t : TituloDeEjecucion) : Bool :=
  [3, 4, 6, 7, 10].contains t.numeral

/-- Art. 373: "La o el deudor únicamente podrá oponerse al mandamiento de ejecución dentro del
término de cinco días señalados en el artículo anterior". Y: "La causa que se invoque deberá estar
debidamente justificada, así como el hecho de haberse producido luego de la ejecutoria de la
sentencia o de la exigibilidad del título de ejecución respectivo." -/
def oposicionAdmisible (t : TituloDeEjecucion) (c : CausaDeOposicion)
    (dentroDelTermino justificada posteriorAlTitulo : Bool) : Bool :=
  dentroDelTermino && justificada && posteriorAlTitulo &&
    (c != .convenioArbitral || admiteConvenioArbitral t)

/-- Contra una sentencia ejecutoriada no cabe alegar convenio arbitral. -/
theorem sentencia_sin_convenio_arbitral (d j p : Bool) :
    oposicionAdmisible .sentenciaEjecutoriada .convenioArbitral d j p = false := by
  cases d <;> cases j <;> cases p <;> rfl

/-- Art. 375: la audiencia de ejecución "deberá llevarse a cabo en el término máximo de quince
días." Art. 379: en el embargo de un crédito, "En el término de tres días o en la audiencia de
ejecución, la o el notificado podrá oponerse fundadamente." -/
def terminoMaximoAudienciaDeEjecucion : Nat := 15

/-- Art. 393: si una parte no asiste, la o el juzgador señala "por una sola vez un nuevo día y hora
para llevarla a cabo en un término máximo de diez días." -/
def terminoNuevaAudienciaDeEjecucion : Nat := 10

/-! ## Arts. 377 y 390: embargo -/

/-- Clases de bienes para el orden del embargo (Art. 377). -/
inductive ClaseDeBien where
  /-- "Del dinero de propiedad de la o del deudor." -/
  | dinero
  /-- "De los bienes hipotecados, prendados o gravados con otra garantía real." -/
  | conGarantiaReal
  /-- "De los bienes sobre los cuales se dictó providencia preventiva." -/
  | conProvidenciaPreventiva
  /-- "De los demás bienes que señale la o el acreedor". -/
  | otro
  deriving Repr, DecidableEq

/-- Art. 377: "El embargo se practicará en el siguiente orden". -/
def ClaseDeBien.orden : ClaseDeBien → Nat
  | .dinero => 1
  | .conGarantiaReal => 2
  | .conProvidenciaPreventiva => 3
  | .otro => 4

/-- Qué clase de bien se embarga primero entre las que el deudor tiene. -/
def primeroAEmbargar : List ClaseDeBien → Option ClaseDeBien
  | [] => none
  | b :: bs =>
    match primeroAEmbargar bs with
    | none => some b
    | some c => if c.orden < b.orden then some c else some b

/-- Si el deudor tiene dinero, el embargo empieza por el dinero. -/
theorem dinero_primero (l : List ClaseDeBien) (h : ClaseDeBien.dinero ∈ l) :
    primeroAEmbargar l = some .dinero := by
  induction l with
  | nil => simp at h
  | cons b bs ih =>
    simp only [primeroAEmbargar]
    rcases List.mem_cons.mp h with rfl | h
    · cases primeroAEmbargar bs with
      | none => rfl
      | some c => cases c <;> rfl
    · rw [ih h]
      cases b <;> rfl

example : primeroAEmbargar [.otro, .conProvidenciaPreventiva, .conGarantiaReal] =
    some .conGarantiaReal := by decide

/-- Art. 390: "Hasta antes del cierre del remate, puede la o el ejecutado liberar los bienes,
consignando el valor que corresponda a la deuda y que conste en el mandamiento de ejecución." -/
def bienesLiberados (remateCerrado : Bool) (consignado deudaDelMandamiento : Centavos) : Bool :=
  !remateCerrado && decide (deudaDelMandamiento ≤ consignado)

/-! ## Arts. 399 a 402 y 404: remate -/

/-- Art. 399: "El aviso del remate deberá ser publicado en la plataforma única de la página web del
Consejo de la Judicatura, con el término de al menos veinte días de anticipación a la fecha del
remate." -/
def avisoDeRemateOportuno (diasHabilesDeAnticipacion : Nat) : Bool :=
  decide (20 ≤ diasHabilesDeAnticipacion)

/-- Art. 399: "En el remate en línea, las o los postores deberán entregar, mediante depósito
bancario o transferencia bancaria electrónica el 10% de la postura realizada. Si la postura
contempla el pago a plazo, se deberá entregar el 15% de la postura realizada." -/
def depositoDePostura (oferta : Centavos) (aPlazo : Bool) : Centavos :=
  porcentaje (if aPlazo then 15 else 10) oferta

/-- Quién hace la postura. -/
inductive Postor where
  /-- Un tercero cualquiera. -/
  | tercero
  /-- La o el acreedor ejecutante. -/
  | acreedor
  /-- Una o un trabajador acreedor. -/
  | trabajador
  deriving Repr, DecidableEq

/-- Art. 404: "La o el acreedor puede hacer postura con la misma libertad que cualquier otra
persona y si no hay tercerías coadyuvantes, podrá imputarla al valor de su crédito sin acompañar
la consignación del 10%." "Las o los trabajadores pueden hacer postura con la misma libertad que
cualquier otra persona, e imputarla al valor de su crédito sin consignar el 10% aunque haya
tercería coadyuvante." "Si el avalúo de los bienes embargados es superior al valor del crédito
materia de la ejecución, consignará el 10% de lo que la oferta exceda al crédito." El último inciso
vale para el acreedor y los trabajadores que imputan su crédito (I-610). -/
def depositoRequerido (postor : Postor) (terceriasCoadyuvantes aPlazo : Bool)
    (avaluo credito oferta : Centavos) : Centavos :=
  let excedente := if credito < avaluo then porcentaje 10 (oferta - credito) else 0
  match postor with
  | .tercero => depositoDePostura oferta aPlazo
  | .acreedor => if terceriasCoadyuvantes then depositoDePostura oferta aPlazo else excedente
  | .trabajador => excedente

/-- El Art. 404 del COGEP da al trabajador el mismo depósito que el Art. 495 del Código del
Trabajo. -/
theorem deposito_trabajador_igual_al_codigo_del_trabajo (t p : Bool) (a c o : Centavos) :
    depositoRequerido .trabajador t p a c o = CodigoTrabajo.depositoDelTrabajadorEnRemate a c o :=
  rfl

/-- El trabajador nunca deposita más que un tercero con la misma postura al contado. -/
theorem trabajador_no_deposita_mas (t : Bool) (a c o : Centavos) :
    depositoRequerido .trabajador t false a c o ≤ depositoRequerido .tercero t false a c o :=
  CodigoTrabajo.trabajador_consigna_menos a c o

/-- Postura al contado de US$ 7.000 por bienes avaluados en US$ 8.000, con un crédito de US$
5.000: un tercero deposita US$ 700, el trabajador US$ 200 y, si hay tercerías coadyuvantes, el
acreedor también US$ 700. -/
example : depositoRequerido .tercero false false (usd 8000) (usd 5000) (usd 7000) = usd 700 ∧
    depositoRequerido .trabajador true false (usd 8000) (usd 5000) (usd 7000) = usd 200 ∧
    depositoRequerido .acreedor true false (usd 8000) (usd 5000) (usd 7000) = usd 700 := by
  decide

/-- La misma postura a plazo exige US$ 1.050 a un tercero. -/
example : depositoRequerido .tercero false true (usd 8000) (usd 5000) (usd 7000) = usd 1050 := by
  decide

/-- Art. 400: "Las posturas presentadas para primer y segundo señalamiento, no podrán ser
inferiores al 100% del avalúo pericial efectuado. A partir del tercer señalamiento se admitirán
posturas que en ningún caso podrán ser inferiores al 75% del avalúo pericial efectuado."
Porcentaje mínimo del avalúo según el señalamiento (1, 2, 3, ...). -/
def porcentajeMinimoDePostura (senalamiento : Nat) : Nat :=
  if senalamiento ≤ 2 then 100 else 75

/-- La postura alcanza la base del remate. Se compara sin redondear (I-611). -/
def posturaAlcanzaLaBase (avaluo oferta : Centavos) (senalamiento : Nat) : Bool :=
  decide (avaluo * porcentajeMinimoDePostura senalamiento ≤ oferta * 100)

/-- La base nunca sube con un nuevo señalamiento. -/
theorem base_no_sube {s t : Nat} (h : s ≤ t) :
    porcentajeMinimoDePostura t ≤ porcentajeMinimoDePostura s := by
  simp only [porcentajeMinimoDePostura]
  split <;> split <;> omega

/-- Lo que alcanza la base en un señalamiento la alcanza en los siguientes. -/
theorem postura_sigue_valiendo {a o s t : Nat} (h : s ≤ t)
    (hp : posturaAlcanzaLaBase a o s = true) : posturaAlcanzaLaBase a o t = true := by
  simp only [posturaAlcanzaLaBase, decide_eq_true_eq] at *
  exact Nat.le_trans (Nat.mul_le_mul_left a (base_no_sube h)) hp

/-- Avalúo de US$ 100.000: en el segundo señalamiento no vale una postura de US$ 99.999; en el
tercero vale una de US$ 75.000 y no una de US$ 74.999,99. -/
example : posturaAlcanzaLaBase (usd 100000) (usd 99999) 2 = false := by decide

example : posturaAlcanzaLaBase (usd 100000) (usd 75000) 3 = true ∧
    posturaAlcanzaLaBase (usd 100000) (usd 75000 - 1) 3 = false := by decide

/-- Art. 401: "En el remate de bienes inmuebles no se admitirán posturas en que se fije plazos que
excedan de cinco años contados desde el día del remate, ni las que no ofrezcan el pago de, por lo
menos, el interés legal, pagadero por anualidades adelantadas." Y: "En el remate de bienes
muebles, todo pago se hará al contado, sin que puedan admitirse ofertas a plazo, a menos que la o
el ejecutante y la o el ejecutado convengan lo contrario." El plazo se da en meses y las tasas en
centésimas de punto. -/
def posturaAPlazoAdmisible (inmueble : Bool) (mesesDePlazo tasaOfrecida tasaLegal : Nat)
    (convienenLasPartes : Bool) : Bool :=
  if inmueble then decide (mesesDePlazo ≤ 60) && decide (tasaLegal ≤ tasaOfrecida)
  else convienenLasPartes

example : posturaAPlazoAdmisible true 60 900 900 false = true := by decide

example : posturaAPlazoAdmisible true 61 900 900 false = false := by decide

example : posturaAPlazoAdmisible false 12 900 900 false = false := by decide

/-- Art. 402: el auto de calificación de posturas "se notificará dentro de las cuarenta y ocho
horas siguientes al de la realización de la audiencia". Concedida la apelación, "la Corte
Provincial fallará en el término de quince días sin ninguna tramitación por el mérito del proceso
y de su fallo no se admitirá recurso alguno." -/
def horasParaNotificarLaCalificacion : Nat := 48

def terminoParaFallarLaApelacionDeLaCalificacion : Nat := 15

/-! ## Arts. 407 a 409 y 412: adjudicación, quiebra del remate y pago -/

/-- Art. 407: "Dentro del término de diez días de ejecutoriado el auto de calificación de posturas,
a la o al postor preferente consignará el valor ofrecido de contado". Art. 408: si no lo hace,
se notifica al postor que sigue "para que consigne, en el término de diez días, la cantidad
ofrecida y así sucesivamente." -/
def terminoParaConsignarElPrecio : Nat := 10

/-- Art. 409: "Se llama quiebra del remate, la diferencia entre el precio aceptado por la o el
postor cuya oferta se declaró preferente y el ofrecido por la o el postor a quien se adjudique lo
rematado." -/
def quiebraDelRemate (precioPreferente precioAdjudicado : Centavos) : Centavos :=
  precioPreferente - precioAdjudicado

/-- Art. 408: el postor que no consigna "pagará las costas y la quiebra del remate ocasionadas por
la falta de pago, con la cantidad que haya consignado al tiempo de hacer la postura y si falta con
otros bienes." Da (lo que sale del depósito, lo que se cobra en otros bienes). -/
def cargoAlPostorQueNoConsigna (deposito costas precioPreferente precioAdjudicado : Centavos) :
    Centavos × Centavos :=
  let deuda := costas + quiebraDelRemate precioPreferente precioAdjudicado
  (min deposito deuda, deuda - min deposito deuda)

/-- El postor responde exactamente por las costas y la quiebra. -/
theorem cargo_completo (d c p q : Centavos) :
    (cargoAlPostorQueNoConsigna d c p q).1 + (cargoAlPostorQueNoConsigna d c p q).2 =
      c + quiebraDelRemate p q :=
  Nat.add_sub_of_le (Nat.min_le_right d _)

/-- Postura preferente de US$ 90.000 que no se consigna; se adjudica al siguiente por US$ 85.000,
con US$ 1.000 de costas. El depósito de US$ 9.000 cubre los US$ 6.000. -/
example : cargoAlPostorQueNoConsigna (usd 9000) (usd 1000) (usd 90000) (usd 85000) =
    (usd 6000, 0) := by decide

/-- Art. 412: "De la cantidad que se consigne por el precio de la cosa rematada, se pagará a la o
al acreedor inmediatamente los valores que se le adeuden en concepto del principal de su crédito,
intereses, indemnizaciones y costas. El sobrante se entregará a la o al deudor". Da (al acreedor,
al deudor). -/
def repartoDelPrecio (precio principal intereses indemnizaciones costas : Centavos) :
    Centavos × Centavos :=
  let adeudado := principal + intereses + indemnizaciones + costas
  (min precio adeudado, precio - min precio adeudado)

/-- El precio se reparte entero entre acreedor y deudor. -/
theorem precio_se_reparte_entero (p a b c d : Centavos) :
    (repartoDelPrecio p a b c d).1 + (repartoDelPrecio p a b c d).2 = p :=
  Nat.add_sub_of_le (Nat.min_le_left p _)

/-- Al acreedor nunca se le paga más de lo que se le debe. -/
theorem acreedor_no_cobra_de_mas (p a b c d : Centavos) :
    (repartoDelPrecio p a b c d).1 ≤ a + b + c + d :=
  Nat.min_le_right p _

example : repartoDelPrecio (usd 85000) (usd 60000) (usd 5000) 0 (usd 1000) =
    (usd 66000, usd 19000) := by decide

/-- Providencias del remate. -/
inductive ProvidenciaDelRemate where
  | autoDeCalificacionDePostura
  | autoDeAdjudicacion
  | otra
  deriving Repr, DecidableEq

/-- Art. 413: "Serán apelables exclusivamente el auto de calificación de postura y el auto de
adjudicación." -/
def apelableEnElRemate : ProvidenciaDelRemate → Bool
  | .otra => false
  | _ => true

end LeyesEcuador.COGEP
