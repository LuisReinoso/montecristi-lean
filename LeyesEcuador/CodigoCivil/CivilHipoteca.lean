import LeyesEcuador.CodigoCivil.CivilFianza

/-!
# Hipoteca y anticresis (Código Civil, Arts. 2310 a 2346)

Autor: Daniel Sánchez

> pero no se extenderá en ningún caso a más del duplo del valor conocido o presunto de la obligación
> principal, aunque así se haya estipulado.

Los montos están en centavos y se redondean hacia abajo (I-01). Los días van numerados.

Lean prueba que la fecha de la hipoteca es siempre la de su inscripción (Arts. 2312, 2314 y 2315), que
hipotecar por deuda ajena no obliga con los demás bienes si no se pactó (Arts. 2316 y 2332), que la hipoteca
nunca pasa del doble de la deuda (Art. 2333) y que los frutos de la anticresis se imputan como un pago (Art.
2344 con el Art. 1611).
-/

namespace LeyesEcuador.CodigoCivil.Hipoteca

open LeyesEcuador.CodigoCivil

/-! ## Arts. 2310 a 2316: constitución y fecha -/

/-- Art. 2310: "cada una de las cosas hipotecadas a una deuda y cada parte de ellas están obligadas al pago de toda la deuda y de cada
parte de ella." Lo que se puede cobrar con cada finca, según su valor, mientras quede saldo. -/
def cobrableConCadaFinca (saldo : Nat) (fincas : List Nat) : List Nat := fincas.map (min saldo)

/-- Pagada la mitad de la deuda, las dos fincas siguen obligadas por todo el saldo. -/
example : cobrableConCadaFinca (usd 5000) [usd 8000, usd 3000] = [usd 5000, usd 3000] := by decide

/-- Cómo se constituyó. -/
structure Constitucion where
  /-- Art. 2311: "por escritura pública, o constituirse por mandato de la ley". -/
  escrituraPublica : Bool
  porMandatoDeLaLey : Bool
  /-- Día de la inscripción en el registro correspondiente; si el contrato es extranjero, en el del cantón donde están los bienes. -/
  inscripcion : Option Nat
  /-- Art. 2316: capaz de enajenar los bienes, con los requisitos de la enajenación. -/
  constituyentePuedeEnajenar : Bool
  /-- Art. 2315: día en que se cumple la condición suspensiva o llega el día inicial; `none` si es pura. -/
  suspendidaHasta : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 2312: "La hipoteca deberá, además, ser inscrita en el registro correspondiente. Sin este requisito, no tendrá valor alguno, ni se
contará su fecha sino desde la inscripción." Art. 2314: validada una hipoteca con nulidad relativa, su fecha "será siempre la fecha de la
inscripción." Art. 2315: cumplida la condición o llegado el día, "su fecha será la misma de la inscripción." -/
def fecha (c : Constitucion) : Option Nat :=
  if (c.escrituraPublica || c.porMandatoDeLaLey) && c.constituyentePuedeEnajenar then c.inscripcion else none

/-- Art. 2315: bajo condición suspensiva o desde día cierto "no valdrá sino desde que se cumpla la condición o desde que llegue el día".
Art. 2313: los contratos celebrados en nación extranjera valen "con tal que se inscriban en el registro del cantón donde dichos bienes
existan." -/
def vale (c : Constitucion) (hoy : Nat) : Bool :=
  (fecha c).any (decide <| · ≤ hoy) && (c.suspendidaHasta.getD 0 ≤ hoy)

/-- La condición retrasa el valor de la hipoteca, no su fecha. -/
theorem la_condicion_no_cambia_la_fecha (c : Constitucion) (d : Option Nat) :
    fecha { c with suspendidaHasta := d } = fecha c := rfl

example : vale ⟨true, false, some 10, true, some 30⟩ 20 = false ∧ vale ⟨true, false, some 10, true, some 30⟩ 30 = true ∧
    fecha ⟨true, false, some 10, true, some 30⟩ = some 10 ∧ vale ⟨true, false, none, true, none⟩ 99 = false := by decide

/-- Art. 2316: por la hipoteca en seguridad de deuda ajena "no habrá acción personal contra el dueño, si éste no se ha sometido
expresamente a ella." Art. 2332: "no se entenderá obligado personalmente, si no se hubiere estipulado." Lo que se le puede cobrar al dueño:
con la finca y con sus demás bienes. -/
def cobrableAlDueño (deuda valorDeLaFinca : Nat) (deudaPropia seObligoPersonalmente : Bool) : Nat :=
  if deudaPropia || seObligoPersonalmente then deuda else min deuda valorDeLaFinca

theorem por_deuda_ajena_solo_la_finca (d v : Nat) : cobrableAlDueño d v false false ≤ v := Nat.min_le_right d v

example : cobrableAlDueño (usd 50000) (usd 30000) false false = usd 30000 ∧
    cobrableAlDueño (usd 50000) (usd 30000) false true = usd 50000 := by decide

/-! ## Arts. 2319 a 2325: sobre qué recae -/

/-- Art. 2319: dividida la cosa común, la hipoteca de la cuota "afectará solamente los bienes que en razón de dicha cuota se adjudiquen, si
fueren hipotecables. Si no lo fueren, caducará la hipoteca." Subsiste sobre los de los otros "si éstos consintieren en ello, y así
constare por escritura pública". Valor que queda gravado. -/
def gravadoTrasLaDivision (adjudicadoHipotecable adjudicadoALosQueConsienten : Nat) : Nat :=
  adjudicadoHipotecable + adjudicadoALosQueConsienten

/-- Al comunero le tocó solo dinero y nadie más consiente: la hipoteca caduca. -/
example : gravadoTrasLaDivision 0 0 = 0 := by decide

/-- Bien que se quiere hipotecar. -/
inductive Bien where
  | raizEnPropiedad
  | raizEnUsufructo
  | nave
  /-- Art. 2321: inmueble futuro; dice si el deudor ya lo adquirió. -/
  | inmuebleFuturo (yaAdquirido : Bool)
  | muebleOtro
  deriving DecidableEq, Repr

/-- Art. 2320: la hipoteca cabe solo "sobre bienes raíces que se posean en propiedad o usufructo, o sobre naves." Art. 2321: la de bienes
futuros da solo el derecho de inscribirla "en cuanto a los inmuebles que el deudor adquiera en lo sucesivo y a medida que los
adquiera." ¿Se puede inscribir hoy? -/
def inscribible : Bien → Bool
  | .raizEnPropiedad | .raizEnUsufructo | .nave => true
  | .inmuebleFuturo y => y
  | .muebleOtro => false

/-- Lo que rodea a la finca hipotecada. -/
inductive Extension where
  /-- Art. 2322: mueble que por accesión se reputa inmueble; dice si ya pertenece a un tercero. -/
  | muebleInmovilizado (deUnTercero : Bool)
  /-- Art. 2323. -/
  | aumentosYMejoras
  /-- Art. 2324. -/
  | arriendosDevengados
  /-- Art. 2324. -/
  | indemnizacionDelSeguro
  /-- Art. 2325, en la hipoteca de un usufructo. -/
  | frutosPercibidos
  /-- Art. 2325, en la de minas y canteras. -/
  | mineralSeparadoDelSuelo
  deriving DecidableEq, Repr

/-- Art. 2322: alcanza a los muebles por accesión, "pero deja de afectarlos desde que pertenecen a terceros." Art. 2323: "se extiende a todos
los aumentos y mejoras que reciba la cosa hipotecada." Art. 2324: y "a las pensiones devengadas por el arrendamiento de los bienes
hipotecados, y a la indemnización debida por los aseguradores". Art. 2325: "no se extiende a los frutos percibidos, ni a las sustancias
minerales una vez separadas del suelo." -/
def seExtiendeA : Extension → Bool
  | .muebleInmovilizado tercero => !tercero
  | .aumentosYMejoras | .arriendosDevengados | .indemnizacionDelSeguro => true
  | .frutosPercibidos | .mineralSeparadoDelSuelo => false

/-! ## Arts. 2328 a 2330: persecución de la finca -/

/-- Art. 2328: abandonada la finca al acreedor, el dueño la recobra mientras no se consume la adjudicación, "pagando la cantidad a que
estuviere obligada la finca, y además las costas y gastos que este abandono hubiere causado al acreedor." -/
def precioPorRecobrarla (adjudicacionConsumada : Bool) (obligacion gastos : Nat) : Option Nat :=
  if adjudicacionConsumada then none else some (obligacion + gastos)

/-- Lo que consigue el acreedor cuando la finca ya no basta. -/
inductive Remedio where
  | mejoraDeLaHipoteca
  | otraSeguridad
  | pagoInmediato
  | providenciasConservativas
  deriving DecidableEq, Repr

/-- Art. 2329: si la finca "se perdiere o deteriorare en términos de no ser suficiente", puede exigir "que se mejore la hipoteca, a no ser que
consienta en que se le dé otra seguridad equivalente. En defecto de ambas cosas, podrá demandar el pago inmediato de la deuda líquida, aunque
esté pendiente el plazo", o providencias conservativas "si la deuda fuere ilíquida, condicional o indeterminada." -/
def remedioPorDeterioro (valorDeLaFinca deuda : Nat) (seMejora consienteOtraSeguridad deudaLiquida : Bool) : Option Remedio :=
  if deuda ≤ valorDeLaFinca then none
  else if seMejora then some .mejoraDeLaHipoteca
  else if consienteOtraSeguridad then some .otraSeguridad
  else if deudaLiquida then some .pagoInmediato
  else some .providenciasConservativas

example : remedioPorDeterioro (usd 9000) (usd 8000) false false true = none ∧
    remedioPorDeterioro (usd 5000) (usd 8000) false false true = some .pagoInmediato := by decide

/-- Art. 2330: se persigue la finca "sea quien fuere el que la posea", salvo contra el tercero que la adquirió "en pública subasta, ordenada por
el juez", hecha "con notificación personal, en el término de emplazamiento, de los acreedores que tengan constituidas hipotecas sobre la misma
finca". -/
def puedePerseguir (enSubastaJudicial acreedoresNotificadosPersonalmente : Bool) : Bool :=
  !(enSubastaJudicial && acreedoresNotificadosPersonalmente)

example : puedePerseguir true false = true ∧ puedePerseguir true true = false := by decide

/-! ## Arts. 2333 a 2336: cuantía, inscripción y extinción -/

/-- Art. 2333: la hipoteca se limita a una cantidad si se expresa "de un modo inequívoco; pero no se extenderá en ningún caso a más del duplo del
valor conocido o presunto de la obligación principal". El deudor la hace reducir "a dicho valor". -/
def cuantia (obligacionPrincipal : Nat) (limitePactado : Option Nat) : Nat :=
  min (limitePactado.getD (2 * obligacionPrincipal)) (2 * obligacionPrincipal)

theorem nunca_mas_del_duplo (o : Nat) (l : Option Nat) : cuantia o l ≤ 2 * o := Nat.min_le_right _ _

example : cuantia (usd 10000) (some (usd 35000)) = usd 20000 ∧ cuantia (usd 10000) (some (usd 12000)) = usd 12000 := by decide

/-- Lo que dice la inscripción (Art. 2334); cada marca es verdadera si está o si se puede conocer por ella o por los contratos que cita. -/
structure Inscripcion where
  /-- Numeral 1: nombre, apellido, domicilio y profesión. -/
  partes : Bool
  /-- Numeral 2: fecha, naturaleza y archivo del contrato. -/
  contrato : Bool
  /-- Numeral 3: situación y linderos. -/
  finca : Bool
  /-- Numeral 4: cantidad determinada, si la hipoteca se limitó. -/
  cantidad : Bool
  /-- Art. 2334, numeral 5: "La fecha de la inscripción y la firma del registrador de la propiedad." -/
  fechaYFirma : Bool
  /-- Constan los nombres y apellidos aunque falte el domicilio o la profesión. -/
  soloNombres : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2335: la inscripción no se anula por la falta de las designaciones de los numerales 1 a 4 "siempre que por medio de ella o del contrato o
contratos citados en ella, pueda venirse en conocimiento de lo que en la inscripción se eche de menos." La falta del domicilio o de la
profesión "no anula la inscripción". El numeral 5 no tiene ese remedio. -/
def inscripcionValida (i : Inscripcion) : Bool :=
  (i.partes || i.soloNombres) && i.contrato && i.finca && i.cantidad && i.fechaYFirma

example : inscripcionValida ⟨false, true, true, true, true, true⟩ = true ∧
    inscripcionValida ⟨true, true, true, true, false, true⟩ = false := by decide

/-- Hechos que miran a su extinción. -/
structure Suerte where
  obligacionExtinguida : Bool := false
  derechoDelConstituyenteResuelto : Bool := false
  condicionResolutoriaCumplida : Bool := false
  /-- Día hasta el cual se constituyó. -/
  hastaElDia : Option Nat := none
  /-- Cancelada por escritura pública y anotada al margen de la inscripción. -/
  canceladaYAnotada : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2336: "La hipoteca se extingue junto con la obligación principal", por la resolución del derecho del que la constituyó, por la condición
resolutoria, "por la llegada del día hasta el cual fue constituida" y "por la cancelación que el acreedor otorgue por escritura pública, de que se
tome razón al margen de la inscripción respectiva." -/
def extinguida (s : Suerte) (hoy : Nat) : Bool :=
  s.obligacionExtinguida || s.derechoDelConstituyenteResuelto || s.condicionResolutoriaCumplida ||
    s.hastaElDia.any (decide <| · ≤ hoy) || s.canceladaYAnotada

example : extinguida { hastaElDia := some 100 } 99 = false ∧ extinguida { hastaElDia := some 100 } 100 = true := by decide

/-! ## Arts. 2340 y 2344 a 2346: anticresis -/

/-- Art. 2340: "No valdrá la anticresis en perjuicio de los derechos reales ni de los arrendamientos anteriormente constituidos sobre la
finca." Días en que se constituyeron. -/
def anticresisPrevalece (diaDeLaAnticresis diaDelOtroDerecho : Nat) : Bool := decide (diaDeLaAnticresis ≤ diaDelOtroDerecho)

/-- Art. 2344: "Si el crédito produjere intereses, tendrá derecho el acreedor para que la imputación de los frutos se haga primeramente a
ellos." -/
def imputarFrutos (frutos intereses capital : Nat) : Nat × Nat := Pago.imputar frutos intereses capital false

/-- Como el producto de la prenda (Art. 2304). -/
theorem frutos_como_el_producto_de_la_prenda (f i k : Nat) : imputarFrutos f i k = Fianza.imputarProducto f i k := rfl

/-- Art. 2345: las partes compensan frutos con intereses, pero si los frutos percibidos superan "el monto del máximo interés que legalmente podía
cobrarse", el deudor tiene derecho a que "dicho exceso se impute al capital u obligación principal." -/
def excesoAlCapital (frutosPercibidos maximoInteresLegal : Nat) : Nat := frutosPercibidos - maximoInteresLegal

example : imputarFrutos (usd 900) (usd 600) (usd 5000) = (usd 600, usd 300) ∧ excesoAlCapital (usd 900) (usd 600) = usd 300 := by
  decide

/-- Quién pide que se devuelva la finca. -/
inductive PideLaRestitucion where
  | deudor
  | acreedor
  deriving DecidableEq, Repr

/-- Art. 2346: "El deudor no podrá pedir la restitución de la cosa dada en anticresis, sino después de la extinción total de la deuda; pero el
acreedor podrá restituirla en cualquier tiempo", "sin perjuicio de lo que se hubiere estipulado en contrario." -/
def cabeRestituir (p : PideLaRestitucion) (saldo : Nat) (pactoLoImpide : Bool) : Bool :=
  match p with
  | .deudor => saldo == 0
  | .acreedor => !pactoLoImpide

example : cabeRestituir .deudor 1 false = false ∧ cabeRestituir .acreedor (usd 5000) false = true := by decide

end LeyesEcuador.CodigoCivil.Hipoteca
