import LeyesEcuador.CodigoTrabajo.Aprendices
import LeyesEcuador.CodigoTrabajo.Indemnizaciones

/-!
# Artesanos (Código del Trabajo, Arts. 285 a 300)

Autor: Daniel Sánchez

Quién es artesano por el tamaño de su taller, quién puede ser maestro de taller
y artesano autónomo, qué contrato se reputa de trabajo, la rebaja por retardo en
la entrega, las reglas cuando el contratista no retira la obra (venta,
indemnización, subasta), el precio a falta de estipulación, la cesación del
trabajo y la responsabilidad por el material.

La cantidad máxima invertida en el taller la "señala la ley" (la Ley de Defensa
del Artesano); aquí entra como dato. Las lecturas que el texto no fija son I-156
a I-159 en `docs/interpretaciones.md`.

Sin regla que se pueda calcular: los Arts. 288 y 289 (definen operario y
contratista), el Art. 290 (facultades), el Art. 292 (cómo se obtiene el título),
el Art. 293 (el maestro es empleador) y el Art. 297 (el juez falla "con
criterio judicial").
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 285: quién es artesano -/

/-- Art. 285: "Se considera artesano al trabajador manual, maestro de taller o
artesano autónomo que, hubiere invertido en su taller en implementos de
trabajo, maquinarias o materias primas, una cantidad no mayor a la que señala
la ley, y que tuviere bajo su dependencia no más de quince operarios y cinco
aprendices". La cantidad que señala la ley entra como dato. Quien no invirtió
nada o no tiene operarios cumple por sí solo estas condiciones. -/
def esArtesano (trabajadorManual : Bool) (inversion topeDeLey operarios aprendices : Nat) : Bool :=
  trabajadorManual && decide (inversion ≤ topeDeLey) && decide (operarios ≤ 15) &&
    decide (aprendices ≤ 5)

/-- Art. 285: "Igualmente se considera como artesano al trabajador manual aun
cuando no hubiere invertido cantidad alguna en implementos de trabajo o no
tuviere operarios." La segunda frase ya está comprendida en la primera:
quien no invirtió nada ni tiene operarios ni aprendices es artesano. -/
theorem sin_inversion_ni_operarios_es_artesano (tope : Nat) :
    esArtesano true 0 tope 0 0 = true := by
  simp [esArtesano]

/-- Con quince operarios y cinco aprendices (el máximo) se sigue siendo
artesano. -/
example : esArtesano true (usd 1000) (usd 5000) 15 5 = true := by decide

example : esArtesano true (usd 1000) (usd 5000) 16 5 = false := by decide

example : esArtesano true (usd 1000) (usd 5000) 15 6 = false := by decide

/-- El taller artesanal en su máximo (quince operarios y cinco aprendices)
incumple el límite de aprendices del Art. 168 (diez por ciento de los
trabajadores), sea que se cuenten o no los aprendices en el total (I-156). -/
theorem taller_maximo_supera_el_cupo_de_aprendices :
    cupoArt168 15 5 = false ∧ cupoArt168 20 5 = false := by
  decide

/-! ## Arts. 286, 287 y 291: maestro y artesano autónomo -/

/-- Art. 286: "Para ser maestro de taller se requiere:" "Ser mayor de dieciocho
años y tener título profesional conferido legalmente;" "Abrir, bajo dirección
y responsabilidad personal, un taller y ponerlo al servicio del público; y,"
"Estar inscrito en la Dirección Nacional de Empleo y Recursos Humanos." Se lee
"mayor de dieciocho años" como haber cumplido dieciocho (I-04). -/
def puedeSerMaestroDeTaller (edad : Nat) (tieneTitulo abreTallerAlPublico inscrito : Bool) :
    Bool :=
  decide (18 ≤ edad) && tieneTitulo && abreTallerAlPublico && inscrito

example : puedeSerMaestroDeTaller 18 true true true = true := by decide

example : puedeSerMaestroDeTaller 17 true true true = false := by decide

/-- Art. 287: "Se considera artesano autónomo al que ejerce su oficio o arte
manual, por cuenta propia, pero sin título de maestro, ni taller." -/
def esArtesanoAutonomo (ejerceOficioManual porCuentaPropia sinTituloDeMaestro sinTaller : Bool) :
    Bool :=
  ejerceOficioManual && porCuentaPropia && sinTituloDeMaestro && sinTaller

/-- Art. 291: "Los artesanos autónomos para ejercer sus actividades
profesionales, deberán cumplir el requisito puntualizado en el numeral 3 del
artículo 286 de este Código." Basta estar inscrito, sin título ni taller. -/
def artesanoAutonomoPuedeEjercer (inscrito : Bool) : Bool := inscrito

/-- El artesano autónomo ejerce con solo la inscripción, que es el último
requisito del Art. 286: a diferencia del maestro, no necesita título ni
taller. -/
theorem autonomo_solo_necesita_la_inscripcion (edad : Nat) (t a : Bool) :
    artesanoAutonomoPuedeEjercer true = true ∧ puedeSerMaestroDeTaller edad false a true = false ∧
      puedeSerMaestroDeTaller edad t false true = false := by
  simp [artesanoAutonomoPuedeEjercer, puedeSerMaestroDeTaller]

/-! ## Art. 294: contrato de trabajo -/

/-- Art. 294: "repútase contrato de trabajo aquel por el cual un artesano se
compromete a ejecutar una obra cierta, sea que el artesano ponga los
materiales o los suministre total o parcialmente el contratista." Se reputa
contrato de trabajo si es obra cierta, sin importar quién suministra los
materiales. -/
def seReputaContratoDeTrabajo (obraCierta : Bool) (_materialesDelArtesano
    _materialesDelContratista : Bool) : Bool := obraCierta

/-- Quién pone los materiales no cambia el resultado. -/
theorem materiales_no_cambian_la_reputacion (o a₁ c₁ a₂ c₂ : Bool) :
    seReputaContratoDeTrabajo o a₁ c₁ = seReputaContratoDeTrabajo o a₂ c₂ := rfl

/-! ## Art. 295: retardo en la entrega -/

/-- Art. 295: "Caso de no entregarla el día señalado, el contratista tendrá
derecho a la rebaja del uno por ciento sobre el precio pactado, por cada día de
retardo, hasta la fecha de la entrega." "El monto de la rebaja no puede
exceder del precio de la obra." Es la rebaja del Art. 195 (`rebajaPorRetardo`)
con el tope del precio (I-157). -/
def rebajaDelArtesanoPorRetardo (precioPactado diasDeRetardo : Nat) : Centavos :=
  min precioPactado (rebajaPorRetardo precioPactado diasDeRetardo)

/-- La rebaja nunca pasa del precio. -/
theorem rebaja_del_artesano_le_precio (p d : Nat) : rebajaDelArtesanoPorRetardo p d ≤ p :=
  Nat.min_le_left _ _

/-- Hasta cien días de retardo la rebaja del artesano es la del Art. 195. -/
theorem rebaja_igual_a_la_del_art195 (p : Nat) {d : Nat} (h : d ≤ 100) :
    rebajaDelArtesanoPorRetardo p d = rebajaPorRetardo p d := by
  unfold rebajaDelArtesanoPorRetardo
  apply Nat.min_eq_right
  calc rebajaPorRetardo p d ≤ rebajaPorRetardo p 100 :=
        Nat.div_le_div_right (Nat.mul_le_mul_left p h)
    _ = p := rebaja_cien_dias p

/-- Pasados cien días, la rebaja del artesano se queda en el precio mientras la
del Art. 195, que no tiene tope (I-121), lo supera. El Art. 295 pone el tope
que falta en el Art. 195. -/
theorem tope_del_art295_falta_en_el_art195 {p : Nat} (hp : 100 ≤ p) {d : Nat} (hd : 101 ≤ d) :
    rebajaDelArtesanoPorRetardo p d = p ∧ p < rebajaPorRetardo p d := by
  refine ⟨?_, rebaja_supera_el_precio hp hd⟩
  unfold rebajaDelArtesanoPorRetardo
  exact Nat.min_eq_left (Nat.le_of_lt (rebaja_supera_el_precio hp hd))

example : rebajaDelArtesanoPorRetardo (usd 100) 10 = usd 10 := by decide

example : rebajaDelArtesanoPorRetardo (usd 100) 150 = usd 100 := by decide

/-! ## Art. 296: obra que el contratista no retira -/

/-- Art. 296: "Si el artesano hubiere concluido la obra dentro del término
convenido y el contratista no la retirare dentro de los ocho días siguientes a
su vencimiento, se observará estas reglas". Pasados ocho días,
y solo si el artesano terminó a tiempo. -/
def aplicanLasReglasDelArt296 (concluidaDentroDelTermino : Bool)
    (diasDespuesDelVencimiento : Nat) : Bool :=
  concluidaDentroDelTermino && decide (8 < diasDespuesDelVencimiento)

example : aplicanLasReglasDelArt296 true 9 = true := by decide
example : aplicanLasReglasDelArt296 false 9 = false := by decide

/-- Quién suministró los materiales. -/
inductive MaterialesDeLaObra where
  | todosElArtesano
  | todosElContratista
  | ambasPartes
  deriving Repr, DecidableEq

/-- Art. 296, numeral 1: "El artesano que hubiere suministrado los materiales
podrá, a su arbitrio, exigir que se le reciba la obra o venderla por su
cuenta." Numerales 2 y 3: "el artesano no podrá venderla y la consignará ante
el Juez del Trabajo". Solo vende por su cuenta quien puso todos los
materiales. -/
def artesanoPuedeVenderPorSuCuenta : MaterialesDeLaObra → Bool
  | .todosElArtesano => true
  | _ => false

/-- Art. 296, numeral 1: "tendrá derecho a una indemnización equivalente al
diez por ciento del precio pactado, sea cual fuere el valor en que la
vendiere". -/
def indemnizacionDelArtesanoQueVende (precioPactado : Centavos) : Centavos :=
  porcentaje 10 precioPactado

/-- Art. 296, numeral 2: "Transcurridos cinco días desde la notificación, dicha
autoridad ordenará la venta de la obra en subasta." Numeral 3: "el juez podrá
ordenar la venta después de tres días de hecha la notificación" si el valor de
los materiales del artesano "fuere considerablemente superior". Días de espera
antes de ordenar la subasta; no hay subasta cuando vende el artesano. -/
def diasDeEsperaAntesDeLaSubasta (m : MaterialesDeLaObra) (materialesDelArtesanoMuySuperiores : Bool) :
    Option Nat :=
  match m with
  | .todosElArtesano => none
  | .todosElContratista => some 5
  | .ambasPartes => if materialesDelArtesanoMuySuperiores then some 3 else some 5

/-- Art. 296, numeral 2: "se pagará al artesano el precio estipulado
deducidos los anticipos, más una indemnización del uno por ciento sobre el
precio de la obra, por cada día de retardo en el pago." Numeral 3: "Del
producto de la venta se descontará a favor del artesano el valor de sus
materiales." Lo que se paga al artesano del producto de la subasta, sin pasar
del producto (I-158). Para el numeral 2, los materiales del artesano son cero. -/
def pagoAlArtesanoDeLaSubasta (producto precioPactado anticipos diasDeRetardoEnElPago
    valorDeMaterialesDelArtesano : Centavos) : Centavos :=
  min producto (valorDeMaterialesDelArtesano + (precioPactado - anticipos) +
    rebajaPorRetardo precioPactado diasDeRetardoEnElPago)

/-- Art. 296, numeral 2: "El saldo, si lo hubiere, se entregará al contratista."
Lo que queda del producto después de pagar al artesano. -/
def saldoParaElContratista (producto precioPactado anticipos diasDeRetardoEnElPago
    valorDeMaterialesDelArtesano : Centavos) : Centavos :=
  producto - pagoAlArtesanoDeLaSubasta producto precioPactado anticipos diasDeRetardoEnElPago
    valorDeMaterialesDelArtesano

/-- Artesano y contratista reciben, entre los dos, todo el producto. -/
theorem subasta_reparte_todo_el_producto (pr p a d m : Nat) :
    pagoAlArtesanoDeLaSubasta pr p a d m + saldoParaElContratista pr p a d m = pr := by
  unfold saldoParaElContratista
  exact Nat.add_sub_cancel' (Nat.min_le_left _ _)

/-- El artesano nunca recibe más que el producto de la subasta. -/
theorem pago_al_artesano_le_producto (pr p a d m : Nat) :
    pagoAlArtesanoDeLaSubasta pr p a d m ≤ pr := Nat.min_le_left _ _

/-- Si el producto alcanza, el artesano cobra el precio menos anticipos y el
uno por ciento por día de retardo. Con precio US$ 1.000, anticipos US$ 200 y
diez días de retardo, cobra US$ 900 y quedan US$ 100 si el producto es de
US$ 1.000. -/
example : pagoAlArtesanoDeLaSubasta (usd 1000) (usd 1000) (usd 200) 10 0 = usd 900 := by decide

example : saldoParaElContratista (usd 1000) (usd 1000) (usd 200) 10 0 = usd 100 := by decide

/-- Art. 296, numeral 4: "el contratista podrá retirarla en cualquier tiempo
antes de la venta, pagando al artesano el precio pactado y la correspondiente
indemnización". -/
def pagoDelContratistaQueRetira (precioPactado indemnizacion : Centavos) : Centavos :=
  precioPactado + indemnizacion

/-- Art. 296, numeral 5: "aceptando posturas desde la mitad del avalúo. No se
aceptarán posturas a plazo." Se acepta la postura de al menos la mitad del
avalúo y de contado. -/
def posturaAdmisible (avaluo postura : Centavos) (aPlazo : Bool) : Bool :=
  decide (avaluo ≤ postura * 2) && !aPlazo

example : posturaAdmisible (usd 100) (usd 50) false = true := by decide

example : posturaAdmisible (usd 100) (usd 49) false = false := by decide

example : posturaAdmisible (usd 100) (usd 80) true = false := by decide

/-! ## Arts. 298 a 300 -/

/-- Art. 298: "Si los contratantes no hubieren estipulado precio regirá el
corriente en plaza para la misma especie de obra, o se lo fijará por avalúo
pericial." Rige el pactado; a falta de él, el corriente en plaza (o el avalúo
pericial que lo fije). -/
def precioDeLaObra (pactado : Option Centavos) (corrienteEnPlazaOAvaluo : Centavos) : Centavos :=
  pactado.getD corrienteEnPlazaOAvaluo

/-- Art. 299: "El contratista podrá ordenar la cesación del trabajo pagando al
artesano los gastos, el valor de la parte confeccionada y una indemnización
que, en caso de desacuerdo, fijará el juez." La indemnización entra como dato
(I-159). -/
def pagoPorLaCesacionDelTrabajo (gastos valorDeLaParteConfeccionada indemnizacion : Centavos) :
    Centavos :=
  gastos + valorDeLaParteConfeccionada + indemnizacion

/-- Pagar la cesación nunca cuesta menos que la parte confeccionada. -/
theorem cesacion_cubre_lo_confeccionado (g v i : Nat) :
    v ≤ pagoPorLaCesacionDelTrabajo g v i := by
  unfold pagoPorLaCesacionDelTrabajo
  omega

/-- Art. 300: "Si los materiales hubieren sido suministrados por el contratista,
el artesano no será responsable de su pérdida o deterioro sino cuando fuere
por culpa suya o por la de sus operarios o aprendices." Con materiales del
contratista, el artesano responde solo si hay culpa suya o de sus operarios o
aprendices. -/
def artesanoRespondePorElMaterialDelContratista (culpaDelArtesano culpaDeOperariosOAprendices :
    Bool) : Bool :=
  culpaDelArtesano || culpaDeOperariosOAprendices

/-- Sin culpa, no hay responsabilidad. -/
theorem sin_culpa_no_responde :
    artesanoRespondePorElMaterialDelContratista false false = false := rfl

end LeyesEcuador.CodigoTrabajo
