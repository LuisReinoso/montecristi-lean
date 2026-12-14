import LeyesEcuador.Basico

/-!
# Contribuciones especiales de mejoras (COOTAD, Arts. 576, 578 a 584, 588, 590 y 593)

Autor: Daniel Sánchez

Cómo se reparte el costo de una obra municipal entre las propiedades
beneficiadas, qué costos se pueden cobrar y el tope de la contribución frente a
la plusvalía de cada inmueble.

El dinero va en centavos y cada cuota se redondea hacia abajo (I-01).
-/

namespace LeyesEcuador.COOTAD

/-- La suma de dos listas sumadas elemento a elemento no pasa de la suma de las
dos listas. -/
theorem sum_zipWith_add_le (l₁ l₂ : List Nat) :
    (List.zipWith (· + ·) l₁ l₂).sum ≤ l₁.sum + l₂.sum := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a as ih =>
    cases l₂ with
    | nil => simp
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      have := ih bs
      omega

/-! ## Arts. 576 y 578: base y responsabilidad -/

/-- Art. 578: "La base de este tributo será el costo de la obra respectiva,
prorrateado entre las propiedades beneficiadas, en la forma y proporción que se
establezca en las respectivas ordenanzas." Prorrateo con los pesos que fije la
ordenanza. -/
def prorrateoDeLaObra (costoDeLaObra : Nat) (pesos : List Nat) : List Nat :=
  repartir costoDeLaObra pesos

/-- Art. 576: "Los propietarios solamente responderán hasta por el valor de la
propiedad, de acuerdo con el avalúo municipal actualizado, realizado antes de
la iniciación de las obras." -/
def contribucionExigibleAlPropietario (contribucion avaluoAntesDeLaObra : Nat) : Nat :=
  min contribucion avaluoAntesDeLaObra

/-! ## Arts. 579 y 580: pavimentos y repavimentación -/

/-- Art. 579: el costo de los pavimentos urbanos se distribuye así: "a) El
cuarenta por ciento (40%) será prorrateado entre todas las propiedades sin
excepción, en proporción a las medidas de su frente a la vía; b) El sesenta por
ciento (60%) será prorrateado entre todas las propiedades con frente a la vía
sin excepción, en proporción al avalúo de la tierra y las mejoras adheridas en
forma permanente". Art. 580, para la repavimentación: "a) El cuarenta por
ciento (40%) será prorrateado entre todas las propiedades sin excepción, en
proporción a las medidas de su frente a la vía". Cuota de cada propiedad, con
los frentes y los avalúos en el mismo orden. -/
def repartoDePavimento (costo : Nat) (frentes avaluos : List Nat) : List Nat :=
  List.zipWith (· + ·) (repartir (porcentaje 40 costo) frentes) (repartir (porcentaje 60 costo) avaluos)

/-- Las cuotas del pavimento nunca suman más que el costo de la obra. -/
theorem reparto_de_pavimento_no_excede (c : Nat) (f a : List Nat) :
    (repartoDePavimento c f a).sum ≤ c := by
  simp only [repartoDePavimento]
  have h1 : ((repartir (porcentaje 40 c) f).sum : Nat) ≤ (porcentaje 40 c : Nat) :=
    repartir_sum_le _ _
  have h2 : ((repartir (porcentaje 60 c) a).sum : Nat) ≤ (porcentaje 60 c : Nat) :=
    repartir_sum_le _ _
  have h3 := sum_zipWith_add_le (repartir (porcentaje 40 c) f) (repartir (porcentaje 60 c) a)
  have h4 : (porcentaje 40 c : Nat) + porcentaje 60 c ≤ c := by
    simp only [porcentaje, Centavos]
    omega
  simp only [Centavos] at *
  omega

/-- Las dos partes juntas recuperan el costo salvo un centavo de redondeo. -/
theorem cuarenta_mas_sesenta (c : Nat) :
    c ≤ porcentaje 40 c + porcentaje 60 c + 1 := by
  simp only [porcentaje]
  omega

/-- Una calle de US$ 100 000 con dos lotes: 10 m y 30 m de frente, avalúos de
US$ 50 000 y US$ 150 000. El primero paga US$ 25 000 y el segundo US$ 75 000. -/
example :
    repartoDePavimento (usd 100000) [10, 30] [usd 50000, usd 150000] = [usd 25000, usd 75000] := by
  decide

/-- Art. 579: "El costo de los pavimentos rurales se distribuirá entre todos los
predios rurales aplicando un procedimiento de solidaridad basado en la
exoneración de predios cuya área sea menor a una hectárea y en la capacidad de
pago de sus propietarios." Área en metros cuadrados. -/
def predioRuralExoneradoDePavimento (areaM2 : Nat) : Bool := areaM2 < 10000

/-! ## Arts. 581 a 584: aceras, cercas, alcantarillado y agua potable -/

/-- Art. 581: "La totalidad del costo de las aceras construidas por las
municipalidades será reembolsado mediante esta contribución por los respectivos
propietarios de los inmuebles con frente a la vía." Art. 582: el costo de cercas
o cerramientos "deberá ser cobrado, en su totalidad, a los dueños de las
respectivas propiedades con frente a la vía, con el recargo señalado en la
respectiva ordenanza." -/
def cobroDeAcerasOCercas (costo recargoDeOrdenanza : Nat) : Nat := costo + recargoDeOrdenanza

/-- Art. 583: "Cuando se trate de construcción de nuevas redes de alcantarillado
en sectores urbanizados o de la reconstrucción y ampliación de colectores ya
existentes, el valor total de la obra se prorrateará de acuerdo con el valor
catastral de las propiedades beneficiadas." -/
def repartoDeAlcantarillado (valorTotal : Nat) (valoresCatastrales : List Nat) : List Nat :=
  repartir valorTotal valoresCatastrales

/-- Art. 584: la contribución por agua potable "será cobrada por la
municipalidad o distrito metropolitano en la parte que se requiera una vez
deducidas las tasas por servicios para cubrir su costo total en proporción al
avalúo de las propiedades beneficiadas". -/
def repartoDeAguaPotable (costoTotal tasasPorServicios : Nat) (avaluos : List Nat) : List Nat :=
  repartir (costoTotal - tasasPorServicios) avaluos

/-- Si las tasas cubren el costo, no hay contribución que cobrar. -/
theorem tasas_cubren_el_agua (c t : Nat) (l : List Nat) (h : c ≤ t) :
    (repartoDeAguaPotable c t l).sum = 0 := by
  have h1 : ((repartir (c - t) l).sum : Nat) ≤ c - t := repartir_sum_le _ _
  simp only [repartoDeAguaPotable, Centavos] at *
  omega

/-! ## Art. 588: costos que se pueden reembolsar -/

/-- Art. 588, literal e): "Costos de los estudios y administración del proyecto,
programación, fiscalización y dirección técnica. Estos gastos no podrán exceder
del veinte por ciento del costo total de la obra". -/
def gastosDeEstudiosValidos (estudiosYAdministracion costoTotalDeLaObra : Nat) : Bool :=
  5 * estudiosYAdministracion ≤ costoTotalDeLaObra

/-- Art. 588: "Los costos de las obras cuyo reembolso se permite son los
siguientes". Suma de los literales a) a f): predios (deducido el valor de los
sobrantes), demolición, costo directo, indemnizaciones, estudios e intereses.
Los estudios que pasen del veinte por ciento no se reembolsan (I-730). -/
def costoReembolsable (predios sobrantes demolicion costoDirecto indemnizaciones estudios
    intereses costoTotalDeLaObra : Nat) : Nat :=
  (predios - sobrantes) + demolicion + costoDirecto + indemnizaciones
    + min estudios (costoTotalDeLaObra / 5) + intereses

example : gastosDeEstudiosValidos (usd 20000) (usd 100000) = true ∧
    gastosDeEstudiosValidos (usd 20001) (usd 100000) = false := by decide

/-! ## Arts. 590 y 593: división de la deuda y tope -/

/-- Art. 590: "En el caso de división de propiedades con débitos pendientes por
contribución de mejoras, los propietarios tendrán derecho a solicitar la
división proporcional de la deuda." Deuda de cada lote resultante, con el peso
de cada uno (I-729). -/
def divisionDeLaDeuda (deuda : Nat) (pesosDeLosLotes : List Nat) : List Nat :=
  repartir deuda pesosDeLosLotes

/-- Art. 593: "El monto total de este tributo no podrá exceder del cincuenta por
ciento (50%) del mayor valor experimentado por el inmueble entre la época
inmediatamente anterior a la obra y la época de la determinación del débito
tributario." -/
def topeDeLaContribucion (valorAntesDeLaObra valorAlDeterminar : Nat) : Nat :=
  porcentaje 50 (valorAlDeterminar - valorAntesDeLaObra)

/-- Contribución que se puede cobrar a un inmueble: la cuota que le toca, sin
pasar del tope del Art. 593 ni del avalúo previo del Art. 576 (I-730). -/
def contribucionCobrable (cuota valorAntesDeLaObra valorAlDeterminar : Nat) : Nat :=
  contribucionExigibleAlPropietario
    (min cuota (topeDeLaContribucion valorAntesDeLaObra valorAlDeterminar)) valorAntesDeLaObra

/-- Si la obra no subió el valor del inmueble, no hay contribución. -/
theorem sin_plusvalia_no_hay_contribucion (q a d : Nat) (h : d ≤ a) :
    contribucionCobrable q a d = 0 := by
  simp only [contribucionCobrable, contribucionExigibleAlPropietario, topeDeLaContribucion,
    porcentaje]
  have : d - a = 0 := by omega
  rw [this]
  simp

/-- El propietario conserva al menos la mitad de la plusvalía de la obra. -/
theorem conserva_la_mitad_de_la_plusvalia (q a d : Nat) :
    2 * contribucionCobrable q a d ≤ d - a := by
  simp only [contribucionCobrable, contribucionExigibleAlPropietario, topeDeLaContribucion,
    porcentaje]
  have h1 := Nat.min_le_left (min q ((d - a) * 50 / 100)) a
  have h2 := Nat.min_le_right q ((d - a) * 50 / 100)
  omega

/-- Una cuota de US$ 25 000 a una casa que pasó de US$ 100 000 a US$ 130 000
se reduce a US$ 15 000. -/
example : contribucionCobrable (usd 25000) (usd 100000) (usd 130000) = usd 15000 := by decide

end LeyesEcuador.COOTAD
