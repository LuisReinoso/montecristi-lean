import LeyesEcuador.Basico

/-!
# Información básica comercial (Ley Orgánica de Defensa del Consumidor, Arts. 9 a 16, 21 y 46)

Autor: Daniel Sánchez

Lo que el proveedor debe informar al consumidor, escrito como listas de datos
que se pueden comprobar una por una: el precio final, el idioma y la moneda,
la garantía, los productos usados o deficientes, los transgénicos, el rotulado
mínimo de alimentos y de medicamentos, los bienes durables, el comprobante
adicional y las promociones. Cada lista se compara con lo que efectivamente
muestra el producto o el anuncio: cumple si no falta ningún dato.

Que un dato esté presente se recibe como hecho. El modelo no juzga si la
información es "veraz, suficiente, clara, completa y oportuna" (Art. 17).
-/

namespace LeyesEcuador.DefensaConsumidor

/-! ## Comprobar una lista de datos -/

/-- Cumple cuando cada dato exigido está entre los que se muestran. -/
def cumpleLista {α : Type} [DecidableEq α] (exigidos presentes : List α) : Bool :=
  exigidos.all (· ∈ presentes)

/-- Los datos exigidos que faltan. -/
def faltantes {α : Type} [DecidableEq α] (exigidos presentes : List α) : List α :=
  exigidos.filter (· ∉ presentes)

/-- Cumplir es que no falte ningún dato exigido. -/
theorem cumpleLista_iff {α : Type} [DecidableEq α] (exigidos presentes : List α) :
    cumpleLista exigidos presentes = true ↔ ∀ d ∈ exigidos, d ∈ presentes := by
  simp [cumpleLista]

/-- Si se cumple, cada dato exigido está presente. -/
theorem presente_de_cumple {α : Type} [DecidableEq α] {exigidos presentes : List α}
    (h : cumpleLista exigidos presentes = true) {d : α} (hd : d ∈ exigidos) :
    d ∈ presentes :=
  (cumpleLista_iff exigidos presentes).mp h d hd

/-- Mostrar más datos nunca hace incumplir. -/
theorem cumpleLista_mono {α : Type} [DecidableEq α] {exigidos p q : List α}
    (hpq : ∀ d ∈ p, d ∈ q) (h : cumpleLista exigidos p = true) :
    cumpleLista exigidos q = true :=
  (cumpleLista_iff _ _).mpr fun d hd => hpq d (presente_de_cumple h hd)

/-! ## Art. 9: precio final -/

/-- Art. 9: "Toda información relacionada al valor de los bienes y servicios
deberá incluir, además del precio total, los montos adicionales
correspondientes a impuestos y otros recargos, de tal manera que el
consumidor pueda conocer el valor final." -/
def valorFinal (precio impuestos recargos : Centavos) : Centavos :=
  precio + impuestos + recargos

/-- El precio exhibido es válido si es el valor final, con impuestos y
recargos. -/
def precioExhibidoValido (exhibido precio impuestos recargos : Centavos) : Bool :=
  exhibido == valorFinal precio impuestos recargos

/-- El valor final nunca es menor que el precio sin impuestos. -/
theorem precio_le_valorFinal (p i r : Centavos) : p ≤ valorFinal p i r := by
  simp only [valorFinal, Centavos] at *; omega

/-- Exhibir solo el precio sin un impuesto que sí se cobra no cumple. -/
theorem sin_impuesto_no_cumple (p i : Centavos) (hi : 0 < i) :
    precioExhibidoValido p p i 0 = false := by
  simp only [precioExhibidoValido, valorFinal, beq_eq_false_iff_ne, Centavos] at *; omega

/-- Un bien de US$ 10 con un impuesto del 15 % se exhibe en US$ 11,50. -/
example : precioExhibidoValido 1150 (usd 10) (porcentaje 15 (usd 10)) 0 = true := by decide

/-! ## Art. 10: idioma, moneda y unidades -/

/-- Art. 10: los datos de etiquetas y anuncios "se expresarán en idioma
castellano, en moneda de curso legal y en las unidades de medida de aplicación
general en el país; sin perjuicio de que el proveedor pueda incluir,
adicionalmente, esos mismos datos en otro idioma, unidad monetaria o de
medida." Los datos en otro idioma no cuentan ni a favor ni en contra. -/
def idiomaYMonedaValidos (enCastellano enMonedaDeCursoLegal enUnidadesGenerales
    _tambienEnOtroIdioma : Bool) : Bool :=
  enCastellano && enMonedaDeCursoLegal && enUnidadesGenerales

/-- Una etiqueta solo en otro idioma no cumple, aunque traiga la moneda y las
unidades del país. -/
example : idiomaYMonedaValidos false true true true = false := by decide

/-- Agregar otro idioma no quita validez a una etiqueta en castellano. -/
theorem otro_idioma_no_afecta (c m u : Bool) :
    idiomaYMonedaValidos c m u true = idiomaYMonedaValidos c m u false := rfl

/-! ## Art. 11: garantía -/

/-- Art. 11: "Los productos de naturaleza durable tales como vehículos,
artefactos eléctricos, mecánicos, electrodomésticos, y electrónicos, deberán
ser obligatoriamente garantizados por el proveedor para cubrir deficiencias de
la fabricación y de funcionamiento." -/
def garantiaObligatoria (esDeNaturalezaDurable : Bool) : Bool := esDeNaturalezaDurable

/-- Lo que debe decir una garantía. -/
inductive DatoGarantia where
  /-- En qué consiste. -/
  | enQueConsiste
  /-- Condiciones para hacerla efectiva. -/
  | condiciones
  /-- Forma de hacerla efectiva. -/
  | forma
  /-- Plazo. -/
  | plazo
  /-- Lugar donde se hace efectiva. -/
  | lugar
  /-- Quién la otorga. -/
  | otorgante
  /-- Establecimientos en que opera. -/
  | establecimientos
  deriving DecidableEq, Repr

/-- Art. 11: las leyendas de garantía "sólo podrán emplearse cuando indiquen
claramente en que consiste tal garantía; así como las condiciones, forma plazo
y lugar en que el consumidor pueda hacerla efectiva." Y: "Toda garantía deberá
individualizar a la persona natural o jurídica que la otorga, así como los
establecimientos y condiciones en que operará." -/
def datosDeGarantia : List DatoGarantia :=
  [.enQueConsiste, .condiciones, .forma, .plazo, .lugar, .otorgante, .establecimientos]

/-- Siete datos, sin repetir. -/
example : datosDeGarantia.length = 7 ∧ datosDeGarantia.Nodup := by decide

/-- Una garantía que no dice su plazo no puede anunciarse como garantía. -/
example : cumpleLista datosDeGarantia
    [.enQueConsiste, .condiciones, .forma, .lugar, .otorgante, .establecimientos] = false := by
  decide

/-! ## Arts. 12 y 13: productos usados y transgénicos -/

/-- Art. 12: si el producto tiene alguna deficiencia o es usado o
reconstruido, "tales circunstancias deberán indicarse de manera visible, clara
y precisa, en los anuncios, facturas o comprobantes." -/
def anuncioDeUsadoValido (deficienteUsadoOReconstruido indicado : Bool) : Bool :=
  !deficienteUsadoOReconstruido || indicado

/-- Un producto nuevo y sin deficiencias no necesita advertencia. -/
example : anuncioDeUsadoValido false false = true := by decide

example : anuncioDeUsadoValido true false = false := by decide

/-- Art. 13: si el producto de consumo humano o pecuario fue obtenido o
mejorado por manipulación genética, "se advertirá de tal hecho en la etiqueta
del producto, en letras debidamente resaltadas." -/
def etiquetaTransgenicaValida (geneticamenteModificado advertido : Bool) : Bool :=
  !geneticamenteModificado || advertido

/-! ## Arts. 14 y 15: rotulado mínimo de alimentos y medicamentos -/

/-- Los datos que pueden exigirse en un rótulo. -/
inductive DatoRotulo where
  | nombre
  | marcaComercial
  | lote
  | razonSocial
  | contenidoNeto
  | registroSanitario
  | valorNutricional
  | fechaDeExpiracion
  | listaDeIngredientes
  | precioDeVentaAlPublico
  | paisDeOrigen
  /-- Si es alimento artificial, irradiado o genéticamente modificado. -/
  | indicacionArtificialIrradiadoOTransgenico
  | listaDeComponentes
  | contraindicaciones
  /-- Procedencia, y elementos culturales o étnicos en el origen. -/
  | procedenciaDelProductoNatural
  deriving DecidableEq, Repr

/-- Art. 14: los proveedores de alimentos de consumo humano deberán exhibir en
el rotulado, obligatoriamente:

> a) Nombre del producto;
> b) Marca comercial;
> c) Identificación del lote;
> d) Razón social de la empresa;
> e) Contenido neto;
> f) Número de registro sanitario;
> g) Valor nutricional;
> h) Fecha de expiración o tiempo máximo de consumo;
> i) Lista de ingredientes, con sus respectivas especificaciones;
> j) Precio de venta al público;
> k) País de origen; y,
> l) Indicación si se trata de alimento artificial, irradiado o genéticamente modificado.
-/
def rotuloDeAlimentos : List DatoRotulo :=
  [.nombre, .marcaComercial, .lote, .razonSocial, .contenidoNeto, .registroSanitario,
    .valorNutricional, .fechaDeExpiracion, .listaDeIngredientes, .precioDeVentaAlPublico,
    .paisDeOrigen, .indicacionArtificialIrradiadoOTransgenico]

/-- Art. 15: los medicamentos y los productos naturales procesados deberán
contener información sobre:

> a) Nombre del producto, genérico o de marca;
> b) Marca comercial;
> c) Identificación del lote;
> d) Razón social de la empresa;
> e) Contenido neto;
> f) Número de registro sanitario;
> g) Fecha de expiración o tiempo máximo de consumo;
> h) Lista de componentes, con sus respectivas especificaciones;
> i) Precio de venta al público;
> j) País de origen;
> k) Contraindicaciones;
> l) En cuanto a productos naturales, debe identificarse la procedencia, y si hay elementos culturales o étnicos en el origen.

El literal l) se exige solo a los productos naturales. -/
def rotuloDeMedicamentos (esProductoNatural : Bool) : List DatoRotulo :=
  [.nombre, .marcaComercial, .lote, .razonSocial, .contenidoNeto, .registroSanitario,
    .fechaDeExpiracion, .listaDeComponentes, .precioDeVentaAlPublico, .paisDeOrigen,
    .contraindicaciones] ++ (if esProductoNatural then [.procedenciaDelProductoNatural] else [])

/-- Doce datos para alimentos; once para medicamentos y doce para productos
naturales. Ninguna lista repite un dato. -/
example : rotuloDeAlimentos.length = 12 ∧ rotuloDeAlimentos.Nodup := by decide

example : (rotuloDeMedicamentos false).length = 11 ∧ (rotuloDeMedicamentos true).length = 12 :=
  by decide

example : (rotuloDeMedicamentos true).Nodup := by decide

/-- Nueve datos son comunes a los dos rótulos: nombre, marca, lote, razón
social, contenido neto, registro sanitario, fecha de expiración, precio y país
de origen. -/
example : (rotuloDeAlimentos.filter (· ∈ rotuloDeMedicamentos true)).length = 9 := by decide

/-- Un rótulo de alimento que cumple el Art. 14 ya hace la advertencia del
Art. 13 (literal l), aunque el Art. 13 pide además letras resaltadas. -/
theorem rotulo_de_alimento_indica_transgenico {presentes : List DatoRotulo}
    (h : cumpleLista rotuloDeAlimentos presentes = true) :
    DatoRotulo.indicacionArtificialIrradiadoOTransgenico ∈ presentes :=
  presente_de_cumple h (by decide)

/-- Un rótulo de alimento sin lote no cumple. -/
example : faltantes rotuloDeAlimentos
    [.nombre, .marcaComercial, .razonSocial, .contenidoNeto, .registroSanitario,
      .valorNutricional, .fechaDeExpiracion, .listaDeIngredientes, .precioDeVentaAlPublico,
      .paisDeOrigen, .indicacionArtificialIrradiadoOTransgenico] = [.lote] := by decide

/-! ## Art. 16: bienes durables -/

/-- Lo que se informa además de un bien durable. -/
inductive DatoDurable where
  | seguridadDeUso
  | instruccionesDeManejo
  | advertencias
  deriving DecidableEq, Repr

/-- Art. 16: "cuando se trate de bienes de naturaleza durable, se deberá
informar sobre la seguridad de uso, instrucciones sobre un adecuado manejo y
advertencias." -/
def datosDeBienDurable : List DatoDurable := [.seguridadDeUso, .instruccionesDeManejo, .advertencias]

/-! ## Art. 21: comprobante adicional -/

/-- Lo que consta en el comprobante adicional. -/
inductive DatoComprobante where
  | firmaDeLasPartes
  | lugarDeEntrega
  | fechaDeEntrega
  | consecuenciasDelIncumplimiento
  | componentesYMateriales
  | precioPorUnidad
  | precioDeManoDeObra
  | terminosDeLaObligacion
  deriving DecidableEq, Repr

/-- Art. 21: si al momento de la transacción no se entrega el bien o no se
presta el servicio, "deberá extenderse un comprobante adicional firmado por
las partes, en el que constará el lugar y la fecha en la que se lo hará y las
consecuencias del incumplimiento o retardo." En los servicios, "el comprobante
adicional deberá detallar además, los componentes y materiales que se empleen
con motivo de la prestación del servicio, el precio por unidad de los mismos y
de la mano de obra; así como los términos en que el proveedor se obliga, en
los casos en que el uso práctico lo permita." -/
def datosDelComprobante (esServicio usoPracticoLoPermite : Bool) : List DatoComprobante :=
  [.firmaDeLasPartes, .lugarDeEntrega, .fechaDeEntrega, .consecuenciasDelIncumplimiento] ++
    (if esServicio then [.componentesYMateriales, .precioPorUnidad, .precioDeManoDeObra] else []) ++
    (if esServicio && usoPracticoLoPermite then [.terminosDeLaObligacion] else [])

/-- Un bien: cuatro datos. Un servicio: siete, u ocho si el uso práctico
permite detallar los términos. -/
example : (datosDelComprobante false true).length = 4 ∧
    (datosDelComprobante true false).length = 7 ∧
    (datosDelComprobante true true).length = 8 := by decide

/-- Lo que se exige para un bien también se exige para un servicio. -/
theorem comprobante_de_bien_incluido (u : Bool) {d : DatoComprobante}
    (h : d ∈ datosDelComprobante false u) : d ∈ datosDelComprobante true u := by
  simp [datosDelComprobante] at h ⊢
  rcases h with h | h | h | h <;> simp [h]

/-! ## Art. 46: promociones, concursos y sorteos -/

/-- Lo que señala una promoción u oferta especial. -/
structure AnuncioDePromocion where
  tiempoDeDuracion : Bool
  precioAnterior : Bool
  precioNuevo : Bool
  beneficioParaElConsumidor : Bool
  deriving DecidableEq, Repr

/-- Art. 46: "Toda promoción u oferta especial deberá señalar, además del
tiempo de duración de la misma, el precio anterior del bien o servicio y el
nuevo precio o, en su defecto, el beneficio que obtendría el consumidor, en
caso de aceptarla." -/
def promocionValida (a : AnuncioDePromocion) : Bool :=
  a.tiempoDeDuracion && ((a.precioAnterior && a.precioNuevo) || a.beneficioParaElConsumidor)

/-- Sin la duración, ninguna promoción es válida. -/
theorem promocion_sin_duracion (a : AnuncioDePromocion) (h : a.tiempoDeDuracion = false) :
    promocionValida a = false := by
  simp [promocionValida, h]

/-- Anunciar solo el precio nuevo no basta. -/
example : promocionValida ⟨true, false, true, false⟩ = false := by decide

example : promocionValida ⟨true, true, true, false⟩ = true := by decide

/-- Lo que se informa de un concurso o sorteo. -/
inductive DatoSorteo where
  | montoONumeroDePremios
  | plazoParaReclamar
  | lugarParaReclamar
  deriving DecidableEq, Repr

/-- Art. 46: en concursos o sorteos, "el anunciante deberá informar al público
sobre el monto o número de premios de aquellos, el plazo y el lugar donde se
podrán reclamar." -/
def datosDeSorteo : List DatoSorteo := [.montoONumeroDePremios, .plazoParaReclamar, .lugarParaReclamar]

end LeyesEcuador.DefensaConsumidor
