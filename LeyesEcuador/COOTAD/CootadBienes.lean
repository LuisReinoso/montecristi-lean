import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea

/-!
# Bienes de los GAD (COOTAD, Arts. 423 a 461)

Autor: Daniel Sánchez

Con qué votación cambia de categoría o se vende un bien, cuánto suelo cede un
urbanizador, qué se paga por usar con fines de lucro un bien afectado al
servicio público, cómo se remata un bien mueble, con qué plazos se paga una
expropiación en títulos, cuándo revierte un comodato y a qué se imputa cada
pago.
-/

namespace LeyesEcuador.COOTAD

open Constitucion

/-! ## Arts. 423 y 436: votaciones sobre bienes -/

/-- Art. 423: los bienes pueden pasar de una categoría a otra "previa
resolución del órgano de legislación del gobierno autónomo descentralizado con
el voto favorable de las dos terceras partes de sus miembros." Los bienes de uso
público pasan "solo excepcionalmente a la categoría de bienes de dominio privado,
salvo las quebradas con sus taludes y franjas de protección, los esteros y los ríos
con sus lechos y sus zonas de remanso y protección; parques, canchas, zonas de
reserva e instalaciones que se encuentren al servicio directo de la comunidad." -/
def cambioDeCategoriaAprobado (votos miembros : Nat) (excluidoQuePasaADominioPrivado : Bool) :
    Bool :=
  alMenos 2 3 votos miembros && !excluidoQuePasaADominioPrivado

/-- Ni con todos los votos un parque pasa a dominio privado. -/
example : cambioDeCategoriaAprobado 9 9 true = false ∧ cambioDeCategoriaAprobado 6 9 false = true := by
  decide

/-- Art. 436: los consejos, concejos o juntas podrán autorizar la venta,
donación, hipoteca y permuta de inmuebles de uso privado "con el voto de los
dos tercios de los integrantes. Para la autorización no se podrá contemplar un
valor inferior al de la propiedad, de acuerdo con el registro o catastro
municipal actualizado." Y: "La donación únicamente procederá entre instituciones del
sector público." -/
def transferenciaAutorizada (votos integrantes valorAutorizado valorCatastral : Nat)
    (esDonacion entreInstitucionesPublicas : Bool) : Bool :=
  alMenos 2 3 votos integrantes && valorCatastral ≤ valorAutorizado &&
    (!esDonacion || entreInstitucionesPublicas)

example : transferenciaAutorizada 6 9 (usd 50000) (usd 50000) false false = true := by decide
example : transferenciaAutorizada 6 9 (usd 50000) (usd 50000) true false = false := by decide
example : transferenciaAutorizada 6 9 (usd 49999) (usd 50000) false false = false := by decide
example : transferenciaAutorizada 5 9 (usd 60000) (usd 50000) false false = false := by decide

/-! ## Art. 424: áreas verdes y comunitarias -/

/-- Art. 424: "Se entregará como mínimo el quince por ciento (15%) calculado del
área útil urbanizable del terreno o predio a urbanizar en calidad de áreas
verdes y equipamiento comunitario", "destinando exclusivamente para áreas
verdes al menos el cincuenta por ciento de la superficie entregada". "La
entrega de áreas verdes, comunitarias y de vías no excederá del treinta y cinco
por ciento (35%) del área útil urbanizable del terreno o predio." Áreas en
metros cuadrados. -/
def cesionValida (areaUtil areasVerdesYComunitarias areasVerdes vias : Nat) : Bool :=
  areaUtil * 15 ≤ areasVerdesYComunitarias * 100 &&
    areasVerdesYComunitarias ≤ areasVerdes * 2 &&
    (areasVerdesYComunitarias + vias) * 100 ≤ areaUtil * 35

/-- Un predio de 10 000 m² cede 1 500 m², la mitad en áreas verdes, y 2 000 m² de vías. -/
example : cesionValida 10000 1500 750 2000 = true := by decide
/-- Con 2 001 m² de vías pasa del treinta y cinco por ciento. -/
example : cesionValida 10000 1500 750 2001 = false := by decide

/-- Art. 424: "En el caso de predios con una superficie inferior a tres mil
metros cuadrados, la municipalidad o distrito metropolitano, podrá optar entre
exigir la entrega del porcentaje establecido en los incisos previos de áreas
verdes y equipamiento comunitario del área útil del terreno o su compensación
en dinero según el avalúo catastral del porcentaje antes indicado". -/
def puedeCompensarseEnDinero (superficieM2 : Nat) : Bool := superficieM2 < 3000

/-- Compensación en dinero: el avalúo catastral del quince por ciento. -/
def compensacionEnDinero (avaluoCatastralDelAreaUtil : Centavos) : Centavos :=
  porcentaje 15 avaluoCatastralDelAreaUtil

/-! ## Art. 434: uso con fines de lucro -/

/-- Art. 434: si por excepción se autoriza el uso con fines de lucro de un bien
afectado al servicio público, se fija "el pago de una tasa o prestación
patrimonial equivalente al menos al cincuenta por ciento (50%) de las
utilidades líquidas que percibiere el usuario." -/
def tasaPorUsoLucrativoValida (tasa utilidadesLiquidas : Centavos) : Bool :=
  porcentaje 50 utilidadesLiquidas ≤ tasa

/-! ## Art. 443: remate de bienes muebles -/

/-- Art. 443: "La venta de los bienes muebles se hará a través del portal de
compras públicas, cuando el precio base de remate sea igual o superior al de
cotización". "Cuando el valor no supere la base señalada, se rematarán al
martillo". -/
inductive FormaDeRemate where
  | portalDeComprasPublicas
  | alMartillo
  deriving Repr, DecidableEq

def formaDeRemate (precioBase baseDeCotizacion : Centavos) : FormaDeRemate :=
  if baseDeCotizacion ≤ precioBase then .portalDeComprasPublicas else .alMartillo

/-! ## Art. 452: pago de la expropiación en títulos -/

/-- Art. 452: el pago puede hacerse "mediante títulos de crédito negociables,
con vencimientos semestrales con un plazo no mayor a veinticinco años." Si un
plan de títulos cumple, con los meses entre vencimientos y el plazo total en
años. "Del valor a pagar, se descontarán los impuestos, tasas y contribuciones
que el titular esté adeudando por el inmueble expropiado." -/
def titulosValidos (mesesEntreVencimientos aniosDePlazo : Nat) : Bool :=
  mesesEntreVencimientos = 6 && aniosDePlazo ≤ 25

def valorAPagarPorExpropiacion (valor deudasDelInmueble : Centavos) : Centavos :=
  valor - deudasDelInmueble

/-- Con títulos semestrales a veinticinco años hay a lo más cincuenta vencimientos. -/
theorem a_lo_mas_cincuenta_vencimientos (m a : Nat) (h : titulosValidos m a = true) :
    a * 12 / m ≤ 50 := by
  simp only [titulosValidos, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, ha⟩ := h
  omega

/-! ## Art. 460: forma de los contratos y comodato -/

/-- Art. 460: "Los contratos de arrendamiento de locales en los que la cuantía
anual de la pensión sea menor de la base para el procedimiento de cotización,
no estarán obligados a la celebración de escritura pública." -/
def arrendamientoRequiereEscritura (pensionAnual baseDeCotizacion : Centavos) : Bool :=
  baseDeCotizacion ≤ pensionAnual

/-- Art. 460: en el comodato, "Si en el plazo de tres años no se hubiese dado el
uso correspondiente se procederá a su inmediata reversión." -/
def comodatoRevierte (mesesSinElUsoConvenido : Nat) : Bool := 36 ≤ mesesSinElUsoConvenido

/-! ## Art. 461: imputación de los pagos -/

/-- Art. 461: "Todo pago se imputará, en primer término, a las costas; en
segundo lugar, a los intereses; y, en último, al capital." Lo que cubre un
pago de costas, intereses y capital, en ese orden. -/
def imputarPago (pago costas intereses capital : Centavos) : Centavos × Centavos × Centavos :=
  let aCostas := min pago costas
  let aIntereses := min (pago - aCostas) intereses
  let aCapital := min (pago - aCostas - aIntereses) capital
  (aCostas, aIntereses, aCapital)

/-- Un pago de US$ 1 000 con US$ 100 de costas y US$ 300 de intereses deja
US$ 600 para el capital. -/
example : imputarPago (usd 1000) (usd 100) (usd 300) (usd 5000) = (usd 100, usd 300, usd 600) := by
  decide

/-- Nada va al capital mientras queden costas o intereses sin cubrir. -/
theorem capital_al_final (p c i k : Centavos) (h : p < c + i) :
    (imputarPago p c i k).2.2 = 0 := by
  simp only [imputarPago, Centavos] at *
  omega

/-- La imputación nunca reparte más que el pago. -/
theorem imputacion_no_excede (p c i k : Centavos) :
    let r := imputarPago p c i k
    r.1 + r.2.1 + r.2.2 ≤ p := by
  simp only [imputarPago, Centavos] at *
  omega

end LeyesEcuador.COOTAD
