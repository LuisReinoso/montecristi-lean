import LeyesEcuador.CodigoCivil.CivilHerencia

/-!
# Donaciones entre vivos (Código Civil, Arts. 1401 a 1461)

Autor: Daniel Sánchez

> La donación entre vivos que no se insinuare, sólo tendrá efecto hasta el valor
> de ochocientos dólares de los Estados Unidos de América, y será nula en el
> exceso.

Los montos están en centavos (I-01). Los plazos de años se cuentan en meses
completos (I-1505).

Lean prueba que la donación sin insinuación nunca vale más de ochocientos
dólares (Art. 1417), que el descuento del gravamen (Art. 1421) y el valor de los
servicios (Art. 1450) solo reducen lo que debe insinuarse, y que la sustitución
de los acreedores del Art. 1410 reparte igual que la del Art. 1261.
-/

namespace LeyesEcuador.CodigoCivil.Donaciones

open LeyesEcuador.CodigoCivil

/-! ## Art. 1410: repudio en perjuicio de los acreedores -/

/-- Art. 1410: los acreedores podrán sustituirse al deudor que repudia "hasta el
valor de sus créditos; y del sobrante, si lo hubiere, se aprovechará el
tercero." Lo que se llevan los acreedores. -/
def paraLosAcreedores (valor creditos : Nat) : Nat := min valor creditos

/-- Art. 1410: lo que aprovecha el tercero. -/
def paraElTercero (valor creditos : Nat) : Nat := valor - creditos

theorem como_el_art_1261 (v c : Nat) :
    paraLosAcreedores v c = Herencia.aceptadoPorLosAcreedores v c ∧
      paraElTercero v c = Herencia.sobranteRepudiado v c :=
  ⟨rfl, rfl⟩

/-! ## Arts. 1417, 1418, 1421 y 1450: insinuación -/

/-- Art. 1417: tope de la donación no insinuada. -/
def topeSinInsinuacion : Nat := usd 800

/-- Art. 1417: lo que vale una donación según se haya insinuado o no. -/
def efectoDeLaDonacion (valorSujeto : Nat) (insinuada : Bool) : Nat :=
  if insinuada then valorSujeto else min valorSujeto topeSinInsinuacion

theorem sin_insinuacion_no_pasa_de_800 (v : Nat) : efectoDeLaDonacion v false ≤ usd 800 :=
  Nat.min_le_right _ _

/-- Art. 1418: "Cuando lo que se dona es el derecho de percibir una cantidad
periódicamente, será necesaria la insinuación, siempre que la suma de las
cantidades que han de percibirse en un quinquenio, excediere de ochocientos
dólares de los Estados Unidos de América." Pago mensual, sesenta meses. -/
def periodicaRequiereInsinuacion (pagoMensual : Nat) : Bool :=
  decide (topeSinInsinuacion < 60 * pagoMensual)

example : periodicaRequiereInsinuacion 1333 = false ∧ periodicaRequiereInsinuacion 1334 = true := by
  decide

/-- Art. 1421: las donaciones con gravamen pecuniario "no están sujetas a
insinuación, sino con descuento del gravamen." Valor sujeto a insinuación. -/
def sujetoConGravamen (valor gravamen : Nat) : Nat := valor - gravamen

/-- Art. 1450: "Las donaciones remuneratorias, en cuanto equivalgan al valor de
los servicios remunerados, no son rescindibles ni revocables; y en cuanto
excedan a este valor, deberán insinuarse." -/
def sujetoRemuneratorio (valor valorDeLosServicios : Nat) : Nat := valor - valorDeLosServicios

/-- Lo que debe insinuarse, en ambos casos, nunca pasa del valor donado. -/
theorem descuentos_no_aumentan (v g : Nat) :
    sujetoConGravamen v g ≤ v ∧ sujetoRemuneratorio v g ≤ v := by
  simp only [sujetoConGravamen, sujetoRemuneratorio]
  omega

/-- Donación remuneratoria de US$ 3.000 por servicios de US$ 2.500, sin
insinuar: vale la parte de los servicios y la parte no insinuada hasta el tope,
es decir US$ 3.000. -/
example : usd 2500 + efectoDeLaDonacion (sujetoRemuneratorio (usd 3000) (usd 2500)) false = usd 3000 := by
  decide

/-! ## Arts. 1434 y 1437: responsabilidad del donatario -/

/-- Art. 1434: el donatario a título universal responde "de las deudas
anteriores a la donación, o de las futuras que no excedan de una cantidad
específica determinada por el donante en la escritura de donación." Art. 1437:
"no se extenderá en ningún caso sino hasta lo que al tiempo de la donación hayan
valido las cosas donadas". -/
def respondeElDonatario (deudasAnteriores deudasFuturas cantidadFijada valorDonado : Nat) : Nat :=
  min (deudasAnteriores + min deudasFuturas cantidadFijada) valorDonado

theorem hasta_lo_donado (a f c v : Nat) : respondeElDonatario a f c v ≤ v := Nat.min_le_right _ _

/-! ## Arts. 1443 y 1446: plazos de las acciones -/

/-- Art. 1443: la acción rescisoria por mora del donatario "termina en cuatro
años, contados desde el día en que el donatario haya incurrido en mora de
cumplir la obligación impuesta." -/
def rescisoriaVigente (mesesDesdeLaMora : Nat) : Bool := decide (mesesDesdeLaMora < 48)

/-- Art. 1446: "La acción revocatoria termina en cuatro años, contados desde que
el donante tuvo conocimiento del hecho ofensivo, y se extingue por su muerte; a
menos que haya sido intentada judicialmente durante su vida, o que el hecho
ofensivo haya producido la muerte del donante, o ejecutándose después de
ella." -/
def revocatoriaVigente (mesesDesdeElConocimiento : Nat) (donanteMuerto seTransmite : Bool) : Bool :=
  decide (mesesDesdeElConocimiento < 48) && (!donanteMuerto || seTransmite)

theorem mismo_cuadrienio (m : Nat) : revocatoriaVigente m false false = rescisoriaVigente m := by
  simp [revocatoriaVigente, rescisoriaVigente]

end LeyesEcuador.CodigoCivil.Donaciones
