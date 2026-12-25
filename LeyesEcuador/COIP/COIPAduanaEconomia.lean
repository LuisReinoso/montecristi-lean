import LeyesEcuador.COIP.COIPAdministracionTributos

/-!
# Contrabando, régimen monetario, delitos económicos y lavado de activos (COIP, Arts. 301 a 320.1)

Autor: Daniel Sánchez

Las penas del contrabando y los demás delitos aduaneros con sus agravantes, de los delitos contra
el régimen monetario, de los delitos económicos (pánico, agiotaje, usura, mercado de valores,
seguros), del lavado de activos y de la corrupción en el sector privado.

Los umbrales en salarios básicos unificados se comparan en centavos con el salario que el usuario
entrega. El lavado de activos se gradúa por el monto; la frase de siete a diez años del numeral 2
del Art. 317, que no nombra monto, queda fuera del modelo (I-520).
-/

namespace LeyesEcuador.COIP

open Acuerdos

/-! ## Arts. 301 a 303: contrabando y agravantes aduaneras -/

/-- Art. 301: quien evada el control aduanero sobre mercancías "cuya cuantía sea igual o superior a
diez salarios básicos unificados del trabajador en general" "será sancionada con pena privativa de
libertad de tres a cinco años, multa de hasta seis veces el valor en aduana de la mercancía objeto
del delito". La pena y la multa máxima en centavos; `none` bajo el umbral. -/
def contrabando (cuantia valorEnAduana sbu : Nat) : Option (Rango × Nat) :=
  if 10 * sbu ≤ cuantia then some (rangoAnios 3 5, 6 * valorEnAduana) else none

/-- Con el salario de 2026, mercancía de US$ 4.820 (diez salarios) ya es contrabando. -/
example : (salarioBasico 2026).map (fun s => (contrabando (usd 4820) 0 s).isSome) = some true ∧
    (salarioBasico 2026).map (fun s => (contrabando (usd 4819) 0 s).isSome) = some false := by
  decide

/-- Art. 301, numeral 2: la mercancía sin documentos, "siempre y cuando no pueda justificarse el
origen lícito de dichas mercancías dentro de las setenta y dos horas posteriores al
descubrimiento." Según la sentencia 14-19-CN/20, presentar los documentos dentro de ese plazo
impide a la Fiscalía iniciar la acción. -/
def fiscaliaPuedeIniciarPorFaltaDeDocumentos (horasDesdeElDescubrimiento : Nat)
    (documentosPresentados : Bool) : Bool :=
  !documentosPresentados && decide (72 < horasDesdeElDescubrimiento)

/-- Art. 302: el mal uso de exenciones sobre mercancías "cuya cuantía sea superior a ciento
cincuenta salarios básicos unificados del trabajador en general" "será sancionada con pena privativa
de libertad de tres a cinco años y multa de hasta diez veces el valor de los tributos que se
pretendió evadir."

Art. 302: quien adquiera o use esas mercancías "será sancionada de acuerdo con la gravedad del
delito con pena privativa de libertad de uno a tres años." -/
def malUsoExenciones (cuantia sbu : Nat) (adquirente : Bool) : Option Rango :=
  if 150 * sbu < cuantia then some (if adquirente then rangoAnios 1 3 else rangoAnios 3 5)
  else none

/-- Art. 303: "Cuando concurran una o más de las siguientes circunstancias serán sancionadas con el
máximo de la pena prevista en los artículos anteriores".

Art. 303, numeral 6: "Los tributos causados de las mercancías sea superior a trescientos salarios
básicos unificados del trabajador en general."

Art. 303: para el servidor público, "la incapacidad para el desempeño de un puesto, cargo, función o
dignidad en el sector público por el doble de la pena privativa de libertad". -/
def agravanteAduanera (r : Rango) : Rango := ⟨r.max, r.max⟩

def tributosAgravan (tributos sbu : Nat) : Bool := decide (300 * sbu < tributos)

def incapacidadServidorAduanero (penaImpuesta : Nat) : Nat := 2 * penaImpuesta

/-! ## Arts. 304 a 316: régimen monetario y delitos económicos -/

/-- Art. 304: el tráfico de moneda adulterada "será sancionada con pena privativa de libertad de uno
a tres años."

Art. 305: los instrumentos para falsificar moneda "será sancionada con pena privativa de libertad de
tres a cinco años."

Art. 306: la falsificación de moneda "será sancionada con pena privativa de libertad de cinco a
siete años." -/
def delitosMonetarios : Fin 3 → Rango
  | 0 => rangoAnios 1 3
  | 1 => rangoAnios 3 5
  | 2 => rangoAnios 5 7

/-- Art. 307: el pánico económico "será sancionada con pena privativa de libertad de cinco a siete
años." -/
def panicoEconomico : Rango := rangoAnios 5 7

/-- Art. 308: el agiotaje: "Será sancionada con pena privativa de libertad de uno a tres años". -/
def agiotaje : Rango := rangoAnios 1 3

/-- Art. 309: quien preste "y estipule un interés mayor que el permitido por ley, será sancionada con
pena privativa de libertad de cinco a siete años."

Art. 309: "Cuando el perjuicio se extienda a más de cinco personas, será sancionada con pena
privativa de libertad de siete a diez años."

La tasa pactada y la máxima permitida, en puntos básicos; el número de víctimas. `none` si la tasa
no pasa de la permitida. -/
def usura (tasaPactada tasaMaxima victimas : Nat) : Option Rango :=
  if tasaMaxima < tasaPactada then
    some (if 5 < victimas then rangoAnios 7 10 else rangoAnios 5 7)
  else none

example : usura 2001 2000 6 = some (rangoAnios 7 10) ∧ usura 2000 2000 6 = none := by decide

/-- Art. 310: la divulgación de información financiera reservada "será sancionada con pena privativa
de libertad de tres a cinco años."

Art. 311: el ocultamiento de información a socios o acreedores "será sancionada con pena privativa
de libertad de tres a cinco años."

Art. 312: "Serán sancionadas con pena privativa de libertad de tres a cinco años" las falsedades de
información en el mercado de valores.

Art. 313: las defraudaciones bursátiles, "será sancionada con pena privativa de libertad de tres a
cinco años".

Art. 315: la autorización indebida de seguros, "serán sancionados con pena privativa de libertad de
tres a cinco años." Los cinco tipos comparten el rango. -/
def delitosFinancieros : List Rango := List.replicate 5 (rangoAnios 3 5)

/-- Art. 314: "Serán sancionadas con pena privativa de libertad de tres a cinco años" las falsedades
documentales en el mercado de valores.

Art. 314, numeral 1: "Si este delito es cometido por servidoras o servidores públicos, serán
sancionados con pena privativa de libertad de siete a diez años." -/
def falsedadMercadoValores (servidorPublico : Bool) : Rango :=
  if servidorPublico then rangoAnios 7 10 else rangoAnios 3 5

/-- Art. 316: las operaciones indebidas de seguros: "Será sancionada con pena privativa de libertad
de uno a tres años". -/
def operacionesIndebidasSeguros : Rango := rangoAnios 1 3

/-! ## Arts. 317 a 320.1: lavado de activos y corrupción privada -/

/-- Art. 317, numeral 1: "Con pena privativa de libertad de cinco a siete años cuando el monto de
los activos objeto del delito sea inferior a cien salarios básicos unificados del trabajador en
general."

Art. 317, numeral 2, literal a: "Cuando el monto de los activos objeto del delito sea igual o
superior a cien salarios básicos unificados del trabajador en general."

Art. 317, numeral 3: "Con pena privativa de libertad de diecinueve a veintidós años, en los
siguientes casos".

Art. 317, numeral 3, literal a: "Cuando el monto de los activos objeto del delito supere los
doscientos salarios básicos unificados del trabajador en general."

Art. 317: "El máximo de las penas privativas de libertad previstas en el presente artículo se
impondrá cuando para la realización de las conductas se efectuaren operaciones de cambio o de
comercio exterior, o se introdujeren mercancías al territorio nacional."

La pena según el monto, en centavos, y las circunstancias de los literales b y c de los numerales 2
y 3, que se reciben como dato (I-520). -/
def lavadoActivos (monto sbu : Nat) (circunstanciaNumeral2 circunstanciaNumeral3
    cambioComercioExteriorOMercancias : Bool) : Rango :=
  let r :=
    if 200 * sbu < monto || circunstanciaNumeral3 then rangoAnios 19 22
    else if 100 * sbu ≤ monto || circunstanciaNumeral2 then rangoAnios 10 13
    else rangoAnios 5 7
  if cambioComercioExteriorOMercancias then ⟨r.max, r.max⟩ else r

/-- Art. 317: "el lavado de activos también se sanciona con una multa equivalente al quintuplo del
monto de los activos del delito". -/
def multaLavado (monto : Nat) : Nat := 5 * monto

/-- Con el salario de 2026: US$ 48.199 de activos, cinco a siete años; US$ 48.200, diez a trece;
US$ 96.401, diecinueve a veintidós. -/
example : (salarioBasico 2026).map (fun s => lavadoActivos (usd 48199) s false false false) =
      some (rangoAnios 5 7) ∧
    (salarioBasico 2026).map (fun s => lavadoActivos (usd 48200) s false false false) =
      some (rangoAnios 10 13) ∧
    (salarioBasico 2026).map (fun s => lavadoActivos (usd 96401) s false false false) =
      some (rangoAnios 19 22) := by decide

/-- La pena del lavado nunca baja cuando el monto crece. -/
theorem lavado_crece (a b s : Nat) (c2 c3 e : Bool) (h : a ≤ b) :
    (lavadoActivos a s c2 c3 e).max ≤ (lavadoActivos b s c2 c3 e).max := by
  unfold lavadoActivos
  by_cases h1 : 200 * s < a <;> by_cases h2 : 200 * s < b <;> by_cases h3 : 100 * s ≤ a <;>
    by_cases h4 : 100 * s ≤ b <;> cases c2 <;> cases c3 <;> cases e <;>
    simp [h1, h2, h3, h4, rangoAnios, anios] <;> omega

/-- Art. 319: la omisión de control de lavado de activos "será sancionada con pena privativa de
libertad de seis meses a un año." -/
def omisionControlLavado : Rango := ⟨meses 6, anios 1⟩

/-- Art. 320: la simulación de exportaciones o importaciones "será sancionada con pena privativa de
libertad de tres a cinco años." -/
def simulacionComercioExterior : Rango := rangoAnios 3 5

/-- Art. 320.1: los actos de corrupción en el sector privado "será sancionada con pena privativa de
libertad de cinco a siete años, y multa de quinientos a mil salarios básicos unificados del
trabajador en general."

Art. 320.1: "Si los sujetos señalados en el primer y segundo párrafo, ejecutan los actos o no
realizan el acto debido, serán sancionados con pena privativa de libertad de siete a diez años."

Art. 320.1: "Se aplicará el máximo de la pena para la conducta señalada si se comprueba beneficio
económico o inmaterial a un tercero". -/
def corrupcionPrivada (ejecutaElActo agravada : Bool) : Rango :=
  let r := if ejecutaElActo then rangoAnios 7 10 else rangoAnios 5 7
  if agravada then ⟨r.max, r.max⟩ else r

def multaCorrupcionPrivada : Rango := multaSBU 500 1000

/-- La corrupción privada pesa un escalón más que el cohecho público equivalente (Art. 280). -/
theorem corrupcion_privada_y_cohecho :
    corrupcionPrivada false false = cohecho 1 false ∧
      corrupcionPrivada true false = cohecho 2 false := by decide

def aduanaEconomia : List Rango :=
  [rangoAnios 3 5, rangoAnios 1 3, delitosMonetarios 0, delitosMonetarios 1, delitosMonetarios 2,
    panicoEconomico, agiotaje, rangoAnios 5 7, rangoAnios 7 10, falsedadMercadoValores true,
    operacionesIndebidasSeguros, rangoAnios 10 13, rangoAnios 19 22, omisionControlLavado,
    simulacionComercioExterior] ++ delitosFinancieros

/-- Todos los rangos de los Arts. 301 a 320.1 están bien formados y caben en el Art. 59. -/
theorem aduana_economia_validos : rangosValidos aduanaEconomia = true := by decide

/-- Todos tienen numeral en el Art. 70. -/
theorem aduana_economia_con_multa : rangosConMulta aduanaEconomia = true := by decide

end LeyesEcuador.COIP
