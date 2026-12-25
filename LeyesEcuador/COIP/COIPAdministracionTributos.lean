import LeyesEcuador.COIP.COIPJusticiaAdministracion

/-!
# Administración pública (cierre), régimen de desarrollo y administración aduanera (COIP, Arts. 283 a 300)

Autor: Daniel Sánchez

Las penas del ataque o resistencia, el tráfico de influencias, el testaferrismo, los delitos de
servidores militares y policiales, los sobreprecios en contratación pública, dos contravenciones,
el enriquecimiento privado no justificado, la defraudación tributaria y los delitos aduaneros.

La defraudación tributaria (Art. 298) agrupa veinte conductas en cuatro grupos de pena; los montos
de cien salarios básicos que agravan algunos grupos se comparan en centavos con el salario que el
usuario entrega. La defraudación y la receptación aduaneras exigen mercancías de más de ciento
cincuenta salarios básicos.
-/

namespace LeyesEcuador.COIP

open Acuerdos

/-- Art. 283: el ataque o resistencia a servidores públicos "serán sancionadas con pena privativa de
libertad de seis meses a dos años."

Art. 283: si la comenten muchas personas con concierto previo, "serán sancionadas con pena privativa
de libertad de uno a tres años."

Art. 283: "si las personas, además, están armadas, serán sancionadas con pena privativa de libertad
de tres a cinco años." -/
def ataqueResistencia : Fin 3 → Rango
  | 0 => ⟨meses 6, anios 2⟩
  | 1 => rangoAnios 1 3
  | 2 => rangoAnios 3 5

/-- Art. 283: quien incite a la Fuerza Pública "será sancionada con pena privativa de libertad
establecida para cada caso incrementada en un tercio." El aumento cae sobre los dos extremos
(I-518).

Art. 283: si de la incitación resultan lesiones, "será sancionada con pena privativa de libertad de
cinco a siete años y si se produce la muerte, será sancionada con pena privativa de libertad de
veintidós a veintiséis años." -/
def incitacionFuerzaPublica (caso : Fin 3) : Rango := lesionesPorAbandono (ataqueResistencia caso)

def incitacionConLesiones : Rango := rangoAnios 5 7

def incitacionConMuerte : Rango := rangoAnios 22 26

/-- Art. 284: la ruptura de sellos "será sancionada con pena privativa de libertad de uno a tres
años." -/
def rupturaSellos : Rango := rangoAnios 1 3

/-- Art. 285: el tráfico de influencias "serán sancionados con pena privativa de libertad de tres a
cinco años."

Art. 285: "Se aplicará el máximo de la pena prevista cuando se cometa aprovechándose de una
declaratoria de emergencia o estado de excepción."

Art. 286: la oferta de tráfico de influencias "será sancionada con pena privativa de libertad de
tres a cinco años."

Art. 285: la persona jurídica paga "una multa de quinientos a mil salarios básicos unificados del
trabajador en general." -/
def traficoInfluencias (emergencia : Bool) : Rango := cohecho 0 emergencia

/-- El tráfico de influencias y su oferta pesan como el cohecho simple (Art. 280). -/
theorem influencias_como_cohecho (e : Bool) : traficoInfluencias e = cohecho 0 e := rfl

/-- Art. 287: quien ejerza funciones públicas sin autorización "será sancionada con pena privativa de
libertad de uno a tres años."

Art. 287: quien siga en funciones tras ser destituido o suspendido "será sancionada con pena
privativa de libertad de seis meses a un año." -/
def usurpacionFunciones (trasDestitucion : Bool) : Rango :=
  if trasDestitucion then ⟨meses 6, anios 1⟩ else rangoAnios 1 3

/-- Art. 288: el uso de la fuerza pública contra órdenes de autoridad "serán sancionados con pena
privativa de libertad de uno a tres años." -/
def usoFuerzaPublica : Rango := rangoAnios 1 3

/-- Art. 289: el testaferrismo "será sancionada con pena privativa de libertad de tres a cinco
años."

Art. 289: si los bienes vienen del tráfico de drogas, la trata o la delincuencia organizada, "será
sancionada con la misma pena del delito que se encubre."

Art. 289: la persona jurídica, "extinción y multa de multa de quinientos a mil salarios básicos
unificados del trabajador en general." La pena del testaferro, dada la del delito encubierto si es
de los que nombra el inciso tercero. -/
def testaferrismo (delitoEncubierto : Option Rango) : Rango := delitoEncubierto.getD (rangoAnios 3 5)

/-- El testaferro del tráfico de gran escala recibe veintidós a veintiséis años. -/
example : testaferrismo (some Escala.gran.pena) = rangoAnios 22 26 := rfl

/-- Art. 290: los servidores que ponen en riesgo bienes institucionales "será sancionado con pena
privativa de libertad de uno a tres años". -/
def bienesInstitucionales : Rango := rangoAnios 1 3

/-- Art. 291: la elusión de responsabilidades "será sancionado con pena privativa de libertad de
seis meses a un año." -/
def elusionResponsabilidades : Rango := ⟨meses 6, anios 1⟩

/-- Art. 292: la alteración de evidencias "será sancionado con pena privativa de libertad de uno a
tres años." -/
def alteracionEvidencias : Rango := rangoAnios 1 3

/-- Art. 293: el uso excesivo de la fuerza que produce lesiones "será sancionado con pena privativa
de libertad que corresponda, según las reglas de lesiones."

Art. 293: si se produce la muerte, "la servidora o servidor será sancionado con pena privativa de
libertad de siete a diez años." -/
def extralimitacion (lesiones : Option Rango) (muerte : Bool) : Option Rango :=
  if muerte then some (rangoAnios 7 10) else lesiones

/-- La extralimitación con muerte pesa más que el homicidio culposo (Art. 145) y menos que el
homicidio (Art. 144). -/
theorem extralimitacion_entre_homicidios :
    homicidioCulposo.max < (rangoAnios 7 10).min ∧ (rangoAnios 7 10).max = homicidio.min := by
  decide

/-- Art. 294: el abuso de facultades "será sancionado con pena privativa de libertad de uno a tres
años". -/
def abusoFacultades : Rango := rangoAnios 1 3

/-- Art. 294.1: los sobreprecios en contratación pública "serán sancionados con pena privativa de
libertad de cinco a siete años."

Art. 294.1: en emergencia o estado de excepción, "serán sancionadas con el máximo de la pena
prevista." La Corte Constitucional expulsó el requisito del informe de la Contraloría y su plazo
(sentencia 129-21-IN/25). -/
def sobreprecios (emergencia : Bool) : Rango := cohecho 1 emergencia

/-- Art. 295: la negativa a prestar auxilio "será sancionado con pena privativa de libertad de
quince a treinta días."

Art. 296: el uso de uniformes o insignias ajenas "será sancionada con pena privativa de libertad de
quince a treinta días." -/
def contravencionAdministracion : Rango := ⟨15, 30⟩

/-- Art. 297: el incremento patrimonial no justificado "mayor a doscientos salarios básicos
unificados del trabajador en general, será sancionada con pena privativa de libertad de tres a
cinco años." Incremento y salario en centavos; `none` si no pasa del umbral. -/
def enriquecimientoPrivado (incremento sbu : Nat) : Option Rango :=
  if 200 * sbu < incremento then some (rangoAnios 3 5) else none

/-- El particular responde solo desde donde el servidor público ya está en el segundo tramo
(Art. 279): para el mismo incremento, nunca pesa más. -/
theorem privado_no_mas_que_publico (i s : Nat) (r : Rango) (h : enriquecimientoPrivado i s = some r) :
    r.max ≤ (enriquecimientoIlicito i s).max := by
  unfold enriquecimientoPrivado at h
  unfold enriquecimientoIlicito
  by_cases h1 : 200 * s < i
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    subst h
    by_cases h2 : i ≤ 200 * s <;> by_cases h3 : i ≤ 400 * s <;>
      simp [h2, h3, rangoAnios, anios] <;> omega
  · simp [h1] at h

/-! ## Art. 298: defraudación tributaria -/

/-- Art. 298: "En los casos de los numerales del 1 al 11, será sancionada con pena privativa de
libertad de uno a tres años."

Art. 298: "En los casos de los numerales del 12 al 14, será sancionada con pena privativa de
libertad de tres a cinco años. Cuando el monto de los comprobantes de venta supere los cien
salarios básicos unificados del trabajador en general, será sancionada con el máximo de la pena
privativa de libertad prevista para estos delitos."

Art. 298: "En los casos de los numerales del 15 al 17, será sancionada con pena privativa de
libertad de cinco a siete años. Cuando los impuestos defraudados superen los cien salarios básicos
unificados del trabajador en general, será sancionada con el máximo de la pena privativa de
libertad prevista para estos delitos."

Art. 298: "En el caso de los numerales 18, 19 y 20, será sancionada con pena privativa de libertad
de cinco a siete años."

Art. 298: cuando los impuestos no entregados o devueltos dolosamente "superen los cien salarios
básicos unificados del trabajador en general, será sancionada con pena privativa de libertad de
siete a diez años." Ese aumento es de los numerales 18 (retenidos y no entregados) y 19 (devueltos).
El numeral 20, las personas interpuestas o fantasmas, queda en cinco a siete años con cualquier
monto.

Art. 298: "Constituye defraudación agravada y será sancionada con el máximo de la pena prevista para
cada caso, la cometida con la participación de uno o más funcionarios o servidores de la
administración tributaria".

La pena según el numeral (1 a 20), el monto en centavos, el salario básico y si participó un
servidor de la administración tributaria. `none` para un numeral que no existe. -/
def defraudacionTributaria (numeral monto sbu : Nat) (conServidor : Bool) : Option Rango :=
  let supera := decide (100 * sbu < monto)
  let r : Option Rango :=
    if 1 ≤ numeral ∧ numeral ≤ 11 then some (rangoAnios 1 3)
    else if 12 ≤ numeral ∧ numeral ≤ 17 then
      let base := if numeral ≤ 14 then rangoAnios 3 5 else rangoAnios 5 7
      some (if supera then ⟨base.max, base.max⟩ else base)
    else if 18 ≤ numeral ∧ numeral ≤ 20 then
      some (if supera && decide (numeral ≤ 19) then rangoAnios 7 10 else rangoAnios 5 7)
    else none
  if conServidor then r.map (fun x => ⟨x.max, x.max⟩) else r

/-- Con el salario de 2026, retener y no entregar US$ 48.201 (más de cien salarios) ya lleva siete
a diez años. -/
example : (salarioBasico 2026).map (fun s => defraudacionTributaria 18 (usd 48201) s false) =
    some (some (rangoAnios 7 10)) ∧
    (salarioBasico 2026).map (fun s => defraudacionTributaria 18 (usd 48200) s false) =
    some (some (rangoAnios 5 7)) := by decide

/-- Con el mismo monto, el numeral 20 no sube de rango. -/
example : (salarioBasico 2026).map (fun s => defraudacionTributaria 20 (usd 48201) s false) =
    some (some (rangoAnios 5 7)) := by decide

/-- Art. 298, numeral 18: la falta de entrega de lo retenido "después de diez días de vencido el
plazo establecido en la norma para hacerlo." -/
def faltaEntregaRetenciones (diasDesdeElVencimiento : Nat) (entregado : Bool) : Bool :=
  !entregado && decide (10 < diasDesdeElVencimiento)

/-- Art. 298: la persona jurídica, "pena de extinción de la persona jurídica y multa de cincuenta a
cien salarios básicos unificados del trabajador en general."

Art. 298: el funcionario de una institución del Estado agente de retención "quedará inhabilitado
para ocupar cargos públicos por seis meses." -/
def multaDefraudacionPersonaJuridica : Rango := multaSBU 50 100

def inhabilitacionAgenteRetencionPublico : Nat := meses 6

/-! ## Arts. 299 y 300: administración aduanera -/

/-- Art. 299: la defraudación aduanera sobre mercancías "cuya cuantía sea superior a ciento
cincuenta salarios básicos unificados del trabajador en general será sancionada con pena privativa
de libertad de seis meses a dos años y multa de diez veces el valor de los tributos que se pretendió
evadir".

Art. 299: "Si se comprobare que en el cometimiento del delito se encuentran involucrados servidores
públicos serán sancionados con la pena máxima prevista."

La pena y la multa (en centavos) según la cuantía, los tributos evadidos y el salario básico.
`none` si la cuantía no pasa del umbral. -/
def defraudacionAduanera (cuantia tributos sbu : Nat) (servidor : Bool) : Option (Rango × Nat) :=
  if 150 * sbu < cuantia then
    some (if servidor then ⟨anios 2, anios 2⟩ else ⟨meses 6, anios 2⟩, 10 * tributos)
  else none

/-- Art. 300: la receptación aduanera de mercancías "cuya cuantía sea superior a ciento cincuenta
salarios básicos unificados del trabajador en general" que el tenedor no justifique "dentro de las
setenta y dos horas siguientes al requerimiento de la autoridad aduanera competente, será
sancionada con una pena privativa de libertad de uno a tres años y multa del duplo del valor en
aduana de la mercancía." La Corte Constitucional (sentencia 67-19-IN/24) leyó las setenta y dos
horas como un indicio, no como una presunción de culpa. -/
def receptacionAduanera (cuantia valorEnAduana sbu : Nat) : Option (Rango × Nat) :=
  if 150 * sbu < cuantia then some (rangoAnios 1 3, 2 * valorEnAduana) else none

/-- Plazo para acreditar la importación legal, en horas. -/
def plazoAcreditarImportacion : Nat := 72

/-- Con el salario de 2026, mercancía de US$ 72.300 (ciento cincuenta salarios) no basta para el
delito aduanero; US$ 72.301 sí. -/
example : (salarioBasico 2026).map (fun s => (defraudacionAduanera (usd 72300) 0 s false).isSome) =
    some false ∧
    (salarioBasico 2026).map (fun s => (receptacionAduanera (usd 72300 + 1) 0 s).isSome) =
    some true := by decide

def administracionTributos : List Rango :=
  [ataqueResistencia 0, ataqueResistencia 1, ataqueResistencia 2, incitacionConLesiones,
    incitacionConMuerte, rupturaSellos, traficoInfluencias false, usurpacionFunciones false,
    usurpacionFunciones true, usoFuerzaPublica, testaferrismo none, bienesInstitucionales,
    elusionResponsabilidades, alteracionEvidencias, rangoAnios 7 10, abusoFacultades,
    sobreprecios false, rangoAnios 1 3, rangoAnios 3 5, rangoAnios 5 7, ⟨meses 6, anios 2⟩]

/-- Todos los rangos de los Arts. 283 a 300 están bien formados y caben en el Art. 59. -/
theorem administracion_tributos_validos :
    rangosValidos (contravencionAdministracion :: incitacionFuerzaPublica 2 ::
      administracionTributos) = true := by decide

/-- Todos los de la lista tienen numeral en el Art. 70. -/
theorem administracion_tributos_con_multa : rangosConMulta administracionTributos = true := by
  decide

end LeyesEcuador.COIP
