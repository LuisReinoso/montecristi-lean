import LeyesEcuador.Basico

/-!
# Jubilación, montepío y pensiones mínimas (Ley de Seguridad Social, Arts. 185, 186, 188, 193, 197, 199, 201 a 203, 229, 231 y 234)

Autor: Daniel Sánchez

Requisitos de edad e imposiciones para cada jubilación, cuantía de la pensión
como porcentaje de la base de cálculo, pensiones de viudez y orfandad,
subsidio para funerales, la jubilación del régimen de transición, la rebaja de
edad por actividades insalubres y la tabla de pensiones mínimas.

Los Arts. 199 a 203 son del régimen solidario del sistema mixto. El texto
vigente los mantiene y aquí se formalizan tal como están escritos; el modelo
no dice cuál de los regímenes aplica el IESS a cada afiliado.

Una imposición es un mes de aportes; las edades son años cumplidos (I-801).
Los porcentajes de la pensión se cuentan en milésimas de la base de cálculo
(0,5 % son 5 milésimas) y se redondean hacia abajo al centavo (I-01). Las
lecturas que el texto no fija son I-801 a I-808 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LeySeguridadSocial

/-- Las `p` milésimas de `monto`, redondeadas hacia abajo al centavo. -/
def porMil (p : Nat) (monto : Centavos) : Centavos := monto * p / 1000

/-- Diez milésimas son un uno por ciento: `porMil` extiende `porcentaje`. -/
theorem porMil_porcentaje (p : Nat) (m : Centavos) : porMil (10 * p) m = porcentaje p m := by
  simp only [porMil, porcentaje]
  rw [show m * (10 * p) = (m * p) * 10 by rw [Nat.mul_comm 10 p, Nat.mul_assoc],
    show (1000 : Nat) = 100 * 10 from rfl, Nat.mul_div_mul_right _ _ (by decide)]

/-- Más milésimas nunca dan menos. -/
theorem porMil_monotono (m : Centavos) {p q : Nat} (h : p ≤ q) : porMil p m ≤ porMil q m :=
  Nat.div_le_div_right (Nat.mul_le_mul_left m h)

/-! ## Art. 185: jubilación ordinaria de vejez -/

/-- Art. 185: "Se acreditará derecho vitalicio a jubilación ordinaria de vejez
cuando el afiliado haya cumplido sesenta (60) años de edad y un mínimo de
trescientos sesenta (360) imposiciones mensuales o un mínimo de cuatrocientos
ochenta (480) imposiciones mensuales sin límite de edad." -/
def derechoJubilacionOrdinaria (edad imposiciones : Nat) : Bool :=
  (60 ≤ edad && 360 ≤ imposiciones) || 480 ≤ imposiciones

/-- Con cuatrocientas ochenta imposiciones no importa la edad. -/
theorem ordinaria_480_sin_edad (edad : Nat) {i : Nat} (h : 480 ≤ i) :
    derechoJubilacionOrdinaria edad i = true := by
  simp [derechoJubilacionOrdinaria, h]

/-- Antes de los sesenta años solo se jubila quien tiene cuatrocientas ochenta
imposiciones. -/
theorem ordinaria_antes_de_60 {edad i : Nat} (he : edad < 60)
    (h : derechoJubilacionOrdinaria edad i = true) : 480 ≤ i := by
  simp only [derechoJubilacionOrdinaria, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  omega

/-- Más edad o más imposiciones nunca quitan el derecho. -/
theorem ordinaria_monotona {e₁ e₂ i₁ i₂ : Nat} (he : e₁ ≤ e₂) (hi : i₁ ≤ i₂)
    (h : derechoJubilacionOrdinaria e₁ i₁ = true) : derechoJubilacionOrdinaria e₂ i₂ = true := by
  simp only [derechoJubilacionOrdinaria, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at *
  omega

example : derechoJubilacionOrdinaria 60 360 = true := by decide
example : derechoJubilacionOrdinaria 59 479 = false := by decide
example : derechoJubilacionOrdinaria 45 480 = true := by decide

/-- Art. 185, inciso segundo: "la edad mínima de retiro para la jubilación
ordinaria de vejez, a excepción de la jubilación por tener cuatrocientas
ochenta (480) imposiciones mensuales, no podrá ser inferior a sesenta (60)
años en ningún caso". El derecho con una edad mínima revisada `edadMinima`. -/
def derechoConEdadMinima (edadMinima edad imposiciones : Nat) : Bool :=
  (edadMinima ≤ edad && 360 ≤ imposiciones) || 480 ≤ imposiciones

/-- Una revisión válida de la edad mínima (no menos de sesenta) nunca concede la
jubilación a quien no la tendría con sesenta. -/
theorem revision_no_rebaja {m e i : Nat} (hm : 60 ≤ m)
    (h : derechoConEdadMinima m e i = true) : derechoJubilacionOrdinaria e i = true := by
  simp only [derechoConEdadMinima, derechoJubilacionOrdinaria, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- La revisión no toca la jubilación con cuatrocientas ochenta imposiciones. -/
theorem revision_respeta_480 (m e : Nat) {i : Nat} (h : 480 ≤ i) :
    derechoConEdadMinima m e i = true := by
  simp [derechoConEdadMinima, h]

/-- Art. 185, inciso tercero: "cada cinco (5) años, después de la última
modificación, se revisará obligatoriamente la edad mínima de retiro". Año en
que toca la revisión siguiente. -/
def anioDeRevisionSiguiente (anioDeLaUltimaModificacion : Nat) : Nat :=
  anioDeLaUltimaModificacion + 5

/-! ## Art. 186: jubilación por invalidez -/

/-- Art. 186, literal a: "La incapacidad absoluta y permanente para todo
trabajo, sobrevenida en la actividad o en período de inactividad compensada,
cualquiera sea la causa que la haya originado y siempre que se acredite no
menos de sesenta (60) imposiciones mensuales, de las cuales seis (6) como
mínimo deberán ser inmediatamente previas a la incapacidad". -/
def invalidezEnActividad (imposiciones imposicionesInmediatasPrevias : Nat) : Bool :=
  60 ≤ imposiciones && 6 ≤ imposicionesInmediatasPrevias

/-- Art. 186, literal b: la incapacidad "sobrevenida dentro de los dos (2)
años siguientes al cese en la actividad o al vencimiento del período de
inactividad compensada", con "ciento veinte (120) imposiciones mensuales como
mínimo", y sin ser beneficiario de otra pensión jubilar (salvo la de invalidez
del ahorro individual por la misma contingencia, que el modelo no cuenta como
otra). Los dos años se cuentan en meses calendario, hasta el mes 24 inclusive
(I-802). -/
def invalidezTrasElCese (mesesDesdeElCese imposiciones : Nat) (otraPensionJubilar : Bool) :
    Bool :=
  mesesDesdeElCese ≤ 24 && 120 ≤ imposiciones && !otraPensionJubilar

/-- Art. 186, último inciso: es inválido quien no puede procurarse "una
remuneración por lo menos equivalente a la mitad de la remuneración habitual
que un trabajador sano y de condiciones análogas obtenga en la misma región".
-/
def esInvalido (remuneracionQuePuedeProcurarse remuneracionHabitualDeUnSano : Centavos) :
    Bool :=
  2 * remuneracionQuePuedeProcurarse < remuneracionHabitualDeUnSano

/-- Quien puede ganar la mitad exacta no es inválido; un centavo menos, sí. -/
example : esInvalido (usd 250) (usd 500) = false := by decide
example : esInvalido (usd 250 - 1) (usd 500) = true := by decide

/-- Tras el cese se exige el doble de imposiciones que en actividad. -/
theorem tras_el_cese_exige_mas {m i : Nat} {o : Bool} (h : invalidezTrasElCese m i o = true) :
    invalidezEnActividad i 6 = true := by
  simp only [invalidezTrasElCese, invalidezEnActividad, Bool.and_eq_true,
    decide_eq_true_eq] at *
  omega

/-! ## Art. 188: jubilación por edad avanzada -/

/-- Art. 188: el asegurado que "Hubiere cumplido setenta (70) años de edad,
siempre que registre un mínimo de ciento veinte (120) imposiciones mensuales"
o que "Hubiere cumplido sesenta y cinco (65) años de edad, siempre que
registre un mínimo de ciento ochenta (180) imposiciones mensuales, y demuestre
ante el IESS que ha permanecido cesante durante ciento veinte (120) días
consecutivos, por lo menos". -/
def derechoEdadAvanzada (edad imposiciones diasCesante : Nat) : Bool :=
  (70 ≤ edad && 120 ≤ imposiciones) ||
    (65 ≤ edad && 180 ≤ imposiciones && 120 ≤ diasCesante)

/-- Antes de los sesenta y cinco no hay jubilación por edad avanzada. -/
theorem edad_avanzada_desde_65 {e i d : Nat} (he : e < 65) :
    derechoEdadAvanzada e i d = false := by
  simp only [derechoEdadAvanzada]
  have h1 : decide (70 ≤ e) = false := by simp; omega
  have h2 : decide (65 ≤ e) = false := by simp; omega
  simp [h1, h2]

/-- Con setenta años y ciento veinte imposiciones no se necesita estar
cesante. -/
example : derechoEdadAvanzada 70 120 0 = true := by decide
example : derechoEdadAvanzada 66 200 119 = false := by decide
example : derechoEdadAvanzada 66 200 120 = true := by decide

/-- La edad avanzada abre la jubilación a quien no llega a la ordinaria: con
setenta años y ciento veinte imposiciones no hay jubilación ordinaria. -/
example : derechoJubilacionOrdinaria 70 120 = false ∧ derechoEdadAvanzada 70 120 0 = true := by
  decide

/-! ## Arts. 193 y 197: montepío y funerales -/

/-- Art. 193: "Causará derecho a los beneficios del montepío el jubilado en
goce de pensión de invalidez o vejez, o el asegurado activo que al momento de
su fallecimiento tuviere acreditadas sesenta (60) imposiciones mensuales por
lo menos." -/
def causaMontepio (jubiladoEnGoce : Bool) (imposiciones : Nat) : Bool :=
  jubiladoEnGoce || 60 ≤ imposiciones

/-- Art. 197: el subsidio para funerales se entrega "siempre que éste último
tuviere acreditadas seis (6) imposiciones mensuales, por lo menos, dentro de
los últimos doce (12) meses anteriores a su fallecimiento". Del jubilado no se
exige imposiciones. -/
def causaSubsidioFunerales (esJubilado : Bool) (imposicionesEnLosUltimos12Meses : Nat) : Bool :=
  esJubilado || 6 ≤ min imposicionesEnLosUltimos12Meses 12

example : causaSubsidioFunerales false 6 = true := by decide
example : causaSubsidioFunerales false 5 = false := by decide

/-! ## Art. 199: base de cálculo -/

/-- Art. 199: "En todos los casos, sólo se considerarán las remuneraciones
mensuales actualizadas hasta el límite del máximo imponible al régimen
solidario." Promedio de las remuneraciones mensuales, cada una con el tope
(I-806). -/
def promedioConTope (maximoImponible : Centavos) (remuneraciones : List Centavos) : Centavos :=
  (remuneraciones.map (min · maximoImponible)).sum / remuneraciones.length

theorem sum_map_min_le (t : Nat) (l : List Nat) :
    (l.map (min · t)).sum ≤ l.length * t := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have : min a t ≤ t := Nat.min_le_right a t
    omega

/-- El promedio nunca pasa del máximo imponible. -/
theorem promedio_le_tope (t : Centavos) (l : List Centavos) : promedioConTope t l ≤ t := by
  simp only [promedioConTope]
  rcases Nat.eq_zero_or_pos l.length with h | h
  · simp [h]
  · exact Nat.div_le_of_le_mul (sum_map_min_le t l)

/-- Art. 199: "será el promedio de las remuneraciones imponibles mensuales
actualizadas de los últimos diez años de servicios registrados, limitado al
promedio mensual de los veinte mejores años de remuneraciones, incrementado
este último promedio en un cinco por ciento. Si fuera más favorable para el
trabajador, se tomará el promedio de los veinte mejores años de remuneraciones
imponibles actualizadas." Los dos promedios llegan calculados. -/
def baseDeCalculo (promedioUltimosDiez promedioVeinteMejores : Centavos) : Centavos :=
  max (min promedioUltimosDiez (promedioVeinteMejores + porcentaje 5 promedioVeinteMejores))
    promedioVeinteMejores

/-- La base nunca baja del promedio de los veinte mejores años. -/
theorem base_ge_veinte_mejores (d v : Centavos) : v ≤ baseDeCalculo d v :=
  Nat.le_max_right _ _

/-- La base nunca pasa del promedio de los veinte mejores años más un cinco por
ciento. -/
theorem base_le_veinte_mejores_mas_cinco (d v : Centavos) :
    baseDeCalculo d v ≤ v + porcentaje 5 v := by
  simp only [baseDeCalculo, Centavos]
  omega

/-- Quien ganó más en los últimos diez años que en sus veinte mejores (por
ejemplo, veinte años con US$ 800 y los diez últimos con US$ 1.200) tiene la base topada. -/
example : baseDeCalculo (usd 1200) (usd 1000) = usd 1050 := by decide
example : baseDeCalculo (usd 800) (usd 1000) = usd 1000 := by decide

/-! ## Art. 201: cuantía de la pensión de vejez -/

/-- Art. 201, inciso segundo: "una mejora del cero punto cinco por ciento
(0.5%) de la base de cálculo, por cada doce (12) imposiciones mensuales
adicionales, con un tope de dos punto cinco por ciento (2.5%)". En milésimas;
cuentan los bloques completos de doce (I-804). -/
def mejoraPorImposiciones (imposiciones : Nat) : Nat :=
  min (5 * ((imposiciones - 360) / 12)) 25

/-- Art. 201, inciso tercero: "una mejora del tres por ciento (3%) de la base
de cálculo, por cada año adicional de espera, con un tope del treinta por
ciento (30%)". En milésimas, por años completos de espera (I-804). -/
def mejoraPorDiferimiento (aniosDeEspera : Nat) : Nat := min (30 * aniosDeEspera) 300

/-- Art. 201, inciso primero: con sesenta años y trescientas sesenta
imposiciones, "una pensión equivalente al cincuenta por ciento (50%) de la
base de cálculo". Último inciso: "Si el afiliado tuviere acreditadas
cuatrocientas ochenta (480) imposiciones mensuales, recibirá una pensión
equivalente al cien por cien (100%) de la base de cálculo, cualquiera sea la
edad de retiro." Las mejoras se suman (inciso cuarto); con 480 imposiciones el
cien por cien las reemplaza (I-805). En milésimas de la base. -/
def tasaVejezOrdinaria (imposiciones aniosDeEspera : Nat) : Nat :=
  if 480 ≤ imposiciones then 1000
  else 500 + mejoraPorImposiciones imposiciones + mejoraPorDiferimiento aniosDeEspera

/-- Sin cuatrocientas ochenta imposiciones, la pensión ordinaria no pasa del
82,5 % de la base: 50 % más 2,5 % más 30 %. Es la cifra del inciso segundo del
Art. 204, declarado inconstitucional en 2005. -/
theorem tasa_ordinaria_le_825 {i : Nat} (h : i < 480) (a : Nat) :
    tasaVejezOrdinaria i a ≤ 825 := by
  simp only [tasaVejezOrdinaria, mejoraPorImposiciones, mejoraPorDiferimiento]
  split <;> omega

/-- Y llega a ese tope: con 420 imposiciones y diez años de espera. -/
example : tasaVejezOrdinaria 420 10 = 825 := by decide

/-- La pensión ordinaria nunca baja del 50 % de la base. -/
theorem tasa_ordinaria_ge_500 (i a : Nat) : 500 ≤ tasaVejezOrdinaria i a := by
  simp only [tasaVejezOrdinaria]
  split <;> omega

/-- Más imposiciones o más años de espera nunca bajan la pensión. -/
theorem tasa_ordinaria_monotona {i₁ i₂ a₁ a₂ : Nat} (hi : i₁ ≤ i₂) (ha : a₁ ≤ a₂) :
    tasaVejezOrdinaria i₁ a₁ ≤ tasaVejezOrdinaria i₂ a₂ := by
  simp only [tasaVejezOrdinaria, mejoraPorImposiciones, mejoraPorDiferimiento]
  have : (i₁ - 360) / 12 ≤ (i₂ - 360) / 12 := Nat.div_le_div_right (by omega)
  split <;> split <;> omega

example : tasaVejezOrdinaria 360 0 = 500 := by decide
example : tasaVejezOrdinaria 372 0 = 505 := by decide
example : tasaVejezOrdinaria 371 0 = 500 := by decide
example : tasaVejezOrdinaria 400 2 = 575 := by decide
example : tasaVejezOrdinaria 480 0 = 1000 := by decide

/-- Art. 201, inciso quinto: "El afiliado con setenta (70) años de edad y
ciento ochenta (180) imposiciones mensuales, recibirá el cuarenta y cinco por
ciento (45%) de la base de cálculo, y tendrá una mejora del uno por ciento
(1%) por cada doce (12) imposiciones mensuales adicionales registradas a la
fecha de su retiro, con un tope de cinco por ciento (5%)." En milésimas. -/
def tasaEdadAvanzada70 (imposiciones : Nat) : Nat :=
  450 + min (10 * ((imposiciones - 180) / 12)) 50

/-- Art. 201, inciso sexto: "El afiliado con sesenta y cinco (65) años de edad
y doscientas cuarenta (240) imposiciones mensuales, recibirá el cuarenta por
ciento (40%) de la base de cálculo, y tendrá una mejora del uno punto cinco por
ciento (1.5%) por cada doce (12) imposiciones mensuales adicionales
registradas a la fecha de su retiro, con un tope de siete punto cinco por
ciento (7.5%)." En milésimas. -/
def tasaEdadAvanzada65 (imposiciones : Nat) : Nat :=
  400 + min (15 * ((imposiciones - 240) / 12)) 75

/-- Cuantía de la jubilación por edad avanzada según el Art. 201: `none` si el
artículo no trae porcentaje para esa edad e imposiciones (I-803). -/
def tasaEdadAvanzada (edad imposiciones : Nat) : Option Nat :=
  if 70 ≤ edad ∧ 180 ≤ imposiciones then some (tasaEdadAvanzada70 imposiciones)
  else if 65 ≤ edad ∧ 240 ≤ imposiciones then some (tasaEdadAvanzada65 imposiciones)
  else none

/-- La jubilación por edad avanzada nunca pasa del 50 % de la base. -/
theorem edad_avanzada_le_500 (i : Nat) :
    tasaEdadAvanzada70 i ≤ 500 ∧ tasaEdadAvanzada65 i ≤ 475 := by
  simp only [tasaEdadAvanzada70, tasaEdadAvanzada65]
  omega

/-- El Art. 188 da derecho a jubilación por edad avanzada con setenta años y
ciento veinte imposiciones, pero el Art. 201 no fija cuánto se paga en ese caso
(exige ciento ochenta). Lo mismo con sesenta y cinco años y ciento ochenta
imposiciones (el Art. 201 exige doscientas cuarenta). -/
theorem edad_avanzada_sin_cuantia :
    derechoEdadAvanzada 70 120 0 = true ∧ tasaEdadAvanzada 70 120 = none ∧
      derechoEdadAvanzada 65 180 120 = true ∧ tasaEdadAvanzada 65 180 = none := by
  decide

example : tasaEdadAvanzada 70 180 = some 450 := by decide
example : tasaEdadAvanzada 72 300 = some 500 := by decide
example : tasaEdadAvanzada 66 264 = some 430 := by decide

/-- Pensión mensual: la tasa en milésimas aplicada a la base de cálculo. -/
def pension (tasa : Nat) (base : Centavos) : Centavos := porMil tasa base

/-- Una base de US$ 1.000 con 400 imposiciones y dos años de espera da
US$ 575. -/
example : pension (tasaVejezOrdinaria 400 2) (usd 1000) = usd 575 := by decide

/-! ## Arts. 202 y 203: invalidez, viudez y orfandad -/

/-- Art. 202: "El afiliado de cualquier edad con derecho a jubilación por
invalidez recibirá el cincuenta por ciento (50%) de la base de cálculo". En
milésimas. "El subsidio por incapacidad se calculará del mismo modo que la
pensión por invalidez total." -/
def tasaInvalidez : Nat := 500

/-- Art. 203: "sus derechohabientes recibirán una renta mensual total igual al
sesenta y cinco por ciento (65%) de la base de cálculo, que será distribuida
entre todos ellos de conformidad con esta Ley". Exige "un mínimo de sesenta
(60) imposiciones mensuales". En milésimas; `none` sin ese mínimo. -/
def tasaMontepioTotal (imposiciones : Nat) : Option Nat :=
  if 60 ≤ imposiciones then some 650 else none

/-- El montepío del afiliado activo y su derecho (Art. 193) piden el mismo
mínimo de sesenta imposiciones. -/
theorem montepio_mismo_minimo (i : Nat) :
    (tasaMontepioTotal i).isSome = causaMontepio false i := by
  simp only [tasaMontepioTotal, causaMontepio, Bool.false_or]
  split <;> simp_all

/-- La tasa del montepío de un afiliado activo (65 %) es mayor que la de invalidez
(50 %). Si el causante ya cobraba una pensión o subsidio, la base es otra. Art. 203: "la
cuantía de la última pensión o subsidio percibidos por el causante". -/
theorem tasa_de_montepio_mayor_que_la_de_invalidez : tasaInvalidez < 650 := by decide

/-! ## Art. 229: régimen de transición -/

/-- Art. 229: "El asegurado que cumpliere sesenta (60) años de edad y
acreditare treinta (30) años de imposiciones tendrá derecho a una pensión de
vejez que será igual al setenta y cinco por ciento (75%) del promedio de los
cinco (5) años de mejor sueldo o salario de aportación." Y "el asegurado de
cualquier edad que acreditare cuarenta (40) años de imposiciones" recibe "una
pensión igual al cien por cien (100%)". La mejora por más años la fija el
reglamento y no entra. En milésimas del promedio; `none` sin derecho. -/
def tasaVejezTransicion (edad aniosDeImposiciones : Nat) : Option Nat :=
  if 40 ≤ aniosDeImposiciones then some 1000
  else if 60 ≤ edad ∧ 30 ≤ aniosDeImposiciones then some 750
  else none

/-- Treinta años de imposiciones son las trescientas sesenta del Art. 185, y
cuarenta son las cuatrocientas ochenta: las dos reglas piden lo mismo. -/
theorem transicion_y_art_185 (e a : Nat) :
    (tasaVejezTransicion e a).isSome = derechoJubilacionOrdinaria e (12 * a) := by
  simp only [tasaVejezTransicion, derechoJubilacionOrdinaria]
  by_cases h1 : 40 ≤ a
  · have : 480 ≤ 12 * a := by omega
    simp [h1, this]
  · have : ¬ 480 ≤ 12 * a := by omega
    by_cases h2 : 60 ≤ e ∧ 30 ≤ a
    · have : 360 ≤ 12 * a := by omega
      simp [h1, h2, this]
    · simp only [h1, h2, ite_false, Option.isSome_none, this, decide_false, Bool.or_false]
      by_cases he : 60 ≤ e
      · have : ¬ 360 ≤ 12 * a := by omega
        simp [this]
      · simp [he]

/-- Con cuarenta años de imposiciones el régimen de transición y el Art. 201
pagan lo mismo: el cien por cien. -/
theorem cuarenta_anios_cien_por_cien (e d : Nat) :
    tasaVejezTransicion e 40 = some (tasaVejezOrdinaria 480 d) := by
  simp [tasaVejezTransicion, tasaVejezOrdinaria]

/-! ## Art. 231: actividades insalubres -/

/-- Art. 231: "a que se les rebaje, del límite mínimo de edad para
jubilación, un año (1) de edad por cada cinco (5) años de imposiciones que
tengan en esta clase de actividades." Edad mínima con la rebaja, desde los
sesenta del Art. 185. -/
def edadMinimaInsalubre (aniosEnActividadInsalubre : Nat) : Nat :=
  60 - aniosEnActividadInsalubre / 5

/-- Veinticinco años en actividad insalubre bajan la edad a cincuenta y
cinco. -/
example : edadMinimaInsalubre 25 = 55 := by decide

/-- Art. 231: el seguro adicional aumenta la pensión "en el cero punto
cincuenta por cinto (0,50%) del promedio mensual de los cinco (5) mejores años
de imposiciones, por cada año de servicio en dicha actividad". En
milésimas. -/
def aumentoInsalubre (aniosEnActividadInsalubre : Nat) : Nat := 5 * aniosEnActividadInsalubre

/-- Art. 231: "La aportación adicional necesaria para financiar el contrato
será cubierta en el setenta y cinco por ciento (75%) por el patrono y en el
veinte y cinco por ciento (25%) por el afiliado." La parte del afiliado es lo
que resta, para que las dos sumen el total. -/
def parteDelPatronoInsalubre (aporteAdicional : Centavos) : Centavos := porcentaje 75 aporteAdicional

def parteDelAfiliadoInsalubre (aporteAdicional : Centavos) : Centavos :=
  aporteAdicional - parteDelPatronoInsalubre aporteAdicional

/-- Las dos partes suman el aporte adicional y la del afiliado no baja del
veinticinco por ciento. -/
theorem partes_insalubre (a : Centavos) :
    parteDelPatronoInsalubre a + parteDelAfiliadoInsalubre a = a ∧
      porcentaje 25 a ≤ parteDelAfiliadoInsalubre a := by
  simp only [parteDelAfiliadoInsalubre, parteDelPatronoInsalubre, porcentaje, Centavos]
  omega

/-! ## Art. 234: pensiones mínimas y revalorización -/

/-- Art. 234: "Las pensiones mínimas de invalidez, de vejez, de incapacidad
permanente total o absoluta de riesgos del trabajo, se establecerán de acuerdo
al tiempo aportado, en proporción del salario básico unificado". Porcentaje
del salario básico según los años aportados completos (I-807): hasta 10, 50 %;
11 a 20, 60 %; 21 a 30, 70 %; 31 a 35, 80 %; 36 a 39, 90 %; 40 y más, 100 %. -/
def porcentajePensionMinima (aniosAportados : Nat) : Nat :=
  if aniosAportados ≤ 10 then 50
  else if aniosAportados ≤ 20 then 60
  else if aniosAportados ≤ 30 then 70
  else if aniosAportados ≤ 35 then 80
  else if aniosAportados ≤ 39 then 90
  else 100

/-- Pensión mínima mensual de invalidez o vejez. -/
def pensionMinima (salarioBasico : Centavos) (aniosAportados : Nat) : Centavos :=
  porcentaje (porcentajePensionMinima aniosAportados) salarioBasico

/-- Art. 234: "La pensión mínima del grupo familiar de montepío será
equivalente al 50% del salario básico unificado." -/
def pensionMinimaMontepio (salarioBasico : Centavos) : Centavos := porcentaje 50 salarioBasico

/-- Más años aportados nunca bajan la pensión mínima. -/
theorem minima_monotona {a b : Nat} (h : a ≤ b) :
    porcentajePensionMinima a ≤ porcentajePensionMinima b := by
  simp only [porcentajePensionMinima]
  repeat' split
  all_goals omega

/-- La pensión mínima va del 50 % al 100 % del salario básico. -/
theorem minima_entre_50_y_100 (a : Nat) :
    50 ≤ porcentajePensionMinima a ∧ porcentajePensionMinima a ≤ 100 := by
  simp only [porcentajePensionMinima]
  repeat' split
  all_goals omega

/-- El mínimo del montepío es el mismo que el de quien aportó diez años o
menos. -/
theorem montepio_minimo_igual_al_de_diez_anios (s : Centavos) {a : Nat} (h : a ≤ 10) :
    pensionMinimaMontepio s = pensionMinima s a := by
  simp [pensionMinimaMontepio, pensionMinima, porcentajePensionMinima, h]

/-- Con el salario básico de 2026 (US$ 482): cuarenta años dan US$ 482 de
mínimo y quince años, US$ 289,20. -/
example : pensionMinima (usd 482) 40 = usd 482 := by decide
example : pensionMinima (usd 482) 15 = 28920 := by decide

/-- La pensión que se paga: la calculada, o la mínima si es mayor. -/
def pensionConMinimo (calculada minima : Centavos) : Centavos := max calculada minima

theorem pension_con_minimo_ge (c m : Centavos) :
    c ≤ pensionConMinimo c m ∧ m ≤ pensionConMinimo c m :=
  ⟨Nat.le_max_left c m, Nat.le_max_right c m⟩

/-- Art. 234: "Las pensiones del Sistema de Seguridad Social se incrementarán
al inicio de cada año en la misma proporción que la inflación promedio anual
del año anterior". Inflación en milésimas; si fue negativa, el texto no manda
bajar la pensión y el modelo la deja igual (I-808). -/
def pensionRevalorizada (pension : Centavos) (inflacionEnMilesimas : Int) : Centavos :=
  pension + porMil inflacionEnMilesimas.toNat pension

/-- La revalorización nunca baja la pensión. -/
theorem revalorizacion_no_baja (p : Centavos) (i : Int) : p ≤ pensionRevalorizada p i :=
  Nat.le_add_right _ _

/-- Una pensión de US$ 500 con 2,5 % de inflación pasa a US$ 512,50. -/
example : pensionRevalorizada (usd 500) 25 = 51250 := by decide

end LeyesEcuador.LeySeguridadSocial
