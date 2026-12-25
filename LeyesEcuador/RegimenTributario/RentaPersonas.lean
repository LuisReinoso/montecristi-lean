import LeyesEcuador.Basico

/-!
# Impuesto a la renta de personas naturales (LRTI, Arts. 16, 17, 36, 37, 41, 42 e innumerado)

Autor: Daniel Sánchez

Base imponible, tabla progresiva del Art. 36, tarifa de no residentes y premios, impuesto a las
herencias, legados y donaciones, rebaja por gastos personales, anticipo voluntario y quién no
está obligado a declarar.

Las tablas del Art. 36 traen cifras en dólares que una resolución del SRI actualiza cada año con
el índice de precios. La ley fija las tarifas marginales; las fracciones y el impuesto de cada
fracción son parámetros. Aquí se cargan las tablas de 2026 que trae el texto vigente. Los
porcentajes se redondean hacia abajo al centavo (I-01).
-/

namespace LeyesEcuador.RegimenTributario

/-! ## Art. 16 y Art. 17: base imponible -/

/-- Art. 16: "la base imponible está constituida por la totalidad de los ingresos ordinarios y
extraordinarios gravados con el impuesto, menos las devoluciones, descuentos, costos, gastos y
deducciones, imputables a tales ingresos." -/
def baseImponibleGeneral (ingresosGravados devolucionesDescuentosCostosGastosYDeducciones : Nat) :
    Nat :=
  ingresosGravados - devolucionesDescuentosCostosGastosYDeducciones

/-- Art. 17: la base del trabajo en relación de dependencia es el ingreso gravado "menos el valor
de los aportes personales al IESS, excepto cuando éstos sean pagados por el empleador, sin que
pueda disminuirse con rebaja o deducción alguna". Con el sistema de ingreso neto, "a la base
imponible prevista en el inciso anterior se sumará, por una sola vez, el impuesto a la renta
asumido por el empleador." El porcentaje del aporte personal lo fija la Ley de Seguridad Social y
aquí es un dato. -/
def baseImponibleDependencia (ingresoGravado aportePersonal : Nat) (aportePagadoPorEmpleador : Bool)
    (impuestoAsumidoPorEmpleador : Nat) : Nat :=
  (if aportePagadoPorEmpleador then ingresoGravado else ingresoGravado - aportePersonal) +
    impuestoAsumidoPorEmpleador

/-- Sin ingreso neto, la base nunca supera el ingreso. -/
theorem base_dependencia_le_ingreso (i a : Nat) (p : Bool) :
    baseImponibleDependencia i a p 0 ≤ i := by
  simp only [baseImponibleDependencia, Nat.add_zero]
  split <;> omega

/-- Si el empleador paga el aporte, no se resta. -/
theorem aporte_del_empleador_no_se_resta (i a : Nat) :
    baseImponibleDependencia i a true 0 = i := by
  simp [baseImponibleDependencia]

/-- Un sueldo anual de US$ 24.000 con aporte personal de 9,45 % (US$ 2.268) da una base de
US$ 21.732. -/
example : baseImponibleDependencia (usd 24000) (porcentaje 945 (usd 24000) / 100) false 0 =
    usd 21732 := by decide

/-! ## Art. 36, literal a): tabla progresiva -/

/-- Un tramo de una tabla progresiva: desde qué base rige, el impuesto sobre la fracción básica y
la tarifa sobre el excedente. -/
structure Tramo where
  desde : Nat
  impuestoFraccionBasica : Nat
  tarifa : Nat
  deriving Repr, DecidableEq

/-- Impuesto cuando ya se sabe que la base llega al tramo `t`: si llega también al siguiente,
sigue subiendo; si no, se queda en `t`. Las tablas van de menor a mayor. -/
def impuestoDesdeTramo (t : Tramo) : List Tramo → Nat → Nat
  | [], base => t.impuestoFraccionBasica + porcentaje t.tarifa (base - t.desde)
  | u :: us, base =>
    if u.desde ≤ base then impuestoDesdeTramo u us base
    else t.impuestoFraccionBasica + porcentaje t.tarifa (base - t.desde)

/-- Impuesto de una tabla progresiva: el impuesto de la fracción básica del tramo que corresponde
a la base más la tarifa sobre la fracción excedente. -/
def impuestoPorTabla : List Tramo → Nat → Nat
  | [], _ => 0
  | t :: ts, base => if t.desde ≤ base then impuestoDesdeTramo t ts base else 0

/-- Art. 36, literal a): "se aplicarán a la base imponible las tarifas contenidas en la siguiente
tabla de ingresos". La Tabla Nro. 1 del año 2026, en centavos:
"0 12.208 0% 12.208 15.549 5% 15.549 20.188 167 10% 20.188 26.700 631 12% 26.700 35.136 1.412
15%". Las filas siguientes salen desordenadas en la copia: "35.136 46.575 62.005 82.679 109.956"
como fracciones básicas, "2.678 4.965 8.823 15.025 24.572" como impuesto de la fracción básica, y
"20% 25% 30% 35% 37%" como tarifas. -/
def tablaPersonas2026 : List Tramo :=
  [ ⟨usd 0, 0, 0⟩, ⟨usd 12208, 0, 5⟩, ⟨usd 15549, usd 167, 10⟩, ⟨usd 20188, usd 631, 12⟩,
    ⟨usd 26700, usd 1412, 15⟩, ⟨usd 35136, usd 2678, 20⟩, ⟨usd 46575, usd 4965, 25⟩,
    ⟨usd 62005, usd 8823, 30⟩, ⟨usd 82679, usd 15025, 35⟩, ⟨usd 109956, usd 24572, 37⟩ ]

/-- Las tarifas marginales de la tabla, que la ley fija y la resolución anual no cambia. -/
def tarifasPersonas : List Nat := [0, 5, 10, 12, 15, 20, 25, 30, 35, 37]

theorem tarifas_de_la_tabla_2026 : tablaPersonas2026.map Tramo.tarifa = tarifasPersonas := by
  decide

/-- La fracción básica desgravada: donde empieza el segundo tramo. -/
def fraccionBasicaDesgravada (tabla : List Tramo) : Nat :=
  match tabla with
  | _ :: t :: _ => t.desde
  | _ => 0

theorem fraccion_basica_2026 : fraccionBasicaDesgravada tablaPersonas2026 = usd 12208 := by
  decide

/-- Impuesto a la renta de una persona natural en 2026. -/
def impuestoRentaPersonas2026 (base : Nat) : Nat := impuestoPorTabla tablaPersonas2026 base

/-- Hasta la fracción básica no se paga. -/
theorem sin_impuesto_hasta_la_fraccion_basica (b : Nat) (h : b ≤ usd 12208) :
    impuestoRentaPersonas2026 b = 0 := by
  simp only [usd] at h
  simp only [impuestoRentaPersonas2026, impuestoPorTabla, tablaPersonas2026, impuestoDesdeTramo,
    usd, porcentaje]
  repeat' split
  all_goals omega

/-- Nadie paga más del 37 % de su base. -/
theorem impuesto_le_37 (b : Nat) : impuestoRentaPersonas2026 b ≤ porcentaje 37 b := by
  simp only [impuestoRentaPersonas2026, impuestoPorTabla, tablaPersonas2026, impuestoDesdeTramo,
    usd, porcentaje]
  repeat' split
  all_goals omega

/-- Una base de US$ 30.000 paga US$ 1.412 más el 15 % de US$ 3.300: US$ 1.907. -/
example : impuestoRentaPersonas2026 (usd 30000) = usd 1907 := by decide

/-- Hallazgo: la tabla de 2026 no es monótona. Como el impuesto de cada fracción básica se
redondea al dólar, al pasar de US$ 46.574,99 a US$ 46.575 el impuesto baja 79 centavos. -/
theorem tabla_2026_baja_en_46575 :
    impuestoRentaPersonas2026 (usd 46575 - 1) = 496579 ∧
      impuestoRentaPersonas2026 (usd 46575) = 496500 := by decide

/-- Lo mismo ocurre en otros tres límites: US$ 15.549, US$ 26.700 y US$ 82.679. -/
theorem tabla_2026_baja_en_otros_limites :
    impuestoRentaPersonas2026 (usd 15549) < impuestoRentaPersonas2026 (usd 15549 - 1) ∧
      impuestoRentaPersonas2026 (usd 26700) < impuestoRentaPersonas2026 (usd 26700 - 1) ∧
      impuestoRentaPersonas2026 (usd 82679) < impuestoRentaPersonas2026 (usd 82679 - 1) := by
  decide

set_option maxHeartbeats 4000000 in
/-- Pero nunca baja más de un dólar: con más base se paga, a lo sumo, un dólar menos. La prueba
revisa los cien pares de tramos. -/
theorem tabla_2026_casi_monotona (b c : Nat) (h : b ≤ c) :
    impuestoRentaPersonas2026 b ≤ impuestoRentaPersonas2026 c + 100 := by
  simp only [impuestoRentaPersonas2026, impuestoPorTabla, tablaPersonas2026, impuestoDesdeTramo,
    usd, porcentaje, Nat.zero_mul, Nat.zero_le, ↓reduceIte, Nat.zero_add, Nat.mul_zero,
    Nat.zero_div]
  repeat' split
  all_goals omega

/-! ## Art. 37 y Art. 36, literales b) y c): tarifas únicas -/

/-- Art. 37: las sociedades "aplicarán la tarifa del 25% sobre su base imponible." -/
def tarifaSociedades : Nat := 25

/-- Art. 36, literal b): los no residentes por servicios ocasionales "satisfarán la tarifa única
prevista para sociedades sobre la totalidad del ingreso percibido." -/
def impuestoNoResidenteOcasional (ingreso : Nat) : Nat := porcentaje tarifaSociedades ingreso

example : impuestoNoResidenteOcasional (usd 10000) = usd 2500 := by decide

/-- Art. 36, literal c): los beneficiarios de loterías, rifas y apuestas "pagarán el impuesto
único del 15%, sobre el valor de cada premio recibido en dinero o en especie que sobrepase una
fracción básica no gravada". Se grava el premio entero cuando pasa la fracción básica (I-305). -/
def impuestoPremioLoteria (fraccionBasica premio : Nat) : Nat :=
  if fraccionBasica < premio then porcentaje 15 premio else 0

/-- Art. 36, literal c): en pronósticos deportivos "Los beneficiarios pagarán el impuesto único
del 15% sobre el valor de cada premio recibido". Aquí no hay fracción exenta. -/
def impuestoPremioPronosticos (premio : Nat) : Nat := porcentaje 15 premio

/-- Un premio de lotería nunca paga más que uno de pronósticos del mismo valor. -/
theorem loteria_le_pronosticos (f p : Nat) :
    impuestoPremioLoteria f p ≤ impuestoPremioPronosticos p := by
  simp only [impuestoPremioLoteria, impuestoPremioPronosticos]
  split <;> omega

example : impuestoPremioLoteria (usd 12208) (usd 12000) = 0 := by decide
example : impuestoPremioLoteria (usd 12208) (usd 20000) = usd 3000 := by decide

/-! ## Art. 36, literal d): herencias, legados y donaciones -/

/-- Art. 36, literal d): la Tabla Nro. 2 del año 2026, "Impuesto a la Renta sobre rentas
provenientes de herencias, legados, donaciones". Fracciones básicas "0 78.527 157.053 314.108
471.193 628.268 785.321 942.353"; impuesto y tarifa por fracción "0% 5% 3.926 10% 19.632 15%
43.195 20% 74.609 25% 113.873 30% 160.982 35%". -/
def tablaHerencias2026 : List Tramo :=
  [ ⟨usd 0, 0, 0⟩, ⟨usd 78527, 0, 5⟩, ⟨usd 157053, usd 3926, 10⟩, ⟨usd 314108, usd 19632, 15⟩,
    ⟨usd 471193, usd 43195, 20⟩, ⟨usd 628268, usd 74609, 25⟩, ⟨usd 785321, usd 113873, 30⟩,
    ⟨usd 942353, usd 160982, 35⟩ ]

/-- Parentesco del beneficiario con el causante. -/
inductive Beneficiario where
  /-- Hijos del causante menores de edad o con discapacidad. -/
  | hijoMenorOConDiscapacidad
  /-- Los demás hijos y los padres: primer grado de consanguinidad. -/
  | primerGrado
  /-- Cónyuge sobreviviente. -/
  | conyuge
  /-- Cualquier otra persona. -/
  | otro
  deriving Repr, DecidableEq

/-- Art. 36, literal d): pagan el impuesto los beneficiarios de herencias y legados "con excepción
de los hijos del causante que sean menores de edad o con discapacidad en el porcentaje y
proporcionalidad que se señale en la respectiva ley". El modelo recibe ya resuelto si el hijo está
en la excepción.

El cuerpo del literal en la copia consolidada exonera al primer grado y al cónyuge sin hijos. Esa
exoneración la agregó el Art. 43, numeral 2, de la Ley Orgánica para el Desarrollo Económico y la
Sostenibilidad Fiscal tras la Pandemia COVID-19, que la Sentencia 110-21-IN/22 (R.O. E.C. 160,
11-I-2023, decisión 4) declaró inconstitucional por el fondo, con efectos a futuro. Según la sentencia
(párr. 327), sigue vigente el texto previo a ese decreto-ley. Ese texto,
que la copia reproduce en su nota, dice: "En el caso de que los beneficiarios de herencias y
legados se encuentren dentro del primer grado de consanguinidad con el causante, las tarifas de
la tabla precedente serán reducidas a la mitad." El cónyuge paga la tabla entera (I-306). Reducir
a la mitad cada tarifa reduce a la mitad el impuesto, que se redondea hacia abajo (I-01). -/
def impuestoHerencia2026 (b : Beneficiario) (base : Nat) : Nat :=
  match b with
  | .hijoMenorOConDiscapacidad => 0
  | .primerGrado => impuestoPorTabla tablaHerencias2026 base / 2
  | .conyuge => impuestoPorTabla tablaHerencias2026 base
  | .otro => impuestoPorTabla tablaHerencias2026 base

theorem hijo_menor_no_paga (base : Nat) : impuestoHerencia2026 .hijoMenorOConDiscapacidad base = 0 :=
  rfl

/-- El primer grado paga la mitad que cualquier otra persona, con el redondeo a favor. -/
theorem primer_grado_paga_la_mitad (base : Nat) :
    2 * impuestoHerencia2026 .primerGrado base ≤ impuestoHerencia2026 .otro base := by
  simp only [impuestoHerencia2026]; omega

/-- El cónyuge paga como cualquier otra persona. -/
theorem conyuge_paga_la_tabla (base : Nat) :
    impuestoHerencia2026 .conyuge base = impuestoHerencia2026 .otro base := rfl

/-- Una herencia de US$ 200.000 a un sobrino paga US$ 3.926 más el 10 % de US$ 42.947: US$ 8.220,70.
Un hijo mayor de edad paga la mitad: US$ 4.110,35. -/
example : impuestoHerencia2026 .otro (usd 200000) = 822070 ∧
    impuestoHerencia2026 .primerGrado (usd 200000) = 411035 := by decide

/-- Hasta US$ 78.527 la herencia no paga. -/
example : impuestoHerencia2026 .otro (usd 78527) = 0 := by decide

/-- Hallazgo: la Tabla Nro. 2 tampoco es monótona; en US$ 628.268 el impuesto baja un dólar. -/
theorem tabla_herencias_baja_en_628268 :
    impuestoPorTabla tablaHerencias2026 (usd 628268) <
      impuestoPorTabla tablaHerencias2026 (usd 628268 - 1) := by decide

/-- Art. 36, literal d): las herencias y legados se declaran "dentro del plazo de seis meses a
contarse desde la aceptación expresa o tácita". Meses calendario desde la aceptación (I-302). -/
def declaracionHerenciaATiempo (mesesDesdeLaAceptacion : Nat) : Bool :=
  decide (mesesDesdeLaAceptacion ≤ 6)

/-- Art. 36, literal d): la acción de cobro "prescribirá en diez años, contados a partir de la
fecha que fueron exigibles; y, en quince años si resulta incompleta o si no la hubiere
presentado." Años cumplidos desde la exigibilidad; la acción prescribe al completarse el plazo. -/
def aniosDePrescripcionHerencia (declaracionCompleta : Bool) : Nat :=
  if declaracionCompleta then 10 else 15

def cobroHerenciaPrescrito (declaracionCompleta : Bool) (aniosDesdeExigible : Nat) : Bool :=
  decide (aniosDePrescripcionHerencia declaracionCompleta ≤ aniosDesdeExigible)

example : cobroHerenciaPrescrito true 10 = true ∧ cobroHerenciaPrescrito true 9 = false := by decide

/-- Sin declaración completa el plazo es más largo. -/
theorem sin_declaracion_prescribe_despues (n : Nat) (h : cobroHerenciaPrescrito false n = true) :
    cobroHerenciaPrescrito true n = true := by
  simp [cobroHerenciaPrescrito, aniosDePrescripcionHerencia] at h ⊢
  omega

/-! ## Innumerado tras el Art. 10: rebaja por gastos personales -/

/-- Situación familiar para la rebaja. -/
inductive SituacionFamiliar where
  | sinCargas
  /-- Con `n` cargas familiares (`n ≥ 1`). -/
  | conCargas (n : Nat)
  /-- Con o a cargo de personas con discapacidad o enfermedades catastróficas, raras o huérfanas. -/
  | discapacidadOEnfermedad
  deriving Repr, DecidableEq

/-- `innumerado-tras-10-2`: número de canastas familiares básicas. Sin cargas, "el valor de la
canasta familiar básica multiplicado por siete (7)"; con cargas, la tabla "1 9 2 11 3 14 4 17 5
o más 20"; con discapacidad o enfermedad, "el valor de la canasta familiar básica multiplicado
por cien (100)". -/
def canastasPorCargas (n : Nat) : Nat :=
  if n ≤ 0 then 7 else if n ≤ 1 then 9 else if n ≤ 2 then 11 else if n ≤ 3 then 14
  else if n ≤ 4 then 17 else 20

def canastasParaRebaja : SituacionFamiliar → Nat
  | .sinCargas => 7
  | .conCargas n => canastasPorCargas n
  | .discapacidadOEnfermedad => 100

/-- `innumerado-tras-10-2`: "el monto de la rebaja por gastos personales será equivalente al 18%
del menor valor entre los gastos personales declarados en el respectivo ejercicio fiscal y el
valor de la canasta familiar básica". La canasta es la de enero del ejercicio, publicada por el
INEC; aquí es un dato. -/
def rebajaGastosPersonales (s : SituacionFamiliar) (gastos canasta : Nat) : Nat :=
  porcentaje 18 (min gastos (canasta * canastasParaRebaja s))

/-- `innumerado-tras-10-2`: "Si el valor de la rebaja aplicada supera al del impuesto a la renta
causado no se configurará pago en exceso por la diferencia". El impuesto tras la rebaja no baja
de cero y no hay devolución. -/
def impuestoTrasRebaja (causado : Nat) (s : SituacionFamiliar) (gastos canasta : Nat) : Nat :=
  causado - rebajaGastosPersonales s gastos canasta

/-- La rebaja nunca pasa del 18 % de los gastos. -/
theorem rebaja_le_gastos (s : SituacionFamiliar) (g c : Nat) :
    rebajaGastosPersonales s g c ≤ porcentaje 18 g := by
  simp only [rebajaGastosPersonales, porcentaje]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right 18 (Nat.min_le_left _ _))

/-- Más cargas nunca dan menos canastas. -/
theorem canastas_monotonas {m n : Nat} (h : m ≤ n) :
    canastasParaRebaja (.conCargas m) ≤ canastasParaRebaja (.conCargas n) := by
  simp only [canastasParaRebaja, canastasPorCargas]
  repeat' split
  all_goals omega

/-- Sin cargas se tiene el menor tope. -/
theorem sin_cargas_minimo (s : SituacionFamiliar) :
    canastasParaRebaja .sinCargas ≤ canastasParaRebaja s := by
  cases s with
  | sinCargas => exact Nat.le_refl _
  | conCargas n =>
    simp only [canastasParaRebaja, canastasPorCargas]
    repeat' split
    all_goals omega
  | discapacidadOEnfermedad => decide

/-- Con una canasta (de ejemplo) de US$ 800, sin cargas el tope de gastos es US$ 5.600 y la rebaja
máxima US$ 1.008. -/
example : rebajaGastosPersonales .sinCargas (usd 9000) (usd 800) = usd 1008 := by decide

/-- Con dos cargas el tope es once canastas: US$ 8.800; la rebaja, US$ 1.584. -/
example : rebajaGastosPersonales (.conCargas 2) (usd 9000) (usd 800) = usd 1584 := by decide

/-- Una rebaja mayor que el impuesto lo deja en cero, sin saldo a favor. -/
example : impuestoTrasRebaja (usd 500) .sinCargas (usd 9000) (usd 800) = 0 := by decide

/-! ## Art. 41: anticipo voluntario -/

/-- Art. 41: el anticipo voluntario "será equivalente al cincuenta por ciento (50%) del impuesto
a la renta causado del ejercicio fiscal anterior, menos las retenciones en la fuente efectuadas en
dicho ejercicio fiscal." -/
def anticipoVoluntario (causadoAnterior retencionesAnteriores : Nat) : Nat :=
  porcentaje 50 causadoAnterior - retencionesAnteriores

/-- El anticipo nunca pasa de la mitad del impuesto del año anterior. -/
theorem anticipo_le_mitad (c r : Nat) : anticipoVoluntario c r ≤ c / 2 := by
  simp only [anticipoVoluntario, porcentaje]
  omega

example : anticipoVoluntario (usd 4000) (usd 1500) = usd 500 := by decide

/-! ## Art. 42: quién no está obligado a declarar -/

/-- Art. 42, numeral 2: no declaran "Las personas naturales cuyos ingresos brutos durante el
ejercicio fiscal no excedieren de la fracción básica no gravada, según el artículo 36 de esta Ley".
Numeral 1: tampoco "Los contribuyentes domiciliados en el exterior, que no tengan representante en
el país y que exclusivamente tengan ingresos sujetos a retención en la fuente". Los demás casos
del reglamento (numeral 3) no se modelan. -/
def obligadoADeclararRenta (fraccionBasica ingresosBrutos : Nat)
    (exteriorSinRepresentanteSoloConRetencion : Bool) : Bool :=
  !exteriorSinRepresentanteSoloConRetencion && decide (fraccionBasica < ingresosBrutos)

/-- Art. 42: "Todas las demás personas están obligadas a presentar declaración aún cuando la
totalidad de sus rentas estén constituidas por ingresos exentos." Lo que cuenta son los ingresos
brutos, exentos incluidos. -/
example : obligadoADeclararRenta (fraccionBasicaDesgravada tablaPersonas2026) (usd 15000) false =
    true := by decide

example : obligadoADeclararRenta (fraccionBasicaDesgravada tablaPersonas2026) (usd 12208) false =
    false := by decide

/-- Quien no declara tampoco paga según la tabla de 2026. -/
theorem no_declara_no_paga (i : Nat)
    (h : obligadoADeclararRenta (fraccionBasicaDesgravada tablaPersonas2026) i false = false) :
    impuestoRentaPersonas2026 i = 0 := by
  rw [fraccion_basica_2026] at h
  simp only [obligadoADeclararRenta, Bool.not_false, Bool.true_and, decide_eq_false_iff_not,
    Nat.not_lt] at h
  exact sin_impuesto_hasta_la_fraccion_basica i h

end LeyesEcuador.RegimenTributario
