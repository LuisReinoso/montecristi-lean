/-!
# Cesión de derechos y arrendamiento (Código Civil, Arts. 1848 a 1954)

Autor: Daniel Sánchez

> Art. 1917: "El desahucio, en los casos en que tenga lugar, deberá darse con
> anticipación de un período entero de los designados por la convención o la
> ley para el pago de la renta."

Los montos están en centavos y cada división se redondea hacia abajo (I-01).
Los plazos de días no cuentan el día inicial (I-1503) y los de años se cuentan
en meses completos (I-1505).

Lean prueba, entre otras cosas, que el desahucio general del Art. 1892 y el
de casas y almacenes del Art. 1917 piden la misma anticipación, que la rebaja
por reparaciones no pasa de la renta (Art. 1869) y que las penas de las dos
partes por no presentarse al transporte no suman más que el flete (Art. 1954).

En los perímetros urbanos rige primero la Ley de Inquilinato, que toma al Código
Civil como ley supletoria (R.O.-7S. 433, 21-XII-2026). Allí el desahucio se
notifica con noventa días y el arrendatario tiene derecho a dos años de duración
mínima, salvo excepciones. Los plazos de los Arts. 1892, 1897 y 1917 que siguen
son los del Código Civil.
-/

namespace LeyesEcuador.CodigoCivil.Arrendamiento

/-! ## Arts. 1848, 1854 y 1855: cesión de créditos y de derechos litigiosos -/

/-- Art. 1848: la responsabilidad del cedente por la solvencia del deudor no se
extiende "sino hasta el monto del precio o emolumento que hubiere reportado de
la cesión, a menos que expresamente se haya estipulado otra cosa." -/
def responsabilidadDelCedente (perjuicio precioRecibido : Nat) (seObligoPorLaSolvencia : Bool) :
    Nat :=
  if seObligoPorLaSolvencia then min perjuicio precioRecibido else 0

/-- Art. 1854: "El deudor no estará obligado a pagar al cesionario sino el
valor de lo que éste haya dado por el derecho cedido, con los intereses desde
la fecha en que se haya notificado la cesión al deudor." Las cesiones
gratuitas, judiciales o de los numerales 1 a 3 quedan exceptuadas. Art. 1855:
el deudor no puede oponer este beneficio "después de transcurridos nueve días
desde la notificación del decreto en que se manda ejecutar la sentencia." -/
def pagaElDeudor (valorDelDerecho pagadoPorElCesionario intereses : Nat)
    (exceptuada : Bool) (diasDesdeElDecreto : Nat) : Nat :=
  if exceptuada || 9 < diasDesdeElDecreto then valorDelDerecho
  else min valorDelDerecho (pagadoPorElCesionario + intereses)

theorem beneficio_no_aumenta (v p i : Nat) (e : Bool) (d : Nat) :
    pagaElDeudor v p i e d ≤ v := by
  unfold pagaElDeudor
  split
  · exact Nat.le_refl v
  · exact Nat.min_le_left _ _

/-! ## Art. 1863: la misma cosa arrendada a dos personas -/

/-- Situación de cada arrendatario. -/
structure Arrendatario where
  fechaDelTitulo : Nat
  fechaDeEntrega : Option Nat
  deriving Repr

/-- Art. 1863: "el arrendatario a quien se haya entregado la cosa será
preferido; si se ha entregado a los dos, la entrega posterior no valdrá; si a
ninguno, el título anterior prevalecerá." Devuelve `true` si prefiere al
primero. -/
def prefiereAlPrimero (a b : Arrendatario) : Bool :=
  match a.fechaDeEntrega, b.fechaDeEntrega with
  | some _, none => true
  | none, some _ => false
  | some x, some y => decide (x ≤ y)
  | none, none => decide (a.fechaDelTitulo ≤ b.fechaDelTitulo)

example : prefiereAlPrimero ⟨1, none⟩ ⟨2, some 5⟩ = false ∧
    prefiereAlPrimero ⟨1, none⟩ ⟨2, none⟩ = true := by decide

/-! ## Art. 1869: rebaja por reparaciones -/

/-- Art. 1869: el arrendatario sufre las reparaciones urgentes "pero tendrá
derecho a que se le rebaje, entre tanto, el precio o renta, a proporción de
dicha parte." Parte de la cosa de que se le priva, en centésimas. -/
def rebajaPorReparaciones (renta centesimasPrivadas : Nat) : Nat :=
  renta * min centesimasPrivadas 100 / 100

theorem rebaja_no_pasa_de_la_renta (r c : Nat) : rebajaPorReparaciones r c ≤ r := by
  unfold rebajaPorReparaciones
  have h : r * min c 100 ≤ r * 100 := Nat.mul_le_mul_left r (Nat.min_le_right c 100)
  omega

/-! ## Art. 1884: costo del justiprecio -/

/-- Art. 1884: a falta de prueba del precio "se estará al justiprecio de
peritos; y los costos de esta operación se dividirán entre el arrendador y el
arrendatario, por partes iguales." Lo que paga cada uno. -/
def costoDePeritosPorParte (costo : Nat) : Nat := costo / 2

/-! ## Arts. 1885, 1892, 1917, 1927 y 1943: períodos de pago y desahucio -/

/-- Unidad del período de pago. -/
inductive Periodo where
  | dia
  | semana
  | mes
  | anio
  deriving Repr, DecidableEq

/-- Clase de cosa arrendada. -/
inductive Cosa where
  | predioUrbano
  | predioRustico
  | mueble (periodoPactado : Periodo)
  deriving Repr, DecidableEq

/-- Art. 1885: sin estipulación ni costumbre, "La renta de predios urbanos se
pagará por meses, la de predios rústicos por años." Si una cosa mueble se
arrienda por años, meses o días, "cada una de las pensiones periódicas se
deberá inmediatamente después de la expiración del respectivo año, mes o
día." -/
def periodoDePagoSupletorio : Cosa → Periodo
  | .predioUrbano => .mes
  | .predioRustico => .anio
  | .mueble p => p

/-- Art. 1892: "La anticipación se ajustará al período o medida del tiempo que
regula los pagos. Si se arrienda a tanto por día, semana, mes, el desahucio
será respectivamente de un día, de una semana, de un mes." -/
def anticipacionDelDesahucio (pago : Periodo) : Periodo := pago

/-- Art. 1917: en casas, almacenes y edificios el desahucio "deberá darse con
anticipación de un período entero". -/
def anticipacionEnEdificios (pago : Periodo) : Periodo := pago

theorem desahucio_general_y_de_edificios (p : Periodo) :
    anticipacionDelDesahucio p = anticipacionEnEdificios p := rfl

/-- Art. 1927: en predios rústicos sin tiempo fijo "deberá darse el desahucio
con anticipación de un año". "El día del año en que principió la entrega del
fundo al colono, se mirará como el día inicial de todos los años sucesivos".
Con los días contados desde la entrega, el arriendo cesa en el primer
aniversario que esté al menos un año después del desahucio. Años completos
desde la entrega en que puede cesar, dado el número de años completos
transcurridos al darlo y si se dio justo en un aniversario. -/
def aniversarioDeCese (aniosAlDesahucio : Nat) (justoEnAniversario : Bool) : Nat :=
  if justoEnAniversario then aniosAlDesahucio + 1 else aniosAlDesahucio + 2

theorem cese_al_menos_un_anio_despues (a : Nat) (b : Bool) : a + 1 ≤ aniversarioDeCese a b := by
  cases b <;> simp [aniversarioDeCese]

/-- Art. 1943: con retribución en pensiones periódicas, la noticia para dar
fin al servicio inmaterial tendrá una anticipación "de medio período, a lo
menos." Días de anticipación mínimos para un período de `d` días. -/
def anticipacionDelServicio (diasDelPeriodo : Nat) : Nat := (diasDelPeriodo + 1) / 2

theorem medio_periodo (d : Nat) : d ≤ 2 * anticipacionDelServicio d := by
  unfold anticipacionDelServicio
  omega

/-! ## Arts. 1886 y 1896: renta de los días que faltan -/

/-- Art. 1896: cuando el arriendo cesa por desahucio o por el plazo, "el
arrendatario estará obligado a pagar la renta de todos los días que falten para
que cese, aunque voluntariamente restituya la cosa antes del último día." -/
def rentaHastaElCese (rentaDiaria diasQueFaltan : Nat) : Nat := rentaDiaria * diasQueFaltan

/-- Art. 1886: si termina por culpa del arrendatario, paga "la renta por el
tiempo que falte hasta el día en que, desahuciando, hubiera podido hacer cesar el
arriendo". Se libra "proponiendo, bajo su responsabilidad, persona idónea que le
sustituya por el tiempo que falte, y prestando al efecto fianza u otra seguridad
suficiente". -/
def rentaPorCulpaDelArrendatario (rentaDiaria diasQueFaltan : Nat)
    (sustitutoIdoneo prestaSeguridad : Bool) : Nat :=
  if sustitutoIdoneo && prestaSeguridad then 0 else rentaDiaria * diasQueFaltan

/-- Un sustituto sin fianza ni otra seguridad no libera de la renta. -/
example : rentaPorCulpaDelArrendatario 100 20 true false = 2000 := by decide
example : rentaPorCulpaDelArrendatario 100 20 true true = 0 := by decide

/-! ## Art. 1897: renovación tácita -/

/-- Art. 1897: renovado el arriendo de un predio urbano por pagar la renta de
un tiempo posterior, lo es "pero no por más tiempo que el de tres meses en los
predios urbanos, salvo lo dispuesto en la Ley de Inquilinato". Meses de la
renovación. -/
def mesesDeRenovacionUrbana (mesesPagados : Nat) : Nat := min mesesPagados 3

/-! ## Art. 1903: quién respeta el arriendo -/

/-- Cómo adquiere quien sucede al arrendador. -/
inductive Sucesor where
  | tituloLucrativo
  | tituloOneroso
  | acreedorHipotecario
  deriving Repr, DecidableEq

/-- Art. 1903: respetan el arriendo "1. Aquel a quien se transfiere el derecho
del arrendador por un título lucrativo;" "2. Aquel a quien se transfiere el
derecho del arrendador, a título oneroso, si el arrendamiento se ha hecho por
escritura pública; exceptuados los acreedores hipotecarios;" y "3. Los
acreedores hipotecarios, si el arrendamiento se ha hecho por escritura
pública, inscrita en el libro correspondiente del Registrador de la Propiedad
antes de la inscripción hipotecaria." -/
def respetaElArriendo (s : Sucesor) (escrituraPublica inscritaAntesDeLaHipoteca : Bool) : Bool :=
  match s with
  | .tituloLucrativo => true
  | .tituloOneroso => escrituraPublica
  | .acreedorHipotecario => escrituraPublica && inscritaAntesDeLaHipoteca

/-- Quien obliga al acreedor hipotecario obliga también al comprador. -/
theorem hipotecario_mas_exigente (e i : Bool) (h : respetaElArriendo .acreedorHipotecario e i = true) :
    respetaElArriendo .tituloOneroso e i = true := by
  cases e <;> simp_all [respetaElArriendo]

/-! ## Art. 1918: mora en locales fuera del perímetro urbano -/

/-- Art. 1918: "La mora de un período entero en el pago de pensiones" da
derecho, "después de dos reconvenciones, entre las cuales medien a lo menos
cuatro días, para hacer cesar inmediatamente el arriendo, si no se presta
seguridad suficiente de que se verificará el pago dentro de un plazo
razonable, que no bajará de treinta días." `plazoRazonable` es el que fija el
juez, nunca menor de treinta días; `seguridadDePago` son los días en que está
asegurado el pago. -/
def puedeHacerCesarPorMora (periodosEnMora reconvenciones diasEntreReconvenciones
    plazoRazonable : Nat) (seguridadDePago : Option Nat) : Bool :=
  decide (1 ≤ periodosEnMora) && decide (2 ≤ reconvenciones) &&
    decide (4 ≤ diasEntreReconvenciones) &&
    match seguridadDePago with
    | some plazo => decide (max 30 plazoRazonable < plazo)
    | none => true

/-- Asegurar el pago dentro del plazo razonable impide la cesación. -/
theorem seguridad_impide (p r d z : Nat) {plazo : Nat} (h : plazo ≤ max 30 z) :
    puedeHacerCesarPorMora p r d z (some plazo) = false := by
  simp [puedeHacerCesarPorMora]
  omega

/-! ## Art. 1926: ganados del predio -/

/-- Art. 1926: el arrendatario deja "igual número de cabezas de las mismas
edades y calidades"; "Si al fin del arriendo no hubiere en el predio
suficientes animales de las edades y calidades dichas para efectuar la
restitución, pagará la diferencia en dinero, según el valor que entonces
tuvieren." -/
def diferenciaEnDinero (cabezasRecibidas cabezasQueDeja valorPorCabeza : Nat) : Nat :=
  (cabezasRecibidas - cabezasQueDeja) * valorPorCabeza

/-! ## Arts. 1937 y 1939: construcción de una obra -/

/-- Art. 1937, numeral 3: "Si el edificio perece o amenaza ruina, en todo o
parte, en los diez años subsiguientes a su entrega, por vicio de la
construcción", responde el empresario. Meses desde la entrega (I-1505). -/
def responsabilidadDelEmpresario (mesesDesdeLaEntrega : Nat) (vicio : Bool) : Bool :=
  vicio && decide (mesesDesdeLaEntrega < 120)

/-- Art. 1939: muerto el artífice, "Lo que corresponda en razón de los trabajos
hechos se calculará proporcionalmente, tomando en consideración el precio
estipulado para toda la obra." Avance en centésimas. -/
def pagoPorLoHecho (precioTotal centesimasHechas : Nat) : Nat :=
  precioTotal * min centesimasHechas 100 / 100

/-! ## Art. 1954: falta de presentación al transporte -/

/-- Art. 1954: si el pasajero o la carga no se presentan a tiempo, el que
contrató "estará obligado a pagar la mitad del precio o flete." "Igual pena
sufrirá el acarreador que no se presentare en el paraje y tiempo
convenidos." -/
def penaPorNoPresentarse (flete : Nat) : Nat := flete / 2

theorem pena_igual_para_las_dos_partes (f : Nat) : penaPorNoPresentarse f + penaPorNoPresentarse f ≤ f := by
  unfold penaPorNoPresentarse
  omega

end LeyesEcuador.CodigoCivil.Arrendamiento
