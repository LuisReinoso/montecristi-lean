import LeyesEcuador.CodigoCivil.Personas

/-!
# Sociedad conyugal: haber, recompensas, administración y gananciales (Código Civil, Arts. 147 a 210)

Autor: Daniel Sánchez

> Art. 198: "Hechas las antedichas deducciones, el residuo se dividirá por
> mitades entre los dos cónyuges."

Los montos están en centavos y cada división se redondea hacia abajo (I-01).
Los plazos de años se cuentan en meses completos (I-1505).

Lean prueba, entre otras cosas, que, salvo capitulaciones (Art. 152,
numeral 3), lo adquirido a título gratuito no entra al haber social (Arts. 158 y 164), que la recompensa por expensas nunca
pasa de lo gastado (Art. 177), que las dos mitades de gananciales no reparten
más que el residuo (Art. 198) y que el cónyuge que oculta una cosa termina con
menos que si la hubiera declarado (Art. 193).
-/

namespace LeyesEcuador.CodigoCivil.SociedadConyugal

open LeyesEcuador.CodigoCivil

/-! ## Arts. 147 y 182: responsabilidad subsidiaria hasta el beneficio -/

/-- Art. 147: obligan a la sociedad "y, subsidiariamente, su propio
patrimonio, hasta el monto del beneficio que les hubiere reportado el acto o
contrato." Art. 182: los acreedores personales persiguen "subsidiariamente en
los bienes sociales, hasta el monto del beneficio que le hubiere reportado el
acto o contrato". Lo que responde el patrimonio subsidiario por lo que quedó
impago. -/
def responsabilidadSubsidiaria (impago beneficio : Nat) : Nat := min impago beneficio

theorem sin_beneficio_no_responde (d : Nat) : responsabilidadSubsidiaria d 0 = 0 := by
  simp [responsabilidadSubsidiaria]

/-! ## Arts. 157, 158, 164 y 167: qué entra al haber social -/

/-- Título de una adquisición. -/
inductive Titulo where
  /-- Art. 157, numeral 1: "los salarios y emolumentos de todo género de
  empleos y oficios, devengados durante el matrimonio;" -/
  | salario
  /-- Art. 157, numeral 2: frutos, réditos, pensiones e intereses. -/
  | frutos
  /-- Art. 157, numerales 3 y 4: dinero, fungibles y muebles aportados o adquiridos, con
  cargo de restituir su valor. -/
  | dineroOMuebles
  /-- Art. 157, numeral 5: "todos los bienes que cualquiera de los cónyuges adquiera
  durante el matrimonio, a título oneroso." -/
  | onerosoDeInmueble
  /-- Art. 158: "a título de donación, herencia o legado". -/
  | gratuito
  deriving Repr, DecidableEq

/-- Art. 157 y Art. 158: "se agregarán a los bienes del cónyuge donatario,
heredero o legatario". Art. 164: "no se atenderá a si las donaciones u otros
actos gratuitos a favor de un cónyuge han sido hechos por consideración al
otro." Art. 167: "La especie adquirida durante la sociedad no pertenece a ésta,
aunque se haya adquirido a título oneroso, cuando la causa o título de la
adquisición ha precedido a la sociedad." Las exclusiones pactadas según el Art.
152, numeral 4, y las excepciones del Art. 159 llegan como
`excluidoPorCapitulacionesOArt159`. Los bienes que las capitulaciones hacen ingresar
(Art. 152, numeral 3) quedan fuera del modelo. -/
def ingresaAlHaberSocial (t : Titulo) (duranteElMatrimonio causaAnterior
    excluidoPorCapitulacionesOArt159 : Bool) : Bool :=
  match t with
  | .gratuito => false
  | .dineroOMuebles => !excluidoPorCapitulacionesOArt159
  | .onerosoDeInmueble =>
    duranteElMatrimonio && !causaAnterior && !excluidoPorCapitulacionesOArt159
  | _ => duranteElMatrimonio && !excluidoPorCapitulacionesOArt159

theorem gratuito_no_entra_sin_capitulaciones (d c e : Bool) :
    ingresaAlHaberSocial .gratuito d c e = false := rfl

theorem causa_anterior_no_entra (d e : Bool) :
    ingresaAlHaberSocial .onerosoDeInmueble d true e = false := by
  cases d <;> rfl

/-- Arts. 157, numerales 3 y 4: el dinero y los muebles aportados entran "obligándose la
sociedad a la restitución de igual suma". -/
theorem aporte_de_dinero_entra : ingresaAlHaberSocial .dineroOMuebles false false false = true := rfl

/-! ## Arts. 160 y 161: condominio a prorrata -/

/-- Art. 160: el terreno contiguo que no puede desmembrarse sin daño hace que
"la sociedad y el dicho cónyuge serán condueños del todo, a prorrata de los
respectivos valores al tiempo de la incorporación." Art. 161: la cosa
proindiviso adquirida pertenece "a prorrata del valor de la cuota que
pertenecía al primero, y de lo que haya costado la adquisición del resto."
Parte de la sociedad en el valor del todo. -/
def parteDeLaSociedad (valorDelTodo aporteDeLaSociedad aporteDelConyuge : Nat) : Nat :=
  valorDelTodo * aporteDeLaSociedad / (aporteDeLaSociedad + aporteDelConyuge)

/-- Parte del cónyuge, el resto del todo. -/
def parteDelConyuge (valorDelTodo aporteDeLaSociedad aporteDelConyuge : Nat) : Nat :=
  valorDelTodo - parteDeLaSociedad valorDelTodo aporteDeLaSociedad aporteDelConyuge

example : parteDeLaSociedad 900 100 200 = 300 ∧ parteDelConyuge 900 100 200 = 600 := by decide

/-! ## Art. 166: saldos de la subrogación -/

/-- Art. 166: si el precio de venta de la finca antigua "excede al precio de
compra de la nueva, la sociedad deberá este exceso al cónyuge subrogante; y si,
por el contrario, el precio de compra de la nueva finca excediere al precio de
venta de la antigua, el cónyuge subrogante deberá este exceso a la sociedad."
"Pero no se entenderá haber subrogación, cuando el saldo en favor o en contra
de la sociedad excediere a la mitad del precio de la finca que se recibe". -/
def haySubrogacion (precioAntigua precioNueva : Nat) : Bool :=
  let saldo := max precioAntigua precioNueva - min precioAntigua precioNueva
  decide (2 * saldo ≤ precioNueva)

/-- Lo que la sociedad debe al cónyuge subrogante (positivo) y lo que el
cónyuge debe a la sociedad. -/
def debeLaSociedad (precioAntigua precioNueva : Nat) : Nat := precioAntigua - precioNueva
def debeElConyuge (precioAntigua precioNueva : Nat) : Nat := precioNueva - precioAntigua

theorem un_solo_saldo (a n : Nat) : debeLaSociedad a n = 0 ∨ debeElConyuge a n = 0 := by
  simp only [debeLaSociedad, debeElConyuge]
  omega

/-- Vendida en 100 y comprada en 140: hay subrogación y el cónyuge debe 40;
comprada en 250, el saldo de 150 pasa de la mitad y no hay subrogación. -/
example : haySubrogacion 100 140 = true ∧ debeElConyuge 100 140 = 40 ∧
    haySubrogacion 100 250 = false := by decide

/-! ## Art. 169: donaciones remuneratorias -/

/-- Art. 169: las donaciones remuneratorias "hechas por servicios que daban
acción contra dicha persona, aumentan el haber social hasta el valor de lo que
se habría tenido derecho a pedir por ellos, y no más; salvo que dichos
servicios se hayan prestado antes de la sociedad". Lo que entra al haber. -/
def remuneratoriaAlHaber (donado valorExigible : Nat) (dabaAccion antesDeLaSociedad : Bool) : Nat :=
  if dabaAccion && !antesDeLaSociedad then min donado valorExigible else 0

/-! ## Arts. 177 y 193: recompensas -/

/-- Art. 177: se debe recompensa por las expensas "en cuanto dichas expensas
hayan aumentado el valor de los bienes, y en cuanto subsistiere este valor a la
fecha de la disolución de la sociedad; a menos que este aumento de valor
exceda al de las expensas, pues, en tal caso, se deberá sólo el importe de
éstas." -/
def recompensaPorExpensas (expensas aumentoSubsistente : Nat) : Nat := min expensas aumentoSubsistente

theorem recompensa_no_pasa_de_lo_gastado (e a : Nat) : recompensaPorExpensas e a ≤ e :=
  Nat.min_le_left _ _

/-- Art. 198: "el residuo se dividirá por mitades entre los dos cónyuges."
Mitad de cada cónyuge. -/
def mitadDeGananciales (residuo : Nat) : Nat := residuo / 2

theorem mitades_no_exceden (r : Nat) : 2 * mitadDeGananciales r ≤ r := by
  simp only [mitadDeGananciales]
  omega

/-- Art. 193: quien ocultó o distrajo dolosamente una cosa de la sociedad
"perderán su porción en la misma cosa, y estarán obligados a restituirla
doblada." En dinero, sobre esa cosa: el que la ocultó no recibe nada de ella
y paga su doble; el que la declara recibe la mitad de su valor (Art. 198). -/
def netoDelQueOculta (valor : Nat) : Int := -(2 * valor : Int)

def netoDelQueDeclara (valor : Nat) : Int := (valor / 2 : Nat)

theorem ocultar_no_conviene (v : Nat) (h : 0 < v) : netoDelQueOculta v < netoDelQueDeclara v := by
  simp only [netoDelQueOculta, netoDelQueDeclara]
  omega

/-! ## Art. 185: administración extraordinaria -/

/-- Art. 185: "En caso de interdicción de uno de los cónyuges, o de ausencia
de tres años o más sin comunicación con su familia, la administración de la
sociedad corresponderá al otro." Meses completos de ausencia (I-1505). -/
def administracionExtraordinaria (interdiccion : Bool) (mesesDeAusenciaSinComunicacion : Nat) :
    Bool :=
  interdiccion || decide (36 ≤ mesesDeAusenciaSinComunicacion)

/-! ## Art. 190: uso y habitación del único bien de vivienda -/

/-- Un hijo a cargo del cónyuge. -/
structure Hijo where
  edad : Nat
  estudiaSinRecursos : Bool := false
  discapacidadQueImpideSubsistir : Bool := false
  deriving Repr

/-- Art. 190: "los hijos menores de dieciocho años, adultos hasta la edad de
veintiún años que demuestren que se encuentran cursando estudios", y
"aquellos de cualquier edad, que padezcan de una discapacidad". "Hasta la
edad de veintiún años" se lee como antes de cumplirlos (I-1501). -/
def hijoDaDerecho (h : Hijo) : Bool :=
  esMenorDeEdad h.edad || (h.estudiaSinRecursos && decide (h.edad < 21)) ||
    h.discapacidadQueImpideSubsistir

/-- Art. 190: el cónyuge con el cuidado de esos hijos "tendrá derecho real de
uso y habitación, en el caso de que exista un solo bien social destinado a
vivienda." -/
def derechoDeUsoYHabitacion (hijos : List Hijo) (bienesDeVivienda : Nat) : Bool :=
  hijos.any hijoDaDerecho && decide (bienesDeVivienda = 1)

example : derechoDeUsoYHabitacion [{ edad := 20, estudiaSinRecursos := true }] 1 = true ∧
    derechoDeUsoYHabitacion [{ edad := 21, estudiaSinRecursos := true }] 1 = false ∧
    derechoDeUsoYHabitacion [{ edad := 10 }] 2 = false := by decide

/-! ## Arts. 195 y 201: pago del haber y reintegros -/

/-- Art. 195: "el pago del resto del haber deberá hacerse dentro de un año,
contado desde dicha terminación." El juez puede cambiar el plazo, que llega
como dato si lo cambió. Meses completos (I-1505). -/
def pagoDelHaberATiempo (mesesDesdeElInventario : Nat) (plazoJudicial : Option Nat) : Bool :=
  decide (mesesDesdeElInventario < plazoJudicial.getD 12)

example : pagoDelHaberATiempo 11 none = true ∧ pagoDelHaberATiempo 12 none = false := by decide

/-- Art. 201: quien paga por la hipoteca o prenda una deuda de la sociedad
"tendrá acción contra el otro cónyuge para el reintegro de la mitad de lo que
pagare; y pagando una deuda del otro cónyuge, tendrá acción contra él para el
reintegro de todo lo que pagare." -/
def reintegro (pagado : Nat) (deudaSocial : Bool) : Nat := if deudaSocial then pagado / 2 else pagado

/-! ## Arts. 203, 204 y 207: renuncia de gananciales -/

/-- Art. 203: "el cónyuge mayor o sus herederos mayores de edad, tendrán la
facultad de renunciar los gananciales". "No se permite esta renuncia al menor
de edad, ni a sus herederos menores, sino con aprobación judicial." Art. 204:
"El cónyuge podrá renunciar mientras no haya entrado en su poder alguna parte
del haber social, a título de gananciales." -/
def puedeRenunciar (edad : Nat) (aprobacionJudicial recibioGananciales : Bool) : Bool :=
  (esMayorDeEdad edad || aprobacionJudicial) && !recibioGananciales

/-- Art. 204: "Esta acción rescisoria prescribirá en cuatro años, contados
desde la disolución de la sociedad." -/
def rescisionDeLaRenunciaATiempo (mesesDesdeLaDisolucion : Nat) : Bool :=
  decide (mesesDesdeLaDisolucion < 48)

/-- Art. 207: "Si sólo una parte de los herederos de uno de los cónyuges
renuncia, las porciones de los que renuncian acrecen a la porción del otro."
Lo que recibe el otro cónyuge, con la mitad de gananciales de los herederos
repartida por partes iguales y algunas de ellas renunciadas. -/
def porcionDelOtroConyuge (mitad herederos renuncian : Nat) : Nat :=
  mitad + mitad / herederos * renuncian

/-! ## Art. 210: donaciones entre esposos -/

/-- Art. 210: "Ninguno de los esposos podrá hacer donaciones al otro por causa
de matrimonio, sino hasta el valor de la cuarta parte de los bienes propios que
aportare." -/
def donacionPorMatrimonioValida (donado bienesPropiosAportados : Nat) : Bool :=
  decide (4 * donado ≤ bienesPropiosAportados)

theorem cuarta_parte_vale (b : Nat) : donacionPorMatrimonioValida (b / 4) b = true := by
  simp only [donacionPorMatrimonioValida, decide_eq_true_eq]
  omega

end LeyesEcuador.CodigoCivil.SociedadConyugal
