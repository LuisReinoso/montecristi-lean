import LeyesEcuador.RegimenTributario.Iva
import LeyesEcuador.CodigoTrabajo.Artesanos

/-!
# Régimen RIMPE para emprendedores y negocios populares (LRTI, Arts. 97.3 a 97.10)

Autor: Daniel Sánchez

Quiénes entran al régimen, cuánto tiempo, la tabla de cuotas y de tarifas marginales sobre los
ingresos brutos, el mes de pago, el IVA de los negocios populares y las retenciones.

Las tarifas marginales de la tabla de emprendedores tienen centésimas (1,25 %, 1,75 %): se
guardan en centésimas de punto porcentual. Los montos van en centavos.
-/

namespace LeyesEcuador.RegimenTributario

/-! ## Art. 97.3: ámbito -/

/-- Art. 97.3: "Se sujetan a este régimen los sujetos pasivos personas naturales y sociedades con
ingresos brutos anuales hasta trescientos mil dólares de los Estados Unidos de América". -/
def topeRimpe : Nat := usd 300000

/-- Art. 97.3: "constituyen negocios populares aquellos sujetos pasivos, personas naturales, con
ingresos brutos existentes de hasta veinte mil dólares de los Estados Unidos de América"; "todos
los demás sujetos a este régimen constituyen emprendedores." -/
def topeNegocioPopular : Nat := usd 20000

inductive CategoriaRimpe where
  | negocioPopular
  | emprendedor
  deriving DecidableEq, Repr

def categoriaRimpe (personaNatural : Bool) (ingresosBrutos : Nat) : Option CategoriaRimpe :=
  if topeRimpe < ingresosBrutos then none
  else if personaNatural && decide (ingresosBrutos ≤ topeNegocioPopular) then some .negocioPopular
  else some .emprendedor

/-- Una sociedad con ingresos pequeños es emprendedora, no negocio popular. -/
example : categoriaRimpe false (usd 15000) = some .emprendedor := by decide
example : categoriaRimpe true (usd 15000) = some .negocioPopular := by decide
example : categoriaRimpe true (usd 300001) = none := by decide

/-- Art. 97.3: "Por ingresos brutos se entenderán a los ingresos gravados percibidos por el sujeto
pasivo, menos descuentos, devoluciones y sueldos a sus empleados afiliados al Instituto
Ecuatoriano de Seguridad Social pagados por los RIMPE - Negocios Populares, siempre que hubiesen
cumplido con sus obligaciones legales con la precitada institución". -/
def ingresosBrutosRimpe (ingresosGravados descuentosYDevoluciones sueldosAfiliados : Nat)
    (negocioPopularAlDiaConElIess : Bool) : Nat :=
  ingresosGravados - descuentosYDevoluciones -
    (if negocioPopularAlDiaConElIess then sueldosAfiliados else 0)

/-! ## Art. 97.4: exclusiones -/

/-- Art. 97.4: "No podrán acogerse al RIMPE los sujetos pasivos calificados como artesanos, ni
quienes sean receptores de inversión extranjera directa, ni aquellos que desarrollen actividades
en asociación público-privada." Y quien registre en su RUC una actividad excluida "estará
excluido del presente régimen RIMPE aun cuando registre o ejerza otras actividades no
excluidas." Los dividendos o rendimientos financieros se liquidan en su régimen, pero "la
percepción de este tipo de ingresos no es causal de exclusión al régimen RIMPE." -/
def excluidoDelRimpe (actividadesExcluidasEnRuc : Nat) (artesanoCalificado inversionExtranjera
    asociacionPublicoPrivada : Bool) : Bool :=
  decide (0 < actividadesExcluidasEnRuc) || artesanoCalificado || inversionExtranjera ||
    asociacionPublicoPrivada

/-- Un artesano del Código del Trabajo, sin inversión ni operarios, que esté calificado
como tal no puede acogerse al RIMPE. -/
example (tope : Nat) (h : CodigoTrabajo.esArtesano true 0 tope 0 0 = true) :
    excluidoDelRimpe 0 (CodigoTrabajo.esArtesano true 0 tope 0 0) false false = true := by
  simp [excluidoDelRimpe, h]

/-! ## Art. 97.5: vigencia -/

/-- Art. 97.5: "El presente régimen será de aplicación obligatoria por el plazo perentorio de tres
(3) años contados desde la primera declaración del impuesto, siempre que el sujeto pasivo no
perciba ingresos brutos superiores a los trescientos mil dólares". "Los sujetos pasivos que
mantengan su condición de negocios populares se mantendrán dentro del régimen RIMPE mientras
conserven dicha condición." Y "Una vez que el sujeto pasivo hubiere sido excluido del régimen
RIMPE, no podrá ingresar nuevamente". `ejercicio` cuenta desde 0, el de la primera declaración
(I-314). -/
def sigueEnRimpe (ejercicio ingresosBrutos : Nat) (negocioPopular excluidoAntes : Bool) : Bool :=
  !excluidoAntes && decide (ingresosBrutos ≤ topeRimpe) && (negocioPopular || decide (ejercicio < 3))

/-- Un emprendedor sale al cuarto ejercicio; un negocio popular sigue. -/
example : sigueEnRimpe 3 (usd 50000) false false = false ∧ sigueEnRimpe 3 (usd 15000) true false = true := by
  decide

/-- Quien fue excluido no vuelve, con cualquier ingreso. -/
theorem excluido_no_vuelve (e i : Nat) (np : Bool) : sigueEnRimpe e i np true = false := by
  simp [sigueEnRimpe]

/-! ## Art. 97.6: tabla progresiva -/

/-- Art. 97.6: "Los sujetos pasivos dentro del régimen RIMPE pagarán el Impuesto a la Renta
conforme a las siguientes tablas progresivas". Hasta US$ 20.000 hay cuotas fijas (iguales para
negocios populares y emprendedores); desde US$ 20.000, impuesto a la fracción básica y tarifa
marginal sobre la fracción excedente. Sobre US$ 300.000 no hay tabla: "deberá declarar y pagar
el impuesto a la renta conforme lo dispuesto en el régimen general." -/
def impuestoRimpe (i : Nat) : Option Nat :=
  if i ≤ usd 2500 then some 0
  else if i ≤ usd 5000 then some (usd 5)
  else if i ≤ usd 10000 then some (usd 15)
  else if i ≤ usd 15000 then some (usd 35)
  else if i ≤ usd 20000 then some (usd 60)
  else if i ≤ usd 50000 then some (usd 60 + (i - usd 20000) * 100 / 10000)
  else if i ≤ usd 75000 then some (usd 360 + (i - usd 50000) * 125 / 10000)
  else if i ≤ usd 100000 then some (67250 + (i - usd 75000) * 150 / 10000)
  else if i ≤ usd 200000 then some (104750 + (i - usd 100000) * 175 / 10000)
  else if i ≤ usd 300000 then some (279752 + (i - usd 200000) * 200 / 10000)
  else none

example : impuestoRimpe (usd 40000) = some (usd 260) := by decide
example : impuestoRimpe (usd 300000) = some 479752 := by decide
example : impuestoRimpe (usd 300001) = none := by decide

/-- Los tramos empalman en US$ 50.000, 75.000 y 100.000: el impuesto a la fracción básica de cada
uno es lo que deja el anterior al final. -/
theorem tramos_empalman :
    impuestoRimpe (usd 50000) = some (usd 360) ∧
      impuestoRimpe (usd 75000) = some 67250 ∧
      impuestoRimpe (usd 100000) = some 104750 := by
  decide

/-- Hallazgo: en US$ 200.000 la tabla salta dos centavos. El tramo de 1,75 % termina en
US$ 2.797,50, y el siguiente empieza con un impuesto a la fracción básica de US$ 2.797,52. -/
theorem salto_de_dos_centavos_en_200000 :
    impuestoRimpe (usd 200000) = some 279750 ∧ impuestoRimpe (usd 200000 + 1) = some 279752 := by
  decide

/-- El impuesto nunca pasa del 2 % de los ingresos brutos. -/
theorem rimpe_hasta_dos_por_ciento (i t : Nat) (h : impuestoRimpe i = some t) : t * 50 ≤ i := by
  unfold impuestoRimpe at h
  repeat' split at h
  all_goals (try simp only [usd, Option.some.injEq, reduceCtorEq] at *)
  all_goals omega

/-! ## Art. 97.8: declaración y pago -/

/-- Art. 97.8: "El Impuesto a la Renta sujeto al presente régimen se liquidará y pagará hasta el
mes de junio de cada año fiscal". -/
def mesDePagoRimpe : Nat := 6

/-! ## Art. 97.9: IVA -/

/-- Art. 97.9: las operaciones "efectuadas por negocios populares estarán gravadas con tarifa 0%
del Impuesto al Valor Agregado. Los negocios populares no presentarán declaraciones de IVA." Los
emprendedores gravan con la tarifa que corresponda. -/
def tarifaIvaRimpe (c : CategoriaRimpe) (general : Nat) (decretoTuristico : Bool)
    (op : OperacionIva) : Nat :=
  match c with
  | .negocioPopular => 0
  | .emprendedor => tarifaIva general decretoTuristico op

def presentaDeclaracionIva (c : CategoriaRimpe) : Bool := c == .emprendedor

/-- Un negocio popular no cobra IVA ni en la tarifa general. -/
example : tarifaIvaRimpe .negocioPopular 15 false .general = 0 := by decide

/-! ## Art. 97.10: retenciones -/

/-- Art. 97.10: "No estarán sujetos a retención en la fuente del Impuesto a la Renta los pagos
efectuados a contribuyentes categorizados como negocios populares." A los emprendedores se les
retiene "en los porcentajes que mediante resolución establezca el Servicio de Rentas Internas."
El porcentaje del SRI entra como parámetro, en centésimas de punto. -/
def retencionRimpe (c : CategoriaRimpe) (porcentajeSri pago : Nat) : Nat :=
  match c with
  | .negocioPopular => 0
  | .emprendedor => pago * porcentajeSri / 10000

/-- Art. 97.10: "El valor de dichas retenciones constituirá crédito tributario para el pago del
impuesto." -/
def saldoRimpeAPagar (impuesto retenciones : Nat) : Nat := impuesto - retenciones

example : retencionRimpe .negocioPopular 100 (usd 1000) = 0 := by decide
example : retencionRimpe .emprendedor 100 (usd 1000) = usd 10 := by decide

end LeyesEcuador.RegimenTributario
