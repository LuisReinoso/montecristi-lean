import LeyesEcuador.CodigoTrabajo.FondoReserva

/-!
# Jubilación a cargo de empleadores (Código del Trabajo, Arts. 216 a 219)

Autor: Daniel Sánchez

Quién tiene derecho a la jubilación patronal, cómo se forma el haber
individual de jubilación, los límites de la pensión mensual, el piso del fondo
global, la rebaja de lo depositado en el IESS, la pensión a los herederos y la
exoneración de impuestos.

La pensión sale de los coeficientes, el tiempo de servicios y la edad que fijan
los estatutos del IESS vigentes al 17 de noviembre de 1938, y el Art. 218
remite su tabla a un anexo del Registro Oficial. El texto del Código no la
trae, así que la pensión por coeficientes entra como dato (I-138). Un año de
servicio tiene 365 días (I-02) y los años de servicio son los completos.

Las lecturas que el texto no fija son I-136 a I-140 en
`docs/interpretaciones.md`. Sin regla que se pueda calcular: el Art. 218 (la
tabla de coeficientes es un anexo) y la preferencia de crédito del numeral 4
del Art. 216, que es un rango de prelación sin cifra.
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 216: derecho y haber individual -/

/-- Años completos de servicio, con el año de 365 días. -/
def aniosCompletosDeServicio (diasDeServicio : Nat) : Nat := diasDeServicio / 365

/-- Art. 216: "Los trabajadores que por veinticinco años o más hubieren
prestado servicios, continuada o interrumpidamente, tendrán derecho a ser
jubilados por sus empleadores". Los días de servicio de todos los períodos se
suman. -/
def tieneDerechoAJubilacionPatronal (diasDeServicio : Nat) : Bool :=
  25 * 365 ≤ diasDeServicio

/-- Quien sirvió veinticinco años exactos tiene el derecho; con un día menos,
no. -/
example : tieneDerechoAJubilacionPatronal (25 * 365) = true := by decide

example : tieneDerechoAJubilacionPatronal (25 * 365 - 1) = false := by decide

/-- El tiempo de períodos interrumpidos se suma. -/
def diasDeServicioInterrumpido (periodos : List Nat) : Nat := periodos.sum

/-- Dos períodos que suman veinticinco años dan el derecho. -/
example : tieneDerechoAJubilacionPatronal (diasDeServicioInterrumpido [10 * 365, 15 * 365]) =
    true := by decide

/-- Art. 216, numeral 1, literal b): "Por una suma equivalente al cinco por
ciento del promedio de la remuneración anual percibida en los cinco últimos
años, multiplicada por los años de servicio." Recibe lo percibido en cada uno
de los cinco últimos años (I-136). -/
def sumaPorRemuneracion (remuneracionesAnuales : List Centavos) (aniosDeServicio : Nat) :
    Centavos :=
  porcentaje 5 (remuneracionesAnuales.sum / 5) * aniosDeServicio

/-- Art. 216, numeral 1: "Se considerará como 'haber individual de
jubilación' el formado por las siguientes partidas:" literal a), "Por el fondo
de reserva a que tenga derecho el trabajador", y literal b), la suma por
remuneración. -/
def haberIndividualDeJubilacion (fondoDeReserva : Centavos)
    (remuneracionesAnuales : List Centavos) (aniosDeServicio : Nat) : Centavos :=
  fondoDeReserva + sumaPorRemuneracion remuneracionesAnuales aniosDeServicio

/-- Con US$ 5.000 de fondo, US$ 6.000 de remuneración en cada uno de los cinco
últimos años y veinticinco años de servicio, el haber es de US$ 12.500: el
cinco por ciento de 6.000 son 300, por 25 años, más el fondo. -/
example : haberIndividualDeJubilacion (usd 5000) (List.replicate 5 (usd 6000)) 25 =
    usd 12500 := by decide

/-- El haber nunca es menor que el fondo de reserva. -/
theorem haber_ge_fondo (f : Centavos) (rs : List Centavos) (a : Nat) :
    f ≤ haberIndividualDeJubilacion f rs a := by
  unfold haberIndividualDeJubilacion
  exact Nat.le_add_right f _

/-- Más años de servicio nunca dan un haber menor. -/
theorem haber_monotono (f : Centavos) (rs : List Centavos) {a₁ a₂ : Nat} (h : a₁ ≤ a₂) :
    haberIndividualDeJubilacion f rs a₁ ≤ haberIndividualDeJubilacion f rs a₂ := by
  unfold haberIndividualDeJubilacion sumaPorRemuneracion
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) f

/-! ## Art. 216, numeral 2: límites de la pensión mensual -/

/-- Art. 216, numeral 2: la pensión "en ningún caso" será "inferior a treinta
dólares de los Estados Unidos de América (US $ 30) mensuales, si solamente
tiene derecho a la jubilación del empleador, y de veinte dólares de los
Estados Unidos de América (US $ 20) mensuales, si es beneficiario de doble
jubilación." Piso según el caso. -/
def pisoDePensionJubilar (dobleJubilacion : Bool) : Centavos :=
  if dobleJubilacion then usd 20 else usd 30

/-- Art. 216, numeral 2: "En ningún caso la pensión mensual de jubilación
patronal será mayor que la remuneración básica unificada media del último
año". La pensión que dan los coeficientes (dato, I-138) se sube hasta el piso
y se baja hasta el tope.

Art. 216, numeral 2: "Exceptuase de esta disposición, a los municipios y consejos
provinciales del país que conforman el régimen seccional autónomo", que regulan la
jubilación patronal con ordenanzas. El modelo no trata aparte a esos empleadores
(I-265). -/
def pensionMensualJubilar (pensionPorCoeficientes remuneracionBasicaMedia : Centavos)
    (dobleJubilacion : Bool) : Centavos :=
  min (max pensionPorCoeficientes (pisoDePensionJubilar dobleJubilacion))
    remuneracionBasicaMedia

/-- La pensión nunca pasa de la remuneración básica unificada media. -/
theorem pension_le_tope (p r : Centavos) (d : Bool) :
    pensionMensualJubilar p r d ≤ r := by
  unfold pensionMensualJubilar
  exact Nat.min_le_right _ _

/-- Si el tope alcanza el piso, la pensión nunca queda por debajo del piso. -/
theorem pension_ge_piso (p r : Centavos) (d : Bool) (h : pisoDePensionJubilar d ≤ r) :
    pisoDePensionJubilar d ≤ pensionMensualJubilar p r d := by
  unfold pensionMensualJubilar
  exact Nat.le_min.mpr ⟨Nat.le_max_right _ _, h⟩

/-- El piso de quien tiene doble jubilación es menor que el de quien solo
tiene la patronal. -/
theorem piso_doble_menor : pisoDePensionJubilar true < pisoDePensionJubilar false := by
  decide

/-- Una pensión calculada de US$ 10 sube al piso de US$ 30; una de US$ 900 con
tope de US$ 470 baja al tope. -/
example : pensionMensualJubilar (usd 10) (usd 470) false = usd 30 := by decide

example : pensionMensualJubilar (usd 900) (usd 470) false = usd 470 := by decide

example : pensionMensualJubilar (usd 10) (usd 470) true = usd 20 := by decide

/-! ## Art. 216, numeral 3: fondo global y piso -/

/-- Art. 216, numeral 3: "el jubilado no podrá percibir por concepto de
jubilación patronal una cantidad inferior al cincuenta por ciento del sueldo,
salario básico o remuneración básica mínima unificada sectorial que
correspondiere al puesto que ocupaba el jubilado al momento de acogerse al
beneficio, multiplicado por los años de servicio." El inciso va en la regla del
fondo global y se aplica a esa suma, no a la pensión mensual (I-137). -/
def pisoDelFondoGlobal (sueldoSectorialDelPuesto : Centavos) (aniosDeServicio : Nat) :
    Centavos :=
  porcentaje 50 sueldoSectorialDelPuesto * aniosDeServicio

/-- Leído como piso de la pensión mensual, el inciso contradice el tope del
numeral 2: si el sueldo del puesto alcanza el tope (la remuneración básica
media) y el jubilado sirvió tres años o más, el piso supera el tope (I-137). Se
exigen al menos 4 centavos de sueldo para que el redondeo no lo impida. -/
theorem piso_como_pension_supera_el_tope (sueldo tope : Nat) (anios : Nat)
    (h1 : tope ≤ sueldo) (h2 : 4 ≤ sueldo) (h3 : 3 ≤ anios) :
    tope < pisoDelFondoGlobal sueldo anios := by
  unfold pisoDelFondoGlobal porcentaje
  have h4 : sueldo * 50 / 100 * 3 ≤ sueldo * 50 / 100 * anios := Nat.mul_le_mul_left _ h3
  omega

/-- Art. 216, numeral 3: "El acuerdo de las partes deberá constar en acta
suscrita ante notario o autoridad competente judicial o administrativa, con lo
cual se extinguirá definitivamente la obligación del empleador". La
obligación se extingue con el acta. -/
def fondoGlobalExtingueLaObligacion (actaAnteNotarioOAutoridad : Bool) : Bool :=
  actaAnteNotarioOAutoridad

/-! ## Art. 216, inciso final: trabajadores afiliados -/

/-- Art. 216: a los afiliados "se aplicarán las mismas reglas, pero el
empleador tendrá derecho a que del fondo de jubilación formado de acuerdo con
la regla 1, se le rebaje la suma total que hubiere depositado en el Instituto
Ecuatoriano de Seguridad Social en concepto de aporte del empleador o por
fondo de reserva del mismo." La rebaja no deja el haber bajo cero (I-139). Solo se
rebaja el fondo de reserva, no el aporte del empleador: es el precedente obligatorio
de la Corte Nacional (Resolución 16-2025, R.O.-6S. 159, 7-XI-2025; I-273).

Art. 216, último inciso: "En todo caso se tomarán en cuenta para la rebaja del haber
individual de jubilación, los valores que por fondos de reserva hubiese legalmente
depositado el empleador o entregado al trabajador." -/
def haberNetoDelAfiliado (haber fondoDepositadoEnIess fondosEntregadosAlTrabajador : Centavos) :
    Centavos :=
  haber - (fondoDepositadoEnIess + fondosEntregadosAlTrabajador)

/-- Da lo mismo depositar el fondo de reserva o entregarlo cada mes al trabajador. -/
example : haberNetoDelAfiliado (usd 12500) (usd 5000) 0 = usd 7500 ∧
    haberNetoDelAfiliado (usd 12500) 0 (usd 5000) = usd 7500 := by decide

/-- La rebaja nunca aumenta el haber. -/
theorem haber_neto_le (h d e : Centavos) : haberNetoDelAfiliado h d e ≤ h := by
  unfold haberNetoDelAfiliado
  exact Nat.sub_le h (d + e)

/-- Si el empleador depositó en el IESS o entregó el fondo de reserva completo, el
literal a) del haber queda cancelado: el haber neto no pasa de la suma por
remuneración. -/
theorem fondo_depositado_cancela_el_literal_a (f : Centavos) (rs : List Centavos)
    (a : Nat) (hd he : Centavos) (h : f ≤ hd + he) :
    haberNetoDelAfiliado (haberIndividualDeJubilacion f rs a) hd he ≤
      sumaPorRemuneracion rs a := by
  unfold haberNetoDelAfiliado haberIndividualDeJubilacion
  exact Nat.sub_le_of_le_add (Nat.add_comm (hd + he) _ ▸ Nat.add_le_add_right h _)

/-! ## Art. 217: herederos -/

/-- Art. 217: "sus herederos tendrán derecho a recibir durante un año, una
pensión igual a la que percibía el causante". Doce mensualidades (I-140). -/
def pensionDeHerederos (pensionDelCausante : Centavos) : Centavos := 12 * pensionDelCausante

example : pensionDeHerederos (usd 100) = usd 1200 := by decide

/-! ## Art. 219: exoneración de impuestos -/

/-- Art. 219: "Las pensiones jubilares no están sujetas al pago de impuesto
alguno." -/
def impuestoSobrePensionJubilar (_pension : Centavos) : Centavos := 0

/-- La pensión neta es la pensión entera. -/
theorem pension_sin_impuesto (p : Centavos) : p - impuestoSobrePensionJubilar p = p := by
  simp [impuestoSobrePensionJubilar]

end LeyesEcuador.CodigoTrabajo
