import LeyesEcuador.CodigoTrabajo.ObligacionesEmpleador
import LeyesEcuador.LeySeguridadSocial.FondoReservaCesantia

/-!
# Afiliación, recaudación, mora patronal y préstamos (Ley de Seguridad Social, Arts. 63, 73, 89, 94 a 96, 149, 152 y 153)

Autor: Daniel Sánchez

Plazos del aviso de entrada y del pago de aportes, interés por mora, cuándo
responde el empleador moroso, qué prestaciones se dan aunque haya mora, los
préstamos quirografarios, el fondo de reserva de la construcción y la
afiliación voluntaria.

El aviso de entrada del Art. 73 es el mismo del Art. 42, numeral 31, del
Código del Trabajo (`ObligacionesEmpleador.lean`); aquí se prueba la igualdad.
Las lecturas que el texto no fija son I-821 e I-822 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LeySeguridadSocial

/-! ## Art. 73: inscripción, avisos y pago -/

/-- Art. 73: el empleador debe inscribir al trabajador "desde el primer día
de labor, y a remitir al IESS el aviso de entrada dentro de los primeros quince
(15) días, con excepción de los empleadores del sector agrícola que están
exentos de remitir los avisos de entrada y de salida". -/
def avisoDeEntradaEnPlazo (empleadorAgricola : Bool) (diasDesdeElIngreso : Nat) : Bool :=
  empleadorAgricola || diasDesdeElIngreso ≤ 15

/-- Fuera del sector agrícola, el plazo del Art. 73 es el del Art. 42,
numeral 31, del Código del Trabajo. -/
theorem aviso_igual_al_codigo (d : Nat) :
    avisoDeEntradaEnPlazo false d = CodigoTrabajo.avisoDeEntradaOportuno d := by
  simp [avisoDeEntradaEnPlazo, CodigoTrabajo.avisoDeEntradaOportuno]

/-- Art. 73: "El empleador dará aviso al IESS de la modificación del sueldo o
salario, la enfermedad, la separación del trabajador, u otra novedad relevante
para la historia laboral del asegurado, dentro del término de tres (3) días
posteriores a la ocurrencia del hecho." -/
def avisoDeNovedadEnPlazo (diasDesdeElHecho : Nat) : Bool := diasDesdeElHecho ≤ 3

/-- Art. 73: se deben "pagar las aportaciones del Seguro Universal Obligatorio
de sus Afiliados dentro del plazo de quince (15) días posteriores al mes que
correspondan los aportes. En caso de incumplimiento, serán sujetos de mora".
Días contados desde el fin del mes de los aportes. -/
def enMora (diasDesdeElFinDelMes : Nat) : Bool := 15 < diasDesdeElFinDelMes

/-- Art. 73: "Se excluye del cobro de multas por concepto de moras e intereses
así como de responsabilidad patronal, a las personas que realizan trabajo no
remunerado del hogar, a los miembros de la unidad económica familiar y a los
trabajadores autónomos de la cultura." -/
def sujetoAMultasPorMora (trabajoNoRemuneradoDelHogarOCultura : Bool) (dias : Nat) : Bool :=
  !trabajoNoRemuneradoDelHogarOCultura && enMora dias

/-! ## Art. 89: interés por mora -/

/-- Art. 89: la mora "causará un interés equivalente al máximo convencional
permitido por el Banco Central del Ecuador, a la fecha de liquidación de la
mora, incrementado en cuatro puntos." Tasas anuales en puntos básicos (cuatro
puntos son 400). -/
def tasaDeMoraPatronal (maximoConvencional : Nat) : Nat := maximoConvencional + 400

/-- Interés simple sobre lo adeudado por los días de mora, con el año de 365
días (I-821). -/
def interesDeMora (maximoConvencional : Nat) (adeudado : Centavos) (diasDeMora : Nat) :
    Centavos :=
  adeudado * tasaDeMoraPatronal maximoConvencional * diasDeMora / (10000 * 365)

/-- Con un máximo convencional del 16 %, la tasa es del 20 % y un año de mora
sobre US$ 1.000 cuesta US$ 200. -/
example : interesDeMora 1600 (usd 1000) 365 = usd 200 := by decide

/-- La mora nunca cuesta menos que el máximo convencional. -/
theorem mora_sobre_el_maximo (m : Nat) : m < tasaDeMoraPatronal m := by
  simp only [tasaDeMoraPatronal]
  omega

/-! ## Arts. 94 a 96: responsabilidad patronal -/

/-- Art. 94: el IESS no puede cobrar al empleador las prestaciones por
enfermedad, maternidad, funerales y fondo mortuorio cuando el empleador "hubiere
cancelado todas sus obligaciones con el IESS hasta TREINTA (30) días plazo
después de encontrarse en mora". `diasHastaPonerseAlDia` es `none` si no se
puso al día. -/
def iessCobraPrestacionesAlEmpleador (diasHastaPonerseAlDia : Option Nat) : Bool :=
  match diasHastaPonerseAlDia with
  | none => true
  | some d => 30 < d

/-- Quien se pone al día en treinta días no responde por esas prestaciones. -/
example : iessCobraPrestacionesAlEmpleador (some 30) = false := by decide
example : iessCobraPrestacionesAlEmpleador (some 31) = true := by decide

/-- Art. 95: "dentro de los treinta (30) días de producido el hecho que la
determina, el IESS iniciará el juicio coactivo correspondiente contra el
empleador en mora." -/
def coactivaEnPlazo (diasDesdeElHecho : Nat) : Bool := diasDesdeElHecho ≤ 30

/-- Las prestaciones del Art. 96. -/
inductive PrestacionEnMora where
  | enfermedad
  | maternidad
  | subsidioPorMaternidad
  | seguroDeDesempleo
  | auxilioDeFunerales
  | fondoMortuorio
  | otra
  deriving Repr, DecidableEq

/-- Art. 96: "El Instituto Ecuatoriano de Seguridad Social queda obligado a
conceder las prestaciones por enfermedad, maternidad, subsidio por maternidad,
seguro de desempleo, auxilio de funerales y el fondo mortuorio a todos sus
asegurados que hayan cumplido las condiciones establecidas en esta Ley y los
reglamentos, aún cuando sus patronos estén en mora." Art. 94: "El IESS
concederá inmediatamente tales prestaciones cuando se cumplan los requisitos de
ley, aun cuando no se haga efectiva la responsabilidad del patrono." -/
def seConcedePeseALaMora (p : PrestacionEnMora) (cumpleRequisitos : Bool) : Bool :=
  cumpleRequisitos && p != .otra

/-- La mora del empleador nunca quita una prestación del Art. 96 a quien
cumple los requisitos. -/
theorem mora_no_quita (p : PrestacionEnMora) (h : p ≠ .otra) : seConcedePeseALaMora p true = true := by
  cases p <;> simp_all [seConcedePeseALaMora]

/-! ## Art. 63: préstamos quirografarios -/

/-- Art. 63: el IESS presta a los afiliados "que a la fecha de la solicitud
del préstamo certifiquen al menos treinta y seis (36) imposiciones mensuales";
a jubilados y pensionistas; "por una cantidad de hasta sesenta (60) salarios
básicos unificados del trabajador en general". El plazo "será de hasta cinco
años" y "No se podrá excluir a ningún beneficiario del crédito quirografario
por motivo de edad." -/
def prestamoQuirografarioValido (salarioBasico : Centavos) (imposiciones : Nat)
    (jubiladoOPensionista : Bool) (monto : Centavos) (plazoEnMeses : Nat) : Bool :=
  (jubiladoOPensionista || 36 ≤ imposiciones) && monto ≤ 60 * salarioBasico &&
    plazoEnMeses ≤ 60

/-- Con el salario básico de 2026, el tope es US$ 28.920. -/
example : prestamoQuirografarioValido (usd 482) 36 false (usd 28920) 60 = true := by decide
example : prestamoQuirografarioValido (usd 482) 36 false (usd 28921) 60 = false := by decide
example : prestamoQuirografarioValido (usd 482) 35 false (usd 1000) 12 = false := by decide

/-! ## Art. 149: fondo de reserva en la construcción -/

/-- Art. 149: "Cualquiera que fuese el tiempo de aseguramiento de los
trabajadores de la construcción, el empleador está obligado a remitir al
Instituto Ecuatoriano de Seguridad Social, junto con las demás aportaciones
mensuales, el valor equivalente a la doceava parte del salario percibido por
el trabajador". -/
def fondoDeReservaConstruccion (salario : Centavos) : Centavos := salario / 12

/-- La doceava parte nunca es menor que el 8,33 % del Art. 280. -/
theorem doceava_ge_833 (s : Nat) : depositoMensualDelFondo s ≤ fondoDeReservaConstruccion s := by
  simp only [depositoMensualDelFondo, fondoDeReservaConstruccion, Centavos]
  omega

/-- En la construcción el fondo se paga desde el primer mes: con seis meses de
trabajo ya hay fondo, aunque el Código del Trabajo no dé fondo antes del primer
año (Art. 196). -/
example : 6 * fondoDeReservaConstruccion (usd 600) = usd 300 ∧
    CodigoTrabajo.fondoDeReserva (usd 600) 180 = 0 := by decide

/-! ## Arts. 152 a 154: afiliación voluntaria -/

/-- Art. 152: "El IESS aceptará la afiliación voluntaria de toda persona mayor
de edad no comprendida entre los sujetos obligados del artículo 2". Mayor de
edad son dieciocho años cumplidos (I-822). -/
def puedeAfiliarseVoluntariamente (edad : Nat) (sujetoObligado : Bool) : Bool :=
  18 ≤ edad && !sujetoObligado

/-- Art. 153: "El afiliado voluntario pagará los aportes fijados por el IESS
sobre los ingresos que realmente perciba y, en ningún caso, sobre valores
inferiores al salario mínimo de aportación." Base de sus aportes. -/
def baseDelAfiliadoVoluntario (ingresos salarioMinimoDeAportacion : Centavos) : Centavos :=
  max ingresos salarioMinimoDeAportacion

theorem base_voluntaria_ge (i s : Centavos) : s ≤ baseDelAfiliadoVoluntario i s :=
  Nat.le_max_right i s

end LeyesEcuador.LeySeguridadSocial
