import LeyesEcuador.CodigoTrabajo.Jornada

/-!
# Jornada, teletrabajo y horas extra (LOSEP, Arts. 25 y 114)

Autor: Daniel Sánchez

La jornada ordinaria de la LOSEP cabe en la del Art. 47 del Código del
Trabajo. Las horas suplementarias y extraordinarias tienen otros recargos y
otros topes que las del Art. 55 del Código: aquí se calculan y se comparan.
El valor de la hora diurna se toma como en el Código: remuneración mensual
dividida para 240 (I-09, I-907).
-/

namespace LeyesEcuador.LOSEP

/-! ## Art. 25: jornada ordinaria y especial -/

/-- Art. 25, literal a: la jornada ordinaria "se cumple por ocho horas diarias
efectivas y continuas, de lunes a viernes y durante los cinco días de cada
semana, con cuarenta horas semanales". Horas de cada día, de lunes a
viernes. -/
def jornadaOrdinaria : List Nat := List.replicate 5 8

/-- La jornada ordinaria del servicio público cumple el tope del Art. 47 del
Código del Trabajo. -/
theorem jornada_dentro_del_codigo :
    CodigoTrabajo.jornadaOrdinariaValida jornadaOrdinaria = true := by decide

/-- Y lo agota: suma exactamente cuarenta horas. -/
theorem jornada_cuarenta_horas : jornadaOrdinaria.sum = 40 := by decide

/-- Art. 25, literal a: "con períodos de descanso desde treinta minutos hasta
dos horas diarias para el almuerzo, que no estarán incluidos en la jornada de
trabajo". Minutos de almuerzo. -/
def almuerzoValido (minutos : Nat) : Bool := decide (30 ≤ minutos ∧ minutos ≤ 120)

/-- Minutos que una servidora pasa en la institución en un día ordinario. -/
def minutosEnLaInstitucion (minutosDeAlmuerzo : Nat) : Nat := 8 * 60 + minutosDeAlmuerzo

/-- Con un almuerzo válido, un día ordinario ocupa entre ocho horas y media y
diez horas. -/
theorem dia_entre_ocho_y_media_y_diez (m : Nat) (h : almuerzoValido m = true) :
    510 ≤ minutosEnLaInstitucion m ∧ minutosEnLaInstitucion m ≤ 600 := by
  simp only [almuerzoValido, decide_eq_true_eq] at h
  simp only [minutosEnLaInstitucion]
  omega

/-- Art. 25: quienes "ejecuten trabajos peligrosos, realicen sus actividades
en ambientes insalubres o en horarios nocturnos, tendrán derecho a jornadas
especiales de menor duración, sin que su remuneración sea menor a la
generalidad de servidoras o servidores." Remuneración que se paga con la
jornada reducida. -/
def remuneracionConJornadaReducida (pactada general : Centavos) : Centavos :=
  max pactada general

theorem jornada_reducida_no_baja (p g : Centavos) : g ≤ remuneracionConJornadaReducida p g :=
  Nat.le_max_right _ _

/-! ## Artículo innumerado después del Art. 25: teletrabajo -/

/-- `innumerado-tras-25-1` Art. 25, artículo innumerado siguiente: "El tiempo de desconexión
deberá ser de al menos doce horas continuas en un periodo de veinticuatro
horas." Horas continuas sin comunicaciones en el día. -/
def desconexionValida (horasContinuas : Nat) : Bool := decide (12 ≤ horasContinuas)

/-- Una jornada ordinaria de ocho horas, con dos de almuerzo, deja catorce
horas de desconexión. -/
example : desconexionValida (24 - 8 - 2) = true := by decide

/-- `innumerado-tras-25-1` Art. 25, artículo innumerado siguiente: "en ningún caso el empleador
podrá establecer comunicaciones ni formular órdenes u otros requerimientos en
días de descanso, permisos o feriado anual de los trabajadores." -/
def comunicacionPermitida (diaDeDescansoOPermiso : Bool) (horasDesconectadoHoy : Nat) : Bool :=
  !diaDeDescansoOPermiso && desconexionValida horasDesconectadoHoy

/-! ## Art. 114: horas suplementarias y extraordinarias -/

/-- Art. 114: se consideran horas suplementarias las trabajadas fuera de la
jornada "hasta por cuatro horas posteriores a la misma, hasta por un total
máximo de sesenta horas al mes." Horas suplementarias de cada día del mes. -/
def suplementariasDelMesValidas (porDia : List Nat) : Bool :=
  porDia.all (· ≤ 4) && decide (porDia.sum ≤ 60)

/-- Art. 114: extraordinarias son las trabajadas "a partir de las 24h00 hasta
las 06h00 durante los días hábiles; y, durante los días feriados y de
descanso obligatorio; hasta por un total máximo de sesenta horas al mes." -/
def extraordinariasDelMesValidas (horasDelMes : Nat) : Bool := decide (horasDelMes ≤ 60)

/-- En un mes, una servidora no trabaja más de ciento veinte horas fuera de su
jornada ordinaria. -/
theorem tope_mensual (s : List Nat) (e : Nat) (hs : suplementariasDelMesValidas s = true)
    (he : extraordinariasDelMesValidas e = true) : s.sum + e ≤ 120 := by
  simp only [suplementariasDelMesValidas, extraordinariasDelMesValidas, Bool.and_eq_true,
    decide_eq_true_eq] at hs he
  omega

/-- Clase de hora adicional, para su recargo. -/
inductive HoraAdicional where
  | suplementaria
  | extraordinaria
  /-- Sábado, domingo o descanso obligatorio fuera de la jornada de cinco días. -/
  | finDeSemana
  /-- Sábado o domingo que forma parte de la jornada ordinaria de cinco días. -/
  | finDeSemanaEnJornada
  deriving Repr, DecidableEq

/-- Art. 114: las horas suplementarias y extraordinarias "serán pagadas,
respectivamente, con un recargo equivalente al 25 y 60 por ciento". "El
trabajo que se desarrollare en sábados, domingos o días de descanso
obligatorio, será pagado con el 100% de recargo y el trabajo en estos días
forman parte de la jornada ordinaria de trabajo de cinco días semanales será
pagado con un recargo del 25%." -/
def recargo : HoraAdicional → Nat
  | .suplementaria => 25
  | .extraordinaria => 60
  | .finDeSemana => 100
  | .finDeSemanaEnJornada => 25

/-- Art. 114: "Para el cálculo de dichas horas se tomará como base la
remuneración que perciba la servidora o servidor público que corresponda a
la hora de trabajo diurno." Y se exceptúa de estos pagos a quienes ocupen
puestos "comprendidos dentro de la escala remunerativa del nivel jerárquico
superior." Pago de una hora adicional. -/
def pagoHoraAdicional (nivelJerarquicoSuperior : Bool) (valorHora : Centavos)
    (h : HoraAdicional) : Centavos :=
  if nivelJerarquicoSuperior then 0 else valorHora + porcentaje (recargo h) valorHora

/-- Una hora suplementaria del servicio público nunca vale más que la misma
hora en el Código del Trabajo, que recarga el 50 %. -/
theorem suplementaria_le_codigo (n : Bool) (v : Centavos) :
    pagoHoraAdicional n v .suplementaria ≤
      CodigoTrabajo.pagoHoraSuplementaria v .hasta24 := by
  simp only [pagoHoraAdicional, recargo, CodigoTrabajo.pagoHoraSuplementaria,
    CodigoTrabajo.recargoSuplementaria, porcentaje, Centavos]
  split <;> omega

/-- Y una hora de madrugada vale menos que en el Código, que paga el doble. -/
theorem extraordinaria_le_codigo (n : Bool) (v : Centavos) :
    pagoHoraAdicional n v .extraordinaria ≤
      CodigoTrabajo.pagoHoraSuplementaria v .madrugada := by
  simp only [pagoHoraAdicional, recargo, CodigoTrabajo.pagoHoraSuplementaria,
    CodigoTrabajo.recargoSuplementaria, porcentaje, Centavos]
  split <;> omega

/-- El trabajo en fin de semana fuera de la jornada tiene el mismo recargo que
en el Art. 55 del Código. -/
theorem fin_de_semana_igual_codigo : recargo .finDeSemana = CodigoTrabajo.recargoFinDeSemana :=
  rfl

/-- Con una remuneración de US$ 1.200, la hora diurna vale US$ 5; la
suplementaria, US$ 6,25; la extraordinaria, US$ 8. En el Código serían
US$ 7,50 y US$ 10. -/
example : CodigoTrabajo.valorHoraDiurna (usd 1200) = usd 5 := by decide
example : pagoHoraAdicional false (usd 5) .suplementaria = 625 := by decide
example : pagoHoraAdicional false (usd 5) .extraordinaria = usd 8 := by decide
example : CodigoTrabajo.pagoHoraSuplementaria (usd 5) .hasta24 = 750 := by decide

/-- Pago de las horas adicionales del mes. Art. 114: "En caso que una
servidora o servidor sea obligado a laborar sobre los límites establecidos en
este artículo se le reconocerá el pago de las horas adicionales laboradas":
las horas sobre el tope también se pagan. -/
def pagoDelMes (nivelJerarquicoSuperior : Bool) (valorHora : Centavos)
    (horas : List HoraAdicional) : Centavos :=
  (horas.map (pagoHoraAdicional nivelJerarquicoSuperior valorHora)).sum

/-- El nivel jerárquico superior no cobra horas adicionales. -/
theorem jerarquico_superior_sin_pago (v : Centavos) (hs : List HoraAdicional) :
    pagoDelMes true v hs = 0 := by
  induction hs with
  | nil => rfl
  | cons h t ih => simp_all [pagoDelMes, pagoHoraAdicional]

end LeyesEcuador.LOSEP
