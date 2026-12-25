import LeyesEcuador.CodigoTrabajo.Salarios
import LeyesEcuador.CodigoTrabajo.Vacaciones

/-!
# Pago, goce y acumulación de las vacaciones (Código del Trabajo, Arts. 71 a 76)

Autor: Daniel Sánchez

`Vacaciones.lean` calcula cuántos días corresponden (Art. 69). Aquí se calcula
cuánto se paga, cuándo se avisa, quién puede negarlas y hasta cuándo se
acumulan. El dinero va en centavos y el año tiene 365 días (I-02).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 71: liquidación para pago de vacaciones -/

/-- Art. 71, inciso 1: "La liquidación para el pago de vacaciones se hará en
forma general y única, computando la veinticuatroava parte de lo percibido por
el trabajador durante un año completo de trabajo, tomando en cuenta lo pagado
al trabajador por horas ordinarias, suplementarias y extraordinarias de labor
y toda otra retribución accesoria que haya tenido el carácter de normal en la
empresa en el mismo período, como lo dispone el artículo 95 de este Código."

`percibido` es la remuneración del Art. 95 de un año completo. -/
def pagoDeVacaciones (percibidoEnElAnio : Centavos) : Centavos :=
  percibidoEnElAnio / 24

/-- Lo percibido en el año, con el criterio del Art. 95. -/
def pagoDeVacacionesDe (anual : Retribuciones) : Centavos :=
  pagoDeVacaciones (remuneracionArt95 anual)

/-- Art. 71, inciso 2: "Si el trabajador fuere separado o saliere del trabajo
sin haber gozado de vacaciones, percibirá por tal concepto la parte
proporcional al tiempo de servicios." El primer dato es la remuneración de un año
completo, no lo recibido hasta la salida: quien trabajó seis meses a US$ 482 entra
con 12 * 482. Si solo se tiene lo recibido en el período, su veinticuatroava parte ya
es la parte proporcional. -/
def pagoDeVacacionesProporcional (remuneracionDeUnAnioCompleto : Centavos) (diasDeServicio : Nat) :
    Centavos :=
  remuneracionDeUnAnioCompleto * diasDeServicio / (24 * 365)

/-- Un año completo de servicio da el pago completo. -/
theorem proporcional_anio_completo (p : Centavos) :
    pagoDeVacacionesProporcional p 365 = pagoDeVacaciones p := by
  simp only [pagoDeVacacionesProporcional, pagoDeVacaciones, Centavos]
  omega

/-- El pago proporcional nunca pasa del pago de un año completo. -/
theorem proporcional_le_completo (p : Centavos) {dias : Nat} (h : dias ≤ 365) :
    pagoDeVacacionesProporcional p dias ≤ pagoDeVacaciones p := by
  simp only [pagoDeVacacionesProporcional, pagoDeVacaciones, Centavos]
  calc p * dias / (24 * 365) ≤ p * 365 / (24 * 365) :=
        Nat.div_le_div_right (Nat.mul_le_mul_left p h)
    _ = p / 24 := Nat.mul_div_mul_right p 24 (by decide)

/-- Quien cobra lo mismo todos los meses recibe, por vacaciones, medio mes de
sueldo: quince días de treinta. -/
theorem vacaciones_medio_mes (mensual : Centavos) :
    pagoDeVacaciones (12 * mensual) = mensual / 2 := by
  simp only [pagoDeVacaciones, Centavos]
  omega

/-- El décimo tercero no cuenta en lo que se percibe para vacaciones (Art. 112
y Art. 95). -/
theorem vacaciones_sin_decimo_tercero (anual : Retribuciones) (x : Centavos) :
    pagoDeVacacionesDe { anual with decimoTercera := x } = pagoDeVacacionesDe anual :=
  rfl

/-- Con US$ 482,00 al mes todo el año, las vacaciones valen US$ 241,00. -/
example : pagoDeVacaciones (12 * usd 482) = usd 241 := by decide

/-! ## Art. 72: vacaciones irrenunciables -/

/-- Art. 72: "Las vacaciones anuales constituyen un derecho irrenunciable que
no puede ser compensado con su valor en dinero." El Código permite el dinero
en dos casos: los días adicionales por antigüedad (Art. 69) y las vacaciones
no gozadas cuando termina la relación (Arts. 71, 74 y 76). Ver I-90. -/
def compensableEnDinero (terminaLaRelacion esExcedentePorAntiguedad : Bool) : Bool :=
  terminaLaRelacion || esExcedentePorAntiguedad

/-- Art. 72: "Ningún contrato de trabajo podrá terminar sin que el trabajador
con derecho a vacaciones las haya gozado, salvo lo dispuesto en el artículo 74
de este Código." -/
def contratoPuedeTerminarSinPendientes (gozoLasVacaciones aplicaElArt74 : Bool) : Bool :=
  gozoLasVacaciones || aplicaElArt74

/-- Los quince días base no se compensan mientras la relación continúa. -/
theorem base_no_compensable_en_vigencia :
    compensableEnDinero false false = false := by decide

example : compensableEnDinero false true = true := by decide
example : compensableEnDinero true false = true := by decide

/-! ## Art. 73: fijación del período vacacional -/

/-- Art. 73: "No habiendo contrato escrito o tal señalamiento, el empleador
hará conocer al trabajador, con tres meses de anticipación, el período en que
le concederá la vacación." -/
def avisoDeVacacionesOportuno (mesesDeAnticipacion : Nat) : Bool :=
  3 ≤ mesesDeAnticipacion

example : avisoDeVacacionesOportuno 3 = true := by decide
example : avisoDeVacacionesOportuno 2 = false := by decide

/-! ## Art. 74: postergación de la vacación por el empleador -/

/-- Art. 74, inciso 1: "Cuando se trate de labores técnicas o de confianza
para las que sea difícil reemplazar al trabajador por corto tiempo, el
empleador podrá negar la vacación en un año, para acumularla necesariamente a
la del año siguiente." -/
def puedeNegarLaVacacion (laborTecnicaODeConfianza dificilReemplazar : Bool) : Bool :=
  laborTecnicaODeConfianza && dificilReemplazar

/-- Art. 74, inciso 2: "En este caso, si el trabajador no llegare a gozar de
las vacaciones por salir del servicio, tendrá derecho a las remuneraciones
correspondientes a las no gozadas, con el ciento por ciento de recargo." -/
def pagoDeVacacionesPostergadas (remuneracionDeLasNoGozadas : Centavos) : Centavos :=
  remuneracionDeLasNoGozadas + porcentaje 100 remuneracionDeLasNoGozadas

/-- El pago con el cien por ciento de recargo es el doble. -/
theorem postergadas_doble (r : Centavos) :
    pagoDeVacacionesPostergadas r = 2 * r := by
  simp only [pagoDeVacacionesPostergadas, porcentaje, Centavos]
  have : r * 100 / 100 = r := Nat.mul_div_cancel _ (by decide)
  omega

/-! ## Art. 75: acumulación de vacaciones -/

/-- Art. 75: "El trabajador podrá no hacer uso de las vacaciones hasta por tres
años consecutivos, a fin de acumularlas en el cuarto año." -/
def acumulacionValida (aniosSinUsarlas : Nat) : Bool := aniosSinUsarlas ≤ 3

example : acumulacionValida 3 = true := by decide
example : acumulacionValida 4 = false := by decide

/-! ## Art. 76: compensación por vacaciones -/

/-- Art. 76: "Si el trabajador no hubiere gozado de las vacaciones tendrá
derecho al equivalente de las remuneraciones que correspondan al tiempo de las
no gozadas, sin recargo. La liquidación se efectuará en la forma prevista en
el artículo 71 de este Código."

`percibidoPorAnio` es lo percibido en cada año cuyas vacaciones no se
gozaron. -/
def compensacionPorNoGozadas (percibidoPorAnio : List Centavos) : Centavos :=
  (percibidoPorAnio.map pagoDeVacaciones).sum

/-- Una sola vacación no gozada se paga con la fórmula del Art. 71. -/
theorem una_no_gozada (p : Centavos) :
    compensacionPorNoGozadas [p] = pagoDeVacaciones p := by
  simp [compensacionPorNoGozadas]

/-- La compensación del Art. 76 es sin recargo; la del Art. 74 la duplica. -/
theorem art74_duplica_art76 (p : Centavos) :
    pagoDeVacacionesPostergadas (compensacionPorNoGozadas [p]) =
      2 * compensacionPorNoGozadas [p] :=
  postergadas_doble _

example : compensacionPorNoGozadas [12 * usd 482, 12 * usd 482] = usd 482 := by decide

end LeyesEcuador.CodigoTrabajo
