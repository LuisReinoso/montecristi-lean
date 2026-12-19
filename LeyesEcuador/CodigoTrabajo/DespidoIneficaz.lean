import LeyesEcuador.CodigoTrabajo.Maternidad
import LeyesEcuador.Constitucion.Trabajo

/-!
# Despido ineficaz (Código del Trabajo, Arts. 187 y 195.1 a 195.3)

Autor: Daniel Sánchez

Qué despidos son ineficaces (embarazo, lactancia, dirigentes sindicales,
licencia sin remuneración para el cuidado de los hijos), en qué plazo se
reclama y qué se paga. Aquí se prueba que el Código no protege menos que el
Art. 332 de la Constitución.

Un año tiene 365 días (I-02) y el recargo del 10 % se redondea hacia abajo
(I-01). El Art. 195.3 manda además indemnizar "de conformidad a lo estipulado
en la Ley Orgánica de Discapacidades" el despido injustificado de una persona
con discapacidad. Esa ley se derogó en 2025: la remisión se lee hacia el Art. 56
de la Ley Orgánica de las Personas con Discapacidad, en `LopdInclusionLaboral.lean` (I-1617).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Arts. 187 y 195.1: quién está protegido -/

/-- La situación de la persona despedida. -/
structure SituacionDelDespedido where
  /-- En estado de embarazo. -/
  embarazada : Bool
  /-- Despido asociado a su condición de gestación o maternidad. -/
  asociadoALaGestacionOMaternidad : Bool
  /-- En período de lactancia (Art. 153, inciso tercero). -/
  enLactancia : Bool
  /-- Dirigente sindical con la garantía vigente (Art. 187). -/
  dirigenteSindicalProtegido : Bool
  /-- Despedido por haber usado la licencia sin remuneración del Art. 152.1. -/
  porUsarLicenciaSinRemuneracion : Bool
  deriving Repr, DecidableEq

/-- Art. 195.1: "Se considerará ineficaz el despido intempestivo de personas
trabajadoras en estado de embarazo o asociado a su condición de gestación o
maternidad, en razón del principio de inamovilidad que les ampara."

Art. 187: "El despido intempestivo de la trabajadora o el trabajador miembro
de la directiva de la organización de trabajadores será considerado
ineficaz."

Art. 153: "La o el juzgador dispondrá el reintegro inmediato al trabajo de la
mujer despedida en estado de embarazo o en periodo de lactancia."

Art. 152.1: "Si luego del uso de la licencia sin remuneración a la que se
acoja el padre o la madre fuesen despedidos por este hecho, se considerará
despido ineficaz."

El modelo cuenta la lactancia entre las situaciones protegidas (I-118). -/
def despidoIneficaz (s : SituacionDelDespedido) : Bool :=
  s.embarazada || s.asociadoALaGestacionOMaternidad || s.enLactancia ||
    s.dirigenteSindicalProtegido || s.porUsarLicenciaSinRemuneracion

/-- El Art. 195.1 y el Art. 153 no protegen menos que el Art. 332 de la
Constitución, que prohíbe el despido de la mujer trabajadora asociado a su
condición de gestación y maternidad: todo despido que la Constitución
prohíbe es ineficaz en el Código. -/
theorem art195_1_conforme_art332 (s : SituacionDelDespedido)
    (h : despidoPorGestacionOMaternidadProhibido s.asociadoALaGestacionOMaternidad = true) :
    despidoIneficaz s = true := by
  simp only [despidoPorGestacionOMaternidadProhibido] at h
  simp [despidoIneficaz, h]

/-- Una trabajadora embarazada despedida intempestivamente siempre tiene un
despido ineficaz, sea cual sea su otra situación. -/
theorem embarazada_despido_ineficaz (s : SituacionDelDespedido)
    (h : s.embarazada = true) : despidoIneficaz s = true := by
  simp [despidoIneficaz, h]

/-- Un despido ineficaz no lo es solo de las mujeres: el dirigente sindical
tiene la misma protección. -/
theorem dirigente_despido_ineficaz (s : SituacionDelDespedido)
    (h : s.dirigenteSindicalProtegido = true) : despidoIneficaz s = true := by
  simp [despidoIneficaz, h]

/-- Art. 187: "Esta garantía se extenderá durante el tiempo en que el
dirigente ejerza sus funciones y un año más y protegerá, por igual, a los
dirigentes de las organizaciones constituidas por trabajadores de una misma
empresa, como a los de las constituidas por trabajadores de diferentes
empresas, siempre que en este último caso el empleador sea notificado, por
medio del inspector del trabajo, de la elección del dirigente, que trabaje
bajo su dependencia." -/
def garantiaSindicalVigente (enFunciones : Bool) (diasDesdeElCese : Nat)
    (organizacionDeVariasEmpresas empleadorNotificado : Bool) : Bool :=
  (enFunciones || decide (diasDesdeElCese ≤ 365)) &&
    (!organizacionDeVariasEmpresas || empleadorNotificado)

/-- Si la organización es de varias empresas y el empleador no fue notificado,
no hay garantía. -/
theorem sin_notificacion_no_hay_garantia (f : Bool) (d : Nat) :
    garantiaSindicalVigente f d true false = false := by
  simp [garantiaSindicalVigente]

/-- Un año después de dejar el cargo la garantía todavía rige; un día más
tarde, no. -/
example : garantiaSindicalVigente false 365 false false = true := by decide

example : garantiaSindicalVigente false 366 false false = false := by decide

/-! ## Art. 195.2: plazo para reclamar -/

/-- Art. 195.2: "Una vez producido el despido, la persona trabajadora afectada
deberá deducir su acción ante la Jueza o el Juez del Trabajo de la
jurisdicción correspondiente al lugar donde este se produjo, en el plazo
máximo de treinta días." -/
def accionDeIneficaciaEnPlazo (diasDesdeElDespido : Nat) : Bool :=
  decide (diasDesdeElDespido ≤ 30)

/-- Treinta días valen; treinta y uno, no. -/
example : accionDeIneficaciaEnPlazo 30 = true := by decide

example : accionDeIneficaciaEnPlazo 31 = false := by decide

/-! ## Art. 195.3: efectos -/

/-- Art. 195.3: "Declarada la ineficacia, se entenderá que la relación laboral
no se ha interrumpido por el hecho que la ha motivado y se ordenará el pago
de las remuneraciones pendientes con el diez por ciento (10%) de recargo." -/
def remuneracionesPendientesConRecargo (pendientes : Centavos) : Centavos :=
  pendientes + porcentaje 10 pendientes

/-- Art. 195.3: "Cuando la persona trabajadora despedida decida, a pesar de la
declaratoria de ineficacia del despido, no continuar la relación de trabajo,
recibirá la indemnización equivalente al valor de un año de la remuneración
que venía percibiendo, además de la general que corresponda por despido
intempestivo." La general es la del Art. 188. -/
def indemnizacionPorNoContinuar (remuneracionMensual : Centavos) (diasDeServicio : Nat) :
    Centavos :=
  12 * remuneracionMensual + indemnizacionDespido remuneracionMensual diasDeServicio

/-- Lo que se paga al declararse la ineficacia: las remuneraciones pendientes
con recargo, y la indemnización por no continuar si la persona decide no
volver. -/
def pagoPorIneficacia (remuneracionMensual : Centavos) (diasDeServicio : Nat)
    (pendientes : Centavos) (decideNoContinuar : Bool) : Centavos :=
  remuneracionesPendientesConRecargo pendientes +
    (if decideNoContinuar then
      indemnizacionPorNoContinuar remuneracionMensual diasDeServicio else 0)

/-- El recargo nunca baja lo que se debe. -/
theorem recargo_no_baja (p : Centavos) : p ≤ remuneracionesPendientesConRecargo p := by
  simp only [remuneracionesPendientesConRecargo, Centavos]
  omega

/-- Quien decide no continuar recibe al menos quince meses de remuneración:
doce de este artículo y tres, como mínimo, del Art. 188. -/
theorem no_continuar_al_menos_quince_meses (r : Centavos) (dias : Nat) :
    15 * r ≤ indemnizacionPorNoContinuar r dias := by
  have h := indemnizacion_minima r dias
  simp only [indemnizacionPorNoContinuar, Centavos] at *
  omega

/-- Quien vuelve a su puesto no recibe la indemnización. -/
theorem volver_no_cobra_indemnizacion (r : Centavos) (dias : Nat) (p : Centavos) :
    pagoPorIneficacia r dias p false = remuneracionesPendientesConRecargo p := by
  simp [pagoPorIneficacia]

/-- Art. 195.3: "En cualquier caso de despido por discriminación, sea por
afectar al trabajador debido a su condición de adulto mayor u orientación
sexual, entre otros casos, fuera de los previstos para la ineficacia del
despido, el trabajador tendrá derecho a la indemnización adicional a que se
refiere este artículo, sin que le sea aplicable el derecho al reintegro." La
indemnización es la misma que la de quien decide no continuar. -/
def indemnizacionPorDiscriminacion (remuneracionMensual : Centavos) (diasDeServicio : Nat) :
    Centavos :=
  indemnizacionPorNoContinuar remuneracionMensual diasDeServicio

/-- Con una remuneración de US$ 482 y cuatro años de servicio (cuatro meses de
indemnización del Art. 188), quien decide no continuar recibe doce meses más
cuatro: US$ 7.712. -/
example : indemnizacionPorNoContinuar (usd 482) (4 * 365) = usd 7712 := by decide

/-- Con US$ 3.000 de remuneraciones pendientes, el recargo del 10 % da US$
3.300. -/
example : remuneracionesPendientesConRecargo (usd 3000) = usd 3300 := by decide

end LeyesEcuador.CodigoTrabajo
