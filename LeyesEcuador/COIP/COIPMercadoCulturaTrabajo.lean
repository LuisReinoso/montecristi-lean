import LeyesEcuador.COIP.COIPDrogasInformatica

/-!
# Falsificación informática, consumidores, cultura, trabajo y seguridad social (COIP, Arts. 234.1 a 244)

Autor: Daniel Sánchez

El cierre de los delitos informáticos (con su agravante del Art. 234.2), los delitos contra los
consumidores, contra el patrimonio cultural y contra el derecho al trabajo y la seguridad social,
incluida la contravención por no afiliar al trabajador. Los plazos de la seguridad social se
cuentan en días, y el término de cuarenta y ocho horas en horas.
-/

namespace LeyesEcuador.COIP

open Acuerdos

/-- Art. 234.1, numeral 1: la falsificación informática "será sancionada con pena privativa de
libertad de tres a cinco años."

Art. 234.1, numeral 2: quien use el documento falso "será sancionado con la misma pena." -/
def falsificacionInformatica : Rango := rangoAnios 3 5

/-- Art. 234.2: "La práctica de los hechos que se describen en los artículos 232, 234 y 234.1 será
sancionada con pena agravada en un tercio de su pena máxima si logra perturbar de forma grave o
duradera a un sistema informático que apoye una actividad destinada a asegurar funciones sociales
críticas". -/
def delitoInformaticoAgravado (r : Rango) : Nat := penaReincidencia r

/-- Un acceso no consentido que perturba un sistema crítico: cinco años más un tercio. -/
example : delitoInformaticoAgravado accesoNoConsentido = 2433 := by decide

/-- La agravante del Art. 234.2 lleva el ataque a sistemas de servicio público (Art. 232) por
encima de su propio máximo. -/
theorem agravante_informatica_supera (s : Bool) :
    (ataqueSistemas s).max < delitoInformaticoAgravado (ataqueSistemas s) := by
  cases s <;> decide

/-- Art. 235: el engaño al comprador "será sancionada con pena privativa de libertad de seis meses
a un año."

Art. 235: la persona jurídica, "multa de diez a quince salarios básicos unificados del trabajador
en general." -/
def enganioComprador : Rango := ⟨meses 6, anios 1⟩

def multaEnganioPersonaJuridica : Rango := multaSBU 10 15

/-- Art. 236: quien administre casinos o casas de apuestas "será sancionada con pena privativa de
libertad de uno a tres años."

Art. 236: si simula que lo hace sin fines de lucro, "será sancionada con pena privativa de
libertad de tres a cinco años." -/
def juegosAzar (simulaSinLucro : Bool) : Rango :=
  if simulaSinLucro then rangoAnios 3 5 else rangoAnios 1 3

/-- Art. 237: la destrucción de bienes del patrimonio cultural "será sancionada con pena privativa
de libertad de uno a tres años."

Art. 237: "Cuando no sea posible la reconstrucción o restauración del bien objeto de la infracción,
se aplicará el máximo de la pena privativa de libertad." -/
def destruccionPatrimonio (irreparable : Bool) : Rango :=
  if irreparable then ⟨anios 3, anios 3⟩ else rangoAnios 1 3

/-- Art. 238: el tráfico de bienes del patrimonio cultural "será sancionada con pena privativa de
libertad de cinco a siete años."

Art. 238: sobre bienes arqueológicos, "se impondrá la pena privativa de libertad de siete a diez
años." -/
def traficoPatrimonio (arqueologico : Bool) : Rango :=
  if arqueologico then rangoAnios 7 10 else rangoAnios 5 7

/-- Art. 239: la falsificación de bienes del patrimonio cultural "será sancionada con pena privativa
de libertad de seis meses a dos años." -/
def falsificacionPatrimonio : Rango := ⟨meses 6, anios 2⟩

/-- Art. 240: la sustracción de bienes del patrimonio cultural "será sancionada con pena privativa de
libertad de tres a cinco años."

Art. 240: "La persona que sustraiga estos bienes, empleando fuerza en las cosas será sancionada con
pena privativa de libertad de cinco a siete años."

Art. 240: "Si se comete con violencia o amenaza en contra de los custodios, guardadores, tenedores
o persona alguna, será sancionada con pena privativa de libertad de siete a diez años." -/
def sustraccionPatrimonio : Fin 3 → Rango
  | 0 => rangoAnios 3 5
  | 1 => rangoAnios 5 7
  | 2 => rangoAnios 7 10

/-- Sustraer patrimonio cultural pesa un escalón más que el hurto o el robo de cualquier otro bien
(Arts. 189 y 196). -/
theorem patrimonio_mas_que_robo :
    (hurto false).max < (sustraccionPatrimonio 0).min ∧
    ModalidadRobo.fuerzaEnLasCosas.pena.max = (sustraccionPatrimonio 1).min ∧
    ModalidadRobo.fuerzaEnLasPersonasOArmas.pena.max = (sustraccionPatrimonio 2).min := by decide

/-- Art. 241: quien impida o limite el derecho a la huelga "será sancionada con pena privativa de
libertad de dos a seis meses."

Art. 241: "Si la conducta descrita se realiza con fuerza, violencia o intimidación, la pena será de
seis meses a un año." -/
def impedimentoHuelga (violencia : Bool) : Rango :=
  if violencia then ⟨meses 6, anios 1⟩ else rangoMeses 2 6

/-- Art. 242: quien retenga aportes y "no los deposite en el Instituto Ecuatoriano de Seguridad
Social dentro del plazo máximo de noventa días, contados a partir de la fecha de la respectiva
retención, será sancionada con pena privativa de libertad de uno a tres años." -/
def retencionAportes : Rango := rangoAnios 1 3

/-- Hay delito si pasan más de noventa días desde la retención sin depositar (I-508). Depositar
después de los noventa días no borra el delito. -/
def retencionAportesPunible (diasDesdeLaRetencion : Nat) (depositadoDentroDelPlazo : Bool) : Bool :=
  !depositadoDentroDelPlazo && decide (90 < diasDesdeLaRetencion)

example : retencionAportesPunible 90 false = false ∧ retencionAportesPunible 91 false = true := by
  decide

/-- Art. 243: la persona jurídica que no afilie a sus trabajadores es sancionada "con multa de tres
a cinco salarios básicos unificados del trabajador en general, por cada empleado no afiliado,
siempre que estas no abonen el valor respectivo dentro del término de cuarenta y ocho horas
después de haber sido notificado." La multa total, en porcentaje de un salario básico. -/
def multaFaltaAfiliacionPersonaJuridica (empleadosNoAfiliados : Nat) : Rango :=
  ⟨300 * empleadosNoAfiliados, 500 * empleadosNoAfiliados⟩

/-- Cuatro trabajadores sin afiliar, con el salario de 2026: de US$ 5.784 a US$ 9.640. -/
example : (salarioBasico 2026).map (multaSBU.enCentavos (multaFaltaAfiliacionPersonaJuridica 4)) =
    some ⟨usd 5784, usd 9640⟩ := by decide

/-- Art. 244: el empleador que no afilie a sus trabajadores "dentro de treinta días, contados a
partir del primer día de labores, será sancionado con pena privativa de libertad de tres a siete
días."

Art. 244: "Las penas previstas se impondrán siempre que la persona no abone el valor respectivo,
dentro del término de cuarenta y ocho horas después de haber sido notificada." -/
def faltaAfiliacion : Rango := ⟨3, 7⟩

/-- La contravención exige las dos cosas: más de treinta días sin afiliar y más de cuarenta y ocho
horas sin pagar desde la notificación (I-508). Afiliar después de los treinta días no evita la
sanción; solo la evita pagar dentro de las cuarenta y ocho horas. -/
def faltaAfiliacionPunible (diasDesdeElPrimerDia horasDesdeLaNotificacion : Nat)
    (afiliadoDentroDelPlazo pagado : Bool) : Bool :=
  !afiliadoDentroDelPlazo && decide (30 < diasDesdeElPrimerDia) && !pagado && decide (48 < horasDesdeLaNotificacion)

/-- Si paga dentro de las cuarenta y ocho horas, no hay pena aunque no haya afiliado a tiempo. -/
theorem pagar_a_tiempo_evita_la_pena (d h : Nat) (hh : h ≤ 48) :
    faltaAfiliacionPunible d h false false = false := by
  simp [faltaAfiliacionPunible]
  omega

/-- Tres a siete días no es un rango de la tabla del Art. 70 (I-506). -/
theorem falta_afiliacion_sin_multa_de_tabla : escalaDe faltaAfiliacion = none := by decide

def mercadoCulturaTrabajo : List Rango :=
  [falsificacionInformatica, enganioComprador, juegosAzar false, juegosAzar true,
    destruccionPatrimonio false, traficoPatrimonio false, traficoPatrimonio true,
    falsificacionPatrimonio, sustraccionPatrimonio 0, sustraccionPatrimonio 1,
    sustraccionPatrimonio 2, impedimentoHuelga false, impedimentoHuelga true, retencionAportes]

/-- Todos los rangos de los Arts. 234.1 a 244 están bien formados y caben en el Art. 59. -/
theorem mercado_cultura_trabajo_validos :
    rangosValidos (faltaAfiliacion :: mercadoCulturaTrabajo) = true := by decide

/-- Todos, salvo la contravención del Art. 244, tienen numeral en el Art. 70. -/
theorem mercado_cultura_trabajo_con_multa : rangosConMulta mercadoCulturaTrabajo = true := by
  decide

end LeyesEcuador.COIP
