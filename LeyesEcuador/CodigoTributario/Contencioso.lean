import LeyesEcuador.CodigoTributario.PlazosTributarios
import LeyesEcuador.COGEP.COGEPAccionesTributarias

/-!
# Plazos del procedimiento contencioso que siguen en el Código (Código Tributario, Arts. 279, 286 a 288, 295, 301, 302 y 308)

Autor: Daniel Sánchez

El COGEP derogó en 2015 la mayor parte del procedimiento contencioso del Libro
III (Arts. 229 a 278) y la reforma del R.O.-9S. 392 (19-X-2026) derogó los
Arts. 280 a 285. Quedan en el Código plazos sueltos: la remisión de las
excepciones y de la tercería al tribunal, los traslados y términos de prueba de
diez días (hoy desplazados por los del COGEP, I-427), la remisión de los conflictos de competencia, la queja ante el
tribunal y los sesenta días para reembolsar el pago indebido.

La reforma de 2026 cambió el nombre "Tribunal Distrital de lo Fiscal" (y
"Tribunales Distritales Fiscales") por el de Tribunal Distrital de lo
Contencioso Tributario; el consolidado conserva el nombre anterior, que aquí se
cita tal como está.
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Arts. 279 y 286: remisión al tribunal -/

/-- Art. 279: "el funcionario ejecutor remitirá al Tribunal Distrital de lo
Fiscal, dentro del plazo de cinco días, copia del proceso coactivo, de los
documentos anexos y de las excepciones con sus observaciones." -/
def diasParaRemitirExcepciones : Nat := 5

/-- Art. 286: "el ejecutor suspenderá el procedimiento de ejecución y, dentro
de las 48 horas siguientes, remitirá el proceso al Tribunal Distrital de lo
Fiscal". -/
def horasParaRemitirTerceria : Nat := 48

/-- Art. 301: "remitirán a las salas de lo contencioso tributario de corte
provincial, dentro de las 48 horas de contradicha, las actuaciones atinentes".
-/
def horasParaRemitirConflicto : Nat := 48

/-- La tercería y el conflicto de competencia se remiten en el mismo número de
horas. -/
theorem misma_urgencia : horasParaRemitirTerceria = horasParaRemitirConflicto := rfl

/-! ## Arts. 287, 288 y 295: traslados y prueba

El Art. 222A manda sustanciar estas acciones según el COGEP, cuyo Art. 322 las cuenta entre las
acciones especiales, de procedimiento sumario. Los plazos de diez días siguen en el texto, pero se
aplican los del COGEP (I-427). -/

/-- Art. 287: "correrá traslado de la demanda al coactivado, para que la
conteste, en el plazo de diez días." -/
def diasParaContestarTerceria : Nat := 10

/-- Art. 288: "se concederá a las partes término probatorio por el plazo de
diez días, vencido el cual y actuadas las diligencias solicitadas, la sala
respectiva pronunciará sentencia". -/
def diasDePruebaEnTerceria : Nat := 10

/-- Art. 295: "La demanda se citará a quienes ejerzan la representación legal
de las respectivas administraciones tributarias, concediéndoles el plazo de
diez días para que la contesten." -/
def diasParaContestarConsignacion : Nat := 10

/-- Término para contestar la tercería excluyente: el del procedimiento sumario del COGEP (Arts. 322,
numeral 3, y 333, numeral 3; I-427). -/
def terminoParaContestarTerceria (coactivadoEsDelSectorPublico : Bool) : Nat :=
  COGEP.terminoParaContestar COGEP.AccionTributaria.especial.procedimiento
    (if coactivadoEsDelSectorPublico then .sectorPublico else .general)

/-- Término de las administraciones tributarias para contestar la consignación especial: el del
sector público en el procedimiento sumario (COGEP, Arts. 322, numeral 8, y 333, numeral 3; I-427). -/
def terminoParaContestarConsignacion : Nat :=
  COGEP.terminoParaContestar COGEP.AccionTributaria.especial.procedimiento .sectorPublico

/-- El COGEP da más tiempo que el texto del Código: quince días al coactivado y treinta a las
administraciones, en lugar de diez. -/
theorem cogep_da_mas_tiempo :
    terminoParaContestarTerceria false = 15 ∧ terminoParaContestarConsignacion = 30 ∧
      diasParaContestarTerceria < terminoParaContestarTerceria false ∧
      diasParaContestarConsignacion < terminoParaContestarConsignacion := by decide

/-- La prueba ya no tiene un término propio: se practica en la audiencia única, a más tardar treinta
días después de la contestación (COGEP, Art. 333, numeral 4). -/
def limiteAudienciaDeTerceria (feriados : List Fecha) (contestacion : Fecha) : Fecha :=
  vencimientoEnDias feriados contestacion 30

/-- Si el coactivado contesta el último día, la audiencia llega a más tardar a los cuarenta y cinco
días hábiles del traslado. -/
theorem terceria_en_cuarenta_y_cinco_dias (fer : List Fecha) (t : Fecha) :
    limiteAudienciaDeTerceria fer
        (vencimientoEnDias fer t (terminoParaContestarTerceria false)) =
      vencimientoEnDias fer t 45 :=
  plazos_seguidos fer t 15 30

/-! ## Art. 302: queja ante el tribunal -/

/-- Art. 302: "la queja se presentará ante el Presidente de este organismo,
quien oirá al funcionario respectivo por el plazo de cinco días. Vencido éste
dictará resolución sobre la queja, en el plazo de cinco días". Último día para
resolver la queja, contado desde que se corre traslado al funcionario. -/
def limiteQuejaAnteElTribunal (feriados : List Fecha) (traslado : Fecha) : Fecha :=
  vencimientoEnDias feriados (vencimientoEnDias feriados traslado 5) 5

/-- La queja ante el tribunal se resuelve en diez días hábiles desde el
traslado. -/
theorem queja_tribunal_en_diez (fer : List Fecha) (t : Fecha) :
    limiteQuejaAnteElTribunal fer t = vencimientoEnDias fer t 10 :=
  plazos_seguidos fer t 5 5

/-! ## Art. 308: reembolso del pago indebido -/

/-- Art. 308: "El término para el reembolso, en ningún caso, será mayor de
sesenta días contados desde la fecha en que el acto administrativo o sentencia
se encuentren ejecutoriados." -/
def diasMaximosParaReembolsar : Nat := 60

/-- El reembolso hecho el día `pago` está a tiempo. -/
def reembolsoATiempo (feriados : List Fecha) (ejecutoria pago : Fecha) : Bool :=
  pago.noDespues (vencimientoEnDias feriados ejecutoria diasMaximosParaReembolsar)

/-- Plazo que fija el reglamento del administrador del tributo: nunca más de
sesenta días. -/
def plazoDeReembolso (reglamentado : Nat) : Nat := min reglamentado diasMaximosParaReembolsar

theorem reembolso_hasta_sesenta (r : Nat) : plazoDeReembolso r ≤ 60 := Nat.min_le_right _ _

set_option maxRecDepth 4000

/-- Una sentencia ejecutoriada el lunes 5 de octubre de 2026 obliga a
reembolsar a más tardar el lunes 28 de diciembre (sesenta días hábiles, sin
feriados). -/
example : reembolsoATiempo [] ⟨2026, 10, 5⟩ ⟨2026, 12, 28⟩ = true := by decide

example : reembolsoATiempo [] ⟨2026, 10, 5⟩ ⟨2026, 12, 29⟩ = false := by decide

end LeyesEcuador.CodigoTributario
