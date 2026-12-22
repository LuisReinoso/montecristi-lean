import LeyesEcuador.CodigoCivil.Plazos
import LeyesEcuador.CodigoMonetario.ComfGobierno
import LeyesEcuador.CodigoMonetario.ComfLimitesCredito

/-!
# Conflictos de intereses, auditores, informes y reserva (Código Orgánico Monetario y Financiero, Arts. 7, 8, 17, 24, 32, 36, 49, 53, 57.1, 57.2, 57.3, 62, 71, 72, 77, 84, 85, 93, 119, 139, 157, 186, 221, 237, 342, 351 y 414)

Autor: Daniel Sánchez

Desde qué participación hay conflicto de intereses, con qué parientes, qué no
puede hacer un funcionario hasta un año después de salir, quién audita al Banco
Central, cada cuánto se rinden los informes, desde cuándo rige una resolución y
cuándo deja de ser reservado un informe.

Las participaciones van en puntos básicos (1 % = 100) y los montos en centavos.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Art. 7: conflicto de intereses -/

/-- Art. 7: el conflicto patrimonial se configura "por la titularidad del 1% o
más del capital suscrito y pagado de la entidad regulada o controlada o el
equivalente a mil salarios básicos unificados, el que sea mayor". Umbral en
centavos. -/
def umbralConflicto (capital salarioBasico : Nat) : Nat :=
  max (porcentaje 1 capital) (1000 * salarioBasico)

/-- Qué hace quien tiene títulos de una entidad controlada. -/
inductive DeberPorTitulos where
  | ninguno
  /-- "está obligado a dar a conocer el hecho por escrito a su autoridad
  nominadora" (Art. 7). -/
  | informarPorEscrito
  /-- "deberá desprenderse de los títulos que originen el conflicto de intereses
  de carácter patrimonial" (Art. 7). -/
  | desprenderse
  deriving Repr, DecidableEq

/-- Deber según el valor de los títulos (Art. 7). -/
def deberPorTitulos (capital salarioBasico titulos : Nat) : DeberPorTitulos :=
  if titulos = 0 then .ninguno
  else if titulos < umbralConflicto capital salarioBasico then .informarPorEscrito
  else .desprenderse

/-- En una entidad de capital pequeño manda el umbral de mil salarios: US$ 482.000
con el salario básico de 2026. -/
example : umbralConflicto (usd 10000000) (usd 482) = usd 482000 := by decide

/-- Con capital de US$ 100 millones manda el 1 %. -/
example : umbralConflicto (usd 100000000) (usd 482) = usd 1000000 := by decide

example : deberPorTitulos (usd 100000000) (usd 482) (usd 900000) = .informarPorEscrito := by decide
example : deberPorTitulos (usd 100000000) (usd 482) (usd 1000000) = .desprenderse := by decide

/-- Parentesco dentro de `c` grados de consanguinidad y `a` de afinidad. El
cónyuge o conviviente siempre entra. -/
def dentroDeGrados (c a : Nat) : Parentesco → Bool
  | .conyugeOConviviente => true
  | .consanguinidad g => decide (1 ≤ g) && decide (g ≤ c)
  | .afinidad g => decide (1 ≤ g) && decide (g ≤ a)

/-- Cargo de quien debe decidir un asunto. -/
inductive CargoQueDecide where
  | miembroDeLaJunta
  | superintendente
  deriving Repr, DecidableEq

/-- Art. 7: un miembro de la Junta no puede intervenir ni votar si tienen interés
patrimonial él o "sus parientes hasta el cuarto grado de consanguinidad o
segundo de afinidad". Un superintendente no puede resolver si lo tienen él o
"sus parientes hasta el tercer grado de consanguinidad o segundo de
afinidad". -/
def parienteQueInhabilita : CargoQueDecide → Parentesco → Bool
  | .miembroDeLaJunta => dentroDeGrados 4 2
  | .superintendente => dentroDeGrados 3 2

/-- Quien tiene el interés patrimonial en el asunto. -/
inductive Interesado where
  | elMismo
  | pariente (p : Parentesco)
  /-- "su socio o socios de hecho o de derecho" (Art. 7). -/
  | socio
  | otro
  deriving Repr, DecidableEq

/-- Art. 7: debe abstenerse. "No existe conflicto de intereses cuando se decidan
y voten asuntos con efectos de carácter general." -/
def debeAbstenerse (c : CargoQueDecide) (i : Interesado) (efectosGenerales : Bool) : Bool :=
  !efectosGenerales &&
    (match i with
      | .elMismo | .socio => true
      | .pariente p => parienteQueInhabilita c p
      | .otro => false)

/-- El interés de un primo hermano (cuarto grado) aparta a un miembro de la
Junta y no a un superintendente. -/
example : debeAbstenerse .miembroDeLaJunta (.pariente (.consanguinidad 4)) false = true := by decide
example : debeAbstenerse .superintendente (.pariente (.consanguinidad 4)) false = false := by decide

/-- La regla de los miembros de la Junta es más estricta que la de los
superintendentes. -/
theorem junta_mas_estricta (i : Interesado) (g : Bool)
    (h : debeAbstenerse .superintendente i g = true) :
    debeAbstenerse .miembroDeLaJunta i g = true := by
  cases i with
  | pariente p =>
    cases p with
    | conyugeOConviviente => exact h
    | afinidad g => exact h
    | consanguinidad g =>
      simp only [debeAbstenerse, parienteQueInhabilita, dentroDeGrados, Bool.and_eq_true,
        decide_eq_true_eq] at *
      exact ⟨h.1, h.2.1, by omega⟩
  | _ => exact h

/-- Art. 7: para una entidad "cuya participación sea mayor al 3% del total de
activos del sistema financiero nacional", hay conflicto por el solo parentesco
"dentro del cuarto grado de consanguinidad y segundo de afinidad" con sus
administradores o con quienes tienen propiedad patrimonial con influencia. En
las demás el parentesco se declara bajo juramento (I-1427). -/
def conflictoPorParentesco (participacionEnActivosPb : Nat) (p : Parentesco) : Bool :=
  decide (300 < participacionEnActivosPb) && dentroDeGrados 4 2 p

example : conflictoPorParentesco 300 (.consanguinidad 2) = false := by decide
example : conflictoPorParentesco 301 (.consanguinidad 2) = true := by decide

/-- Los parientes del Art. 7 (cuarto y segundo grado) son los mismos que el
Art. 216 considera vinculados a un administrador. -/
theorem parientes_7_como_216 (p : Parentesco) :
    dentroDeGrados 4 2 p = (parienteCercano p || parienteLejano p) := by
  cases p with
  | conyugeOConviviente => rfl
  | consanguinidad g =>
    apply Bool.eq_iff_iff.mpr
    simp only [dentroDeGrados, parienteCercano, parienteLejano, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]
    omega
  | afinidad g =>
    apply Bool.eq_iff_iff.mpr
    simp only [dentroDeGrados, parienteCercano, parienteLejano, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    omega

/-- Art. 53: el cónyuge, el conviviente o "el pariente dentro del cuarto grado de
consanguinidad o segundo de afinidad de un miembro de la Junta de Política y
Regulación Monetaria no podrá ser designado Gerente General". -/
def parienteImpideGerenciaBCE (p : Parentesco) : Bool := dentroDeGrados 4 2 p

/-- El sobrino (tercer grado) de un miembro de la Junta no puede ser Gerente
General; el primo segundo (sexto grado) sí. -/
example : parienteImpideGerenciaBCE (.consanguinidad 3) = true := by decide
example : parienteImpideGerenciaBCE (.consanguinidad 6) = false := by decide

/-! ## Art. 8: límites a los funcionarios -/

/-- Art. 8: los miembros y funcionarios de nivel jerárquico superior están
impedidos de ejercer cargos de dirección en las entidades controladas "hasta
después de un año de terminadas las funciones". El año corre de fecha a fecha
(Código Civil, Art. 33). Los trabajadores "sujetos al Código del Trabajo" no
tienen esta prohibición. -/
def puedeDirigirEntidadControlada (sujetoAlCodigoDelTrabajo : Bool)
    (finFunciones hoy : CodigoCivil.Fecha) : Bool :=
  sujetoAlCodigoDelTrabajo || CodigoCivil.derechoNacidoOExpirado (CodigoCivil.finPlazoAnios finFunciones 1) hoy

example : puedeDirigirEntidadControlada false ⟨2026, 3, 10⟩ ⟨2027, 3, 10⟩ = false := by decide
example : puedeDirigirEntidadControlada false ⟨2026, 3, 10⟩ ⟨2027, 3, 11⟩ = true := by decide

/-- Art. 8: los servidores, "con excepción de aquellos que estén sometidos al
Código del Trabajo, no podrán otorgar garantías ni contratar créditos con las
entidades del sistema financiero nacional, salvo que cuenten con la
autorización expresa de su máxima autoridad". -/
def puedeContratarCredito (sujetoAlCodigoDelTrabajo autorizado : Bool) : Bool :=
  sujetoAlCodigoDelTrabajo || autorizado

/-! ## Arts. 57.1, 57.2, 57.3 y 84: auditores y delegados -/

/-- Art. 57.1: el auditor externo se designa por un período que "tendrá una
duración no menor a tres (3) años". -/
def periodoAuditorExternoValido (anios : Nat) : Bool := decide (3 ≤ anios)

/-- Art. 57.2: el Comité de Auditoría "Estará integrado por tres miembros, uno
(1) de los cuales, será uno de los miembros de la Junta de Política y Regulación
Financiera y Monetaria, quien lo presidirá". -/
def comiteAuditoriaValido (deLaJunta otros : Nat) : Bool := deLaJunta == 1 && otros == 2

/-- Art. 57.2: la remuneración de los miembros del comité "no será menor a la
prevista para la escala de nivel jerárquico superior cinco". El valor de esa
escala es un dato. -/
def remuneracionComiteValida (escalaNJS5 remuneracion : Nat) : Bool :=
  decide (escalaNJS5 ≤ remuneracion)

/-- Art. 57.3: el Director de Auditoría Bancaria necesita "experiencia
profesional de no menos de diez (10) años en el ámbito de auditoría". -/
def experienciaDirectorAuditoriaSuficiente (anios : Nat) : Bool := decide (10 ≤ anios)

/-- Art. 57.3: se designa "por un período de cinco (5) años, que podrá ser
renovado por una sola vez". Años máximos en el cargo. -/
def aniosMaximosDirectorAuditoria : Nat := 5 * 2

/-- El Director de Auditoría puede quedarse más tiempo que el Gerente General al
que reporta. -/
theorem auditor_dura_mas_que_gerente : aniosMaximosGerenteBCE < aniosMaximosDirectorAuditoria := by
  decide

/-- Art. 84, numeral 3: los delegados al directorio de la COSEDE necesitan
"Experiencia profesional en áreas relacionadas por lo menos cinco años". -/
def experienciaDelegadoCOSEDESuficiente (anios : Nat) : Bool := decide (5 ≤ anios)

/-- Es la misma experiencia que el Art. 88 pide al Gerente General. -/
theorem delegado_como_gerente_cosede (a : Nat) :
    experienciaDelegadoCOSEDESuficiente a = experienciaGerenteCOSEDESuficiente a := rfl

/-! ## Informes y reuniones periódicos -/

/-- Actos que el código manda repetir cada cierto tiempo. -/
inductive ActoPeriodico where
  /-- Art. 8: se publica "el saldo de los créditos que mantengan vigentes, con
  periodicidad trimestral". -/
  | saldoDeCreditos
  /-- Art. 22: la Junta "se reunirá de manera ordinaria cada mes". -/
  | sesionDeLaJunta
  /-- Art. 33: el balance en cuatro sistemas se publica "con una periodicidad
  mensual". -/
  | balancePorSistemas
  /-- Art. 36, numeral 7: "Elaborar un informe técnico anual respecto al nivel de
  la sostenibilidad de las reservas internacionales". -/
  | informeDeReservas
  /-- Art. 49, numeral 5: el Gerente General informa a la Junta "con una
  periodicidad anual o cuando sea requerido, los resultados de la gestión". -/
  | gestionDelGerente
  /-- Art. 57.1: los estados financieros "serán auditados, al menos una vez al
  año". -/
  | auditoriaExternaBCE
  /-- Art. 85, numeral 4: el directorio de la COSEDE debe "Informar semestralmente
  o a pedido de la Junta de Política y Regulación Monetaria y Financiera sobre
  sus actividades". -/
  | actividadesCOSEDE
  /-- Art. 86: el directorio "se reunirá de manera ordinaria cada dos meses". -/
  | sesionCOSEDE
  /-- Art. 119: el Banco Central "deberá presentar al menos semestralmente a la
  Junta de Política y Regulación Monetaria un informe de la liquidez de la
  economía del país". -/
  | informeDeLiquidez
  /-- Art. 139: los rendimientos de las inversiones del IESS "serán transferidos
  mensualmente a dicha institución". -/
  | rendimientosDelIESS
  /-- Art. 157: las entidades "deberán entregar semestralmente a la
  superintendencia competente, un reporte" de reclamos. -/
  | reporteDeReclamos
  /-- Art. 342: las cuentas del Fondo de Liquidez "estarán sujetas a la
  verificación anual de una auditoría externa". -/
  | auditoriaFondoDeLiquidez
  /-- Art. 221: los estados financieros se publican "al menos una vez año al
  cierre de cada ejercicio al 31 de diciembre". -/
  | publicacionDeEstadosFinancieros
  /-- Art. 237: la calificación de riesgo "será efectuada al 31 de diciembre de
  cada año". -/
  | calificacionDeRiesgo
  /-- Art. 237: la calificación "será revisada al menos trimestralmente para las
  entidades de los sectores financieros público, privado y popular y solidario
  segmento 1". -/
  | revisionDeLaCalificacion
  /-- Art. 351: el Fondo de Seguros Privados "estará sujeto a la verificación
  anual de una auditoría externa". -/
  | auditoriaFondoDeSegurosPrivados
  /-- Art. 414, numeral 1: el representante legal de una entidad privada debe
  "Informar al directorio, al menos mensualmente" de las operaciones con una misma
  persona o grupo "que sean superiores al 2% del patrimonio técnico de la
  entidad". -/
  | informeDeConcentracion
  deriving Repr, DecidableEq

/-- Meses que pueden pasar como máximo entre dos actos seguidos. -/
def mesesEntreActos : ActoPeriodico → Nat
  | .sesionDeLaJunta | .balancePorSistemas | .rendimientosDelIESS | .informeDeConcentracion => 1
  | .sesionCOSEDE => 2
  | .saldoDeCreditos | .revisionDeLaCalificacion => 3
  | .actividadesCOSEDE | .informeDeLiquidez | .reporteDeReclamos => 6
  | .informeDeReservas | .gestionDelGerente | .auditoriaExternaBCE | .auditoriaFondoDeLiquidez => 12
  | .publicacionDeEstadosFinancieros | .calificacionDeRiesgo | .auditoriaFondoDeSegurosPrivados => 12

/-- El acto está al día. -/
def alDia (a : ActoPeriodico) (mesesDesdeElUltimo : Nat) : Bool :=
  decide (mesesDesdeElUltimo ≤ mesesEntreActos a)

/-- Todas las periodicidades dividen al año: en doce meses caben actos
completos. -/
theorem periodicidad_divide_al_anio (a : ActoPeriodico) : 12 % mesesEntreActos a = 0 := by
  cases a <;> rfl

/-! ## Arts. 17, 32, 62 y 186: informes anuales con fecha -/

/-- Informes que se rinden contando desde el cierre del año. -/
inductive InformeAnual where
  /-- Art. 17, numeral 5: la Junta lo presenta "durante el primer trimestre de
  cada año". -/
  | rendicionDeLaJunta
  /-- Art. 62, numeral 32: la Superintendencia de Bancos lo remite "durante el
  primer trimestre de cada año respecto al ejercicio económico anterior". -/
  | rendicionDeLaSuperintendencia
  /-- Art. 32: "Dentro de los cuatro meses posteriores al cierre de su ejercicio
  fiscal, el Banco Central del Ecuador publicará" el informe sobre el estado de
  la economía. -/
  | estadoDeLaEconomia
  deriving Repr, DecidableEq

/-- Último mes del año en que se puede rendir. -/
def ultimoMesParaInformar : InformeAnual → Nat
  | .rendicionDeLaJunta | .rendicionDeLaSuperintendencia => 3
  | .estadoDeLaEconomia => 4

def informeAnualATiempo (i : InformeAnual) (mes : Nat) : Bool :=
  decide (mes ≤ ultimoMesParaInformar i)

/-- El informe sobre la economía puede llegar en abril; la rendición de cuentas
no. -/
example : informeAnualATiempo .estadoDeLaEconomia 4 = true ∧
    informeAnualATiempo .rendicionDeLaJunta 4 = false := by decide

/-- Art. 186: las subsidiarias en el exterior presentan sus documentos
"anualmente dentro de los noventa días de finalizado el ejercicio económico o
cuando lo solicite la superintendencia". Si no lo hacen, la Superintendencia
puede revocar la autorización. -/
def informeDeSubsidiariaATiempo (diasDesdeElCierre : Nat) : Bool := decide (diasDesdeElCierre ≤ 90)

/-! ## Arts. 24 y 71: desde cuándo rige un acto -/

/-- Art. 24: las resoluciones de la Junta "empezarán a regir desde la fecha de su
publicación en el Registro Oficial, salvo aquellas respecto de las cuales la
propia Junta, en razón de la materia, disponga que rijan desde la fecha de su
expedición". -/
def inicioDeVigencia (expedicion publicacion : CodigoCivil.Fecha) (desdeLaExpedicion : Bool) :
    CodigoCivil.Fecha :=
  if desdeLaExpedicion then expedicion else publicacion

/-- Art. 24: las que rigen desde su expedición se publican en el sitio web "en el
término máximo de dos días desde su expedición, excepto aquellas calificadas
como reservadas". Días hábiles. -/
def publicacionWebEnRegla (desdeLaExpedicion reservada : Bool) (diasHabiles : Nat) : Bool :=
  !desdeLaExpedicion || reservada || decide (diasHabiles ≤ 2)

/-- Art. 24: "Únicamente cuando las decisiones impliquen el uso de recursos
fiscales, afecten financiamiento pre existente otorgado al ente rector de las
finanzas públicas o impliquen la necesidad de garantía soberana" se necesita el
dictamen favorable de ese ente. -/
def necesitaDictamenDeFinanzas (usaRecursosFiscales afectaFinanciamiento garantiaSoberana : Bool) :
    Bool :=
  usaRecursosFiscales || afectaFinanciamiento || garantiaSoberana

/-- Una resolución vale si no necesita dictamen o si lo tiene. -/
def resolucionConDictamen (usa afecta garantia dictamenFavorable : Bool) : Bool :=
  !necesitaDictamenDeFinanzas usa afecta garantia || dictamenFavorable

example : resolucionConDictamen false false false false = true := by decide
example : resolucionConDictamen false false true false = false := by decide

/-- Art. 71: los actos de control de la Superintendencia de Bancos "empezarán a
regir desde la fecha de su notificación". -/
def actoDeControlRige (notificacion : Option CodigoCivil.Fecha) (hoy : CodigoCivil.Fecha) : Bool :=
  match notificacion with
  | none => false
  | some f => decide (f.ordinal ≤ hoy.ordinal)

/-! ## Arts. 72, 77 y 93: fin de la reserva -/

/-- Institución que emitió el informe reservado. -/
inductive EmisorDeInforme where
  | superintendencia
  | cosede
  deriving Repr, DecidableEq

/-- Arts. 72 y 77: los informes de las dos superintendencias "perderán su
condición de reservados después de un (1) año desde la fecha de la resolución que
dispone la liquidación". Art. 93: los de la COSEDE, "después de ciento ochenta
días desde la fecha de la resolución que dispone la liquidación de una entidad"
(I-1430). Fecha de la resolución, día de hoy. -/
def informeReservado (e : EmisorDeInforme) (liquidacion hoy : CodigoCivil.Fecha) : Bool :=
  match e with
  | .superintendencia => CodigoCivil.actoEnPlazo (CodigoCivil.finPlazoAnios liquidacion 1) hoy
  | .cosede => decide (hoy.ordinal ≤ liquidacion.ordinal + 180)

/-- Diez meses después de la liquidación, el informe de la COSEDE ya es público y
el de la superintendencia sigue reservado. -/
example : informeReservado .cosede ⟨2026, 1, 15⟩ ⟨2026, 11, 15⟩ = false ∧
    informeReservado .superintendencia ⟨2026, 1, 15⟩ ⟨2026, 11, 15⟩ = true := by decide

/-- Arts. 72 y 77: iniciada una investigación en una entidad, los informes de
auditoría "no tendrán el carácter de reservados ni gozarán de sigilo bancario
ante la Asamblea Nacional, Fiscalía General del Estado y Contraloría General del
Estado". -/
def oponibleReserva (reservado investigacion pideAsambleaFiscaliaOContraloria : Bool) : Bool :=
  reservado && !(investigacion && pideAsambleaFiscaliaOContraloria)

example : oponibleReserva true true true = false := by decide
example : oponibleReserva true true false = true := by decide

end LeyesEcuador.CodigoMonetario
