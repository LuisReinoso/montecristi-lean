import LeyesEcuador.Constitucion.FinanzasPublicas
import LeyesEcuador.Coplafip.CoplafipRecursos

/-!
# Aprobación, vigencia y compromisos del presupuesto (COPLAFIP, Arts. 106 a 112 y 115 a 117)

Autor: Daniel Sánchez

Cuándo se envía la proforma tras una reelección, qué presupuesto rige mientras
se aprueba el nuevo, qué no puede aprobar una entidad que está fuera del
Presupuesto General y cuándo se puede comprometer y dar de baja una obligación.
-/

namespace LeyesEcuador.Coplafip

open Constitucion

/-! ## Arts. 106 y 107: envío y prórroga -/

/-- Art. 106: "En caso de reelección presidencial, el Presidente reelecto enviará la proforma 30
días después de proclamados los resultados de la segunda vuelta." Los treinta días son un plazo
máximo (I-1708). -/
def proformaDeReelectoEnPlazo (diasDesdeLaProclamacion : Nat) : Bool :=
  decide (diasDesdeLaProclamacion ≤ 30)

/-- El reelecto tiene la tercera parte del plazo que el Art. 295 de la Constitución da a quien
empieza su gestión. -/
theorem reelecto_tiene_menos_plazo : 30 * 3 = diasParaPresentarPrimerAnio := rfl

/-- Art. 106: "Cada entidad y organismo que no forma parte del Presupuesto General del Estado
deberá aprobar su presupuesto hasta el último día del año previo al cual se expida." Art. 106: "En los gobiernos autónomos
descentralizados, los plazos de aprobación de presupuesto del año en que se posesiona su máxima
autoridad serán los mismos que establece la Constitución para el Presupuesto General del Estado".
Ese año el GAD aprueba dentro del mismo año; los días del Art. 295 de la Constitución se comprueban
aparte (`diasParaPresentarPrimerAnio`, `diasMaximosTramite`). -/
def aprobacionPropiaEnPlazo (gadEnAnioDePosesion : Bool)
    (anioDeAprobacion anioDelPresupuesto : Nat) : Bool :=
  decide (anioDeAprobacion < anioDelPresupuesto) ||
    (gadEnAnioDePosesion && anioDeAprobacion == anioDelPresupuesto)

example : aprobacionPropiaEnPlazo false 2027 2027 = false ∧
    aprobacionPropiaEnPlazo true 2027 2027 = true := by decide

/-- Momento cuyo presupuesto codificado se prorroga. -/
inductive CodificadoQueRige where
  /-- 31 de diciembre del año anterior. -/
  | finDelAnioAnterior
  /-- 1 de enero del año anterior. -/
  | inicioDelAnioAnterior
  deriving Repr, DecidableEq

inductive SectorProrrogado where
  | gobiernoAutonomo
  | sistemaDeEducacion
  | educacionSuperior
  | restoDelPresupuesto
  deriving Repr, DecidableEq

/-- Art. 107: en el año de posesión "regirá el presupuesto codificado al 31 de diciembre del año
anterior a excepción de los Gobiernos Autónomos Descentralizados y del Sistema Nacional de
Educación y del Sistema de Educación Superior, que aplicarán el presupuesto codificado al 1 de
enero del año anterior." -/
def presupuestoProrrogado : SectorProrrogado → CodificadoQueRige
  | .restoDelPresupuesto => .finDelAnioAnterior
  | _ => .inicioDelAnioAnterior

/-- El Art. 107 en los GAD, con la excepción de un solo año: la transitoria tercera de la ley del
R.O.-6S. 229 (23-II-2026) no aplica este artículo en 2027 a los obligados a la regla de asignación
mínima, que empiezan con el codificado al 31 de diciembre de 2026. -/
def presupuestoInicialDelGAD (obligadoALaRegla : Bool) (anio : Nat) : CodificadoQueRige :=
  if obligadoALaRegla && anio == 2027 then .finDelAnioAnterior
  else presupuestoProrrogado .gobiernoAutonomo

/-- Fuera de 2027 rige la regla general del Art. 107. -/
theorem excepcion_solo_en_2027 (o : Bool) {a : Nat} (h : a ≠ 2027) :
    presupuestoInicialDelGAD o a = .inicioDelAnioAnterior := by
  simp [presupuestoInicialDelGAD, presupuestoProrrogado, h]

example : presupuestoInicialDelGAD true 2027 = .finDelAnioAnterior ∧
    presupuestoInicialDelGAD false 2027 = .inicioDelAnioAnterior := by decide

/-- Monto prorrogado, dados los dos codificados. -/
def montoProrrogado (s : SectorProrrogado) (codificadoInicio codificadoFin : Nat) : Nat :=
  match presupuestoProrrogado s with
  | .finDelAnioAnterior => codificadoFin
  | .inicioDelAnioAnterior => codificadoInicio

/-- La excepción protege a la educación de los recortes hechos durante el año: si el codificado
bajó, el monto prorrogado es mayor que con la regla general. -/
theorem educacion_no_arrastra_recortes (i f : Nat) (h : f ≤ i) :
    montoProrrogado .restoDelPresupuesto i f ≤ montoProrrogado .sistemaDeEducacion i f := h

/-- También funciona al revés: un aumento hecho durante el año no se prorroga. -/
example : montoProrrogado .educacionSuperior 1000 1200 = 1000 := by decide

/-! ## Arts. 108 a 112: vigencia, universalidad y consistencia -/

/-- Art. 108: "Todo flujo de recurso público deberá estar contemplado obligatoriamente en el
Presupuesto General del Estado o en los Presupuestos de los Gobiernos Autónomos
Descentralizados, Empresas Públicas, Banca Pública y Seguridad Social." -/
def flujoPresupuestado (enPresupuestoGeneral enPresupuestoPropio : Bool) : Bool :=
  enPresupuestoGeneral || enPresupuestoPropio

/-- Art. 109: los presupuestos "serán obligatorios a partir del 1 de enero de cada año, con
excepción del año en el cual se posesiona el Presidente de la República." -/
def rigeDesdeElPrimeroDeEnero (anioDePosesion : Bool) : Bool := !anioDePosesion

/-- Art. 110: "El ejercicio presupuestario o año fiscal se inicia el primer día de enero y concluye
el 31 de diciembre de cada año." Año fiscal de una fecha. -/
def ejercicioFiscal (anio _mes _dia : Nat) : Nat := anio

/-- El 31 de diciembre y el 1 de enero siguiente son ejercicios distintos. -/
example : ejercicioFiscal 2026 12 31 ≠ ejercicioFiscal 2027 1 1 := by decide

/-- Art. 111: las entidades fuera del Presupuesto General "no podrán aprobar presupuestos que
impliquen": "Transferencias de recursos desde el Presupuesto General del Estado que no hayan
estado previamente consideradas en dicho presupuesto", ni "Supuestos diferentes de los que se
utilizan para la formulación del Presupuesto General del Estado; y, costos e inversiones
incompatibles con dicho presupuesto". -/
def presupuestoConsistente (transferenciaEsperada transferenciaPrevista : Nat)
    (mismosSupuestos costosCompatibles : Bool) : Bool :=
  decide (transferenciaEsperada ≤ transferenciaPrevista) && mismosSupuestos && costosCompatibles

/-- Un municipio no puede presupuestar más transferencias que las previstas. -/
example : presupuestoConsistente 101 100 true true = false := by decide

/-- Art. 112: los presupuestos aprobados "serán enviados con fines informativos al ente rector de
las finanzas públicas en el plazo de 30 días posteriores a su aprobación." -/
def envioDelPresupuestoEnPlazo (diasDesdeLaAprobacion : Nat) : Bool :=
  decide (diasDesdeLaAprobacion ≤ 30)

/-- Art. 112: "Las Empresas Públicas Nacionales y la Banca Pública, tendrán además, la misma
obligación respecto a la Asamblea Nacional." -/
def enviaTambienALaAsamblea (empresaPublicaNacional bancaPublica : Bool) : Bool :=
  empresaPublicaNacional || bancaPublica

/-! ## Arts. 115 a 117: certificación, compromiso y obligación -/

/-- Art. 115: "Ninguna entidad u organismo público podrán contraer compromisos, celebrar contratos,
ni autorizar o contraer obligaciones, sin la emisión de la respectiva certificación
presupuestaria."
Art. 116: "En ningún caso se adquirirán compromisos para una finalidad distinta a la prevista en
el respectivo presupuesto." -/
def compromisoValido (certificacion mismaFinalidad : Bool) : Bool := certificacion && mismaFinalidad

theorem sin_certificacion_no_hay_compromiso (f : Bool) : compromisoValido false f = false := rfl

/-- Art. 116: "El compromiso subsistirá hasta que las obras se realicen, los bienes se entreguen o
los servicios se presten. En tanto no sea exigible la obligación para adquisiciones nacionales e
internacionales, se podrá anular total o parcialmente el compromiso." -/
def compromisoAnulable (obligacionExigible : Bool) : Bool := !obligacionExigible

/-- Art. 117: la obligación se genera cuando por excepción "deban realizarse pagos sin
contraprestación", y cuando "se reciban de terceros obras, bienes o servicios adquiridos por
autoridad competente, mediante acto administrativo válido, haya habido o no compromiso
previo." -/
def generaObligacion (pagoSinContraprestacion recibidoConActoValido : Bool)
    (_compromisoPrevio : Bool) : Bool :=
  pagoSinContraprestacion || recibidoConActoValido

/-- La falta de compromiso previo no libra al Estado de pagar lo que recibió. -/
theorem recibido_se_debe (p c : Bool) : generaObligacion p true c = true := by
  cases p <;> rfl

/-- Art. 117: las obligaciones "que tengan una antigüedad igual o superior a cinco años podrán ser
dadas de baja mediante informe favorable de la máxima autoridad de cada entidad", "siempre que
no existan soportes que justifiquen o permitan comprobar la regularidad de su registro o cuando
no se mantenga reclamación o litigio pendiente." Las dos últimas condiciones son alternativas
(I-1709). -/
def puedeDarseDeBaja (aniosDeAntiguedad : Nat) (informeFavorable haySoportes hayLitigio : Bool) :
    Bool :=
  decide (5 ≤ aniosDeAntiguedad) && informeFavorable && (!haySoportes || !hayLitigio)

/-- Lo que tiene soportes y está en litigio no se da de baja nunca. -/
theorem con_soporte_y_litigio_no_se_da_de_baja (a : Nat) (i : Bool) :
    puedeDarseDeBaja a i true true = false := by simp [puedeDarseDeBaja]

example : puedeDarseDeBaja 5 true false false = true := by decide
example : puedeDarseDeBaja 4 true false false = false := by decide

/-- Art. 117: "en cualquier momento se podrá incluir en la contabilidad pública a requerimiento de
parte interesada, cualquier obligación, que hubiese sido previamente retirada", "cuando esta se
hubiere justificado y comprobado." Darla de baja no la extingue. -/
def puedeReincluirse (_aniosDesdeLaBaja : Nat) (justificadaYComprobada : Bool) : Bool :=
  justificadaYComprobada

end LeyesEcuador.Coplafip
