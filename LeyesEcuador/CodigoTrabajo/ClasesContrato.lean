import LeyesEcuador.Basico
import LeyesEcuador.CodigoTrabajo.Terminacion

/-!
# Clases de contrato y contrato escrito (Código del Trabajo, Arts. 11, 12, 14, 16.1, 17, 19, 20, 21, 40 y el artículo innumerado del teletrabajo)

Autor: Daniel Sánchez

Qué contratos están a salvo de la terminación libre, cuándo un contrato debe
constar por escrito y qué pasa si no consta, cuántos días puede durar un
contrato eventual u ocasional y cuántas horas de desconexión debe respetar el
teletrabajo.

Las lecturas que el texto no fija son I-66 a I-71 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

/-- Un año tiene 365 días (I-02). -/
def diasDelAnio : Nat := 365

/-! ## Art. 11: clases de contrato -/

/-- Art. 11: "Por tiempo indefinido, de temporada, eventual y ocasional;" y
"Por obra cierta, por obra o servicio determinado dentro del giro del negocio,
por tarea y a destajo; y,". Se añade el aprendizaje, que los Arts. 14 y 19
nombran aparte. El Art. 11 no lo lista. -/
inductive ClaseContrato where
  | indefinido
  | temporada
  | eventual
  | ocasional
  | obraCierta
  | obraOServicioDeterminado
  | tarea
  | destajo
  | aprendizaje
  deriving Repr, DecidableEq

/-! ## Art. 12: contratos expreso y tácito -/

/-- Cómo se celebró el contrato. -/
inductive FormaDeContrato where
  | escrito
  | verbal
  | tacito
  deriving Repr, DecidableEq

/-- Art. 12: "El contrato es expreso cuando el empleador y el trabajador
acuerden las condiciones, sea de palabra o reduciéndolas a escrito." Y: "A
falta de estipulación expresa, se considera tácito toda relación de trabajo
entre empleador y trabajador." -/
def formaDeContrato (acuerdoEscrito acuerdoVerbal : Bool) : FormaDeContrato :=
  if acuerdoEscrito then .escrito else if acuerdoVerbal then .verbal else .tacito

/-- Es expreso el escrito y el verbal. -/
def esExpreso (f : FormaDeContrato) : Bool := f != .tacito

/-- Una relación de trabajo sin acuerdo alguno es tácita, nunca inexistente. -/
theorem sin_acuerdo_es_tacito : formaDeContrato false false = .tacito := rfl

/-- Un contrato tácito no es expreso; el escrito y el verbal sí. -/
theorem tacito_no_es_expreso : esExpreso .tacito = false := rfl

theorem escrito_y_verbal_son_expresos :
    esExpreso .escrito = true ∧ esExpreso .verbal = true := ⟨rfl, rfl⟩

/-! ## Art. 14: contrato tipo y excepciones -/

/-- Art. 14: "El contrato individual de trabajo a tiempo indefinido es la
modalidad típica de la contratación laboral estable o permanente, su extinción
se producirá únicamente por las causas y los procedimientos establecidos en
este Código." Y se exceptúan "Los contratos por obra cierta, que no sean
habituales en la actividad de la empresa o empleador;", "Los contratos
eventuales, ocasionales y de temporada;", "Los de aprendizaje; y," y "Los
demás que determine la ley."

El contrato por obra o servicio determinado entra por el literal d): el
Art. 16.1 dice que "una vez concluida la labor o actividad para la cual fue
contratado el trabajador, terminará la relación de trabajo" (I-66). -/
def exceptuadoDeEstabilidad (c : ClaseContrato) (habitualEnLaEmpresa : Bool) : Bool :=
  match c with
  | .obraCierta => !habitualEnLaEmpresa
  | .eventual | .ocasional | .temporada | .aprendizaje => true
  | .obraOServicioDeterminado => true
  | _ => false

/-- El contrato indefinido nunca está exceptuado: se extingue solo por las
causas del Código. -/
theorem indefinido_estable (h : Bool) : exceptuadoDeEstabilidad .indefinido h = false := rfl

/-- Una obra cierta habitual no está exceptuada. -/
theorem obra_cierta_habitual_estable :
    exceptuadoDeEstabilidad .obraCierta true = false := rfl

/-- El contrato por obra o servicio determinado termina con la labor, aunque
sea del giro del negocio (I-66). -/
theorem obra_o_servicio_exceptuado (h : Bool) :
    exceptuadoDeEstabilidad .obraOServicioDeterminado h = true := rfl

/-- El contrato por tarea no está exceptuado: el Art. 16 lo define por la
cantidad de obra de cada jornada, no por un término de la relación. -/
theorem tarea_estable (h : Bool) : exceptuadoDeEstabilidad .tarea h = false := rfl

/-! ## Art. 16.1: obra o servicio determinado dentro del giro del negocio -/

/-- Art. 16.1: "Para la ejecución de nuevas obras o servicios, el empleador
tendrá la obligación de contratar nuevamente a los trabajadores que hayan
prestado sus servicios en la ejecución de obras o servicios anteriores bajo
este tipo de contrato, hasta por el número de puestos de trabajo que requiera
la nueva obra o servicio". Los llamados nunca superan ni los puestos ni los
trabajadores anteriores. -/
def aRecontratar (puestosNuevaObra trabajadoresAnteriores : Nat) : Nat :=
  min puestosNuevaObra trabajadoresAnteriores

theorem aRecontratar_le_puestos (p t : Nat) : aRecontratar p t ≤ p := Nat.min_le_left p t

theorem aRecontratar_le_anteriores (p t : Nat) : aRecontratar p t ≤ t := Nat.min_le_right p t

/-- Art. 16.1: "Si conforme lo establecido en el inciso anterior, el trabajador
no es llamado para prestar sus servicios, a pesar de que operativamente se lo
necesite y existan puestos de trabajo disponibles en la nueva obra, se
configurará el despido intempestivo y tendrá derecho a percibir las
indemnizaciones previstas en este Código." Y: "En los casos que el trabajador
no acuda al llamado efectuado por el empleador, la obligación de contratarlo
para la ejecución de nuevas obras quedará sin efecto." -/
def despidoPorNoLlamar (necesitado hayPuesto llamado rechazoElLlamado : Bool) : Bool :=
  necesitado && hayPuesto && !llamado && !rechazoElLlamado

/-- Quien fue llamado no sufre despido por esta causa. -/
theorem llamado_no_es_despido (n p r : Bool) : despidoPorNoLlamar n p true r = false := by
  simp [despidoPorNoLlamar]

/-- Quien no acude al llamado pierde la obligación de recontratarlo. -/
theorem rechazo_extingue_obligacion (n p l : Bool) : despidoPorNoLlamar n p l true = false := by
  simp [despidoPorNoLlamar]

/-- Art. 16.1: al terminar la obra "siendo procedente el pago de la
bonificación por desahucio conforme lo establecido en el artículo 185". Es la
bonificación del Art. 185 ya formalizada. -/
def bonificacionFinDeObra (remuneracion : Centavos) (diasServicio : Nat) : Centavos :=
  bonificacionDesahucio remuneracion diasServicio

/-! ## Art. 17: contratos eventuales, ocasionales y de temporada -/

/-- Art. 17: "no podrá tener una duración mayor de ciento ochenta días
continuos o discontinuos dentro de un lapso de trescientos sesenta y cinco
días." Recibe los días acumulados dentro del lapso. -/
def eventualPorDemandaValido (diasEnElLapso : Nat) : Bool := diasEnElLapso ≤ 180

/-- Art. 17: "Si la circunstancia o requerimiento de los servicios del
trabajador se repite por más de dos períodos anuales, el contrato se
convertirá en contrato de temporada." -/
def seConvierteEnTemporada (periodosAnuales : Nat) : Bool := 2 < periodosAnuales

/-- Art. 17: contratos ocasionales, "cuya duración no excederá de treinta días
en un año". -/
def ocasionalValido (diasEnElAnio : Nat) : Bool := diasEnElAnio ≤ 30

/-- Art. 17: "El sueldo o salario que se pague en los contratos eventuales,
tendrá un incremento del 35% del valor hora del salario básico del sector al
que corresponda el trabajador." El mismo incremento rige para los ocasionales.
Se lee literalmente: se suma el 35 % del valor hora del salario básico, no del
pactado (I-67). -/
def incrementoHora (valorHoraSalarioBasico : Centavos) : Centavos :=
  porcentaje 35 valorHoraSalarioBasico

/-- Valor hora de un contrato eventual u ocasional. Art. 152.1: los contratos eventuales para
reemplazar a quien usa la licencia sin remuneración "estarán exentos del pago del 35% previsto en
el segundo inciso del artículo 17 del Código del Trabajo". -/
def valorHoraEventual (pactadoPorHora valorHoraSalarioBasico : Centavos)
    (reemplazaLicenciaDelArt152_1 : Bool) : Centavos :=
  if reemplazaLicenciaDelArt152_1 then pactadoPorHora
  else pactadoPorHora + incrementoHora valorHoraSalarioBasico

example : valorHoraEventual (usd 3) (usd 3) true = usd 3 := by decide
example : valorHoraEventual (usd 3) (usd 3) false = 405 := by decide

/-- El incremento nunca baja la remuneración pactada. -/
theorem eventual_no_baja (p b : Centavos) (r : Bool) : p ≤ valorHoraEventual p b r := by
  cases r <;> simp [valorHoraEventual, Centavos]

/-- Un contrato eventual por reemplazo debe precisar: "las exigencias
circunstanciales que motivan la contratación, el nombre o nombres de los
reemplazados y el plazo de duración de la misma." -/
structure EventualPorReemplazo where
  exigenciaPrecisada : Bool
  nombresDeReemplazados : Bool
  plazoDeDuracion : Bool
  deriving Repr

def eventualPorReemplazoCompleto (c : EventualPorReemplazo) : Bool :=
  c.exigenciaPrecisada && c.nombresDeReemplazados && c.plazoDeDuracion

example : eventualPorDemandaValido 180 = true := by decide
example : eventualPorDemandaValido 181 = false := by decide
example : seConvierteEnTemporada 3 = true := by decide
example : seConvierteEnTemporada 2 = false := by decide
example : incrementoHora (usd 3) = 105 := by decide

/-! ## Art. 19: contrato escrito obligatorio -/

/-- Lo que el Art. 19 necesita saber de un contrato. -/
structure DatosDeContrato where
  clase : ClaseContrato
  /-- a) Trabajos "que requieran conocimientos técnicos o de un arte, o de una
  profesión determinada". -/
  requiereConocimientoTecnico : Bool := false
  /-- Valor de la mano de obra de un contrato de obra cierta. -/
  manoDeObra : Centavos := 0
  duracionDias : Nat := 0
  tienePeriodoDePrueba : Bool := false
  /-- e) "Los por grupo o por equipo". -/
  porGrupoOEquipo : Bool := false
  /-- Edad de la persona trabajadora. -/
  edad : Nat := 30
  /-- i) "los demás que se determine en la ley". -/
  loExigeOtraLey : Bool := false
  deriving Repr

/-- Adolescente que ha cumplido quince años: de quince a diecisiete años.
El Código no fija el tope; se toma la mayoría de edad civil (I-68). -/
def adolescenteDeQuince (edad : Nat) : Bool := 15 ≤ edad && edad < 18

/-- Art. 19: "Se celebrarán por escrito los siguientes contratos:" los de los
literales a) a i). La mano de obra de la obra cierta excede "de cinco salarios
básicos unificados de trabajador en general"; los de tarea o destajo, "que
tengan más de un año de duración". -/
def debeSerEscrito (c : DatosDeContrato) (salarioBasico : Centavos) : Bool :=
  c.requiereConocimientoTecnico
  || (c.clase == .obraCierta && 5 * salarioBasico < c.manoDeObra)
  || ((c.clase == .tarea || c.clase == .destajo) && diasDelAnio < c.duracionDias)
  || c.tienePeriodoDePrueba
  || c.porGrupoOEquipo
  || c.clase == .eventual || c.clase == .ocasional || c.clase == .temporada
  || c.clase == .aprendizaje
  || adolescenteDeQuince c.edad
  || c.loExigeOtraLey

/-- Todo contrato con período de prueba debe ser escrito. -/
theorem prueba_exige_escrito (c : DatosDeContrato) (s : Centavos)
    (h : c.tienePeriodoDePrueba = true) : debeSerEscrito c s = true := by
  simp [debeSerEscrito, h]

/-- Los eventuales, ocasionales y de temporada deben ser escritos. -/
theorem temporales_escritos (c : DatosDeContrato) (s : Centavos)
    (h : c.clase = .eventual ∨ c.clase = .ocasional ∨ c.clase = .temporada) :
    debeSerEscrito c s = true := by
  rcases h with h | h | h <;> simp [debeSerEscrito, h]

/-- Todo contrato con un adolescente de quince años o más debe ser escrito,
incluidos los de aprendizaje. -/
theorem adolescente_escrito (c : DatosDeContrato) (s : Centavos)
    (h : adolescenteDeQuince c.edad = true) : debeSerEscrito c s = true := by
  simp [debeSerEscrito, h]

/-- Un contrato indefinido sin nada de lo anterior puede ser verbal. -/
example : debeSerEscrito { clase := .indefinido } (usd 482) = false := by decide

/-- Una obra cierta con mano de obra de cinco salarios básicos justos puede
ser verbal; un centavo más y debe ser escrita. -/
example : debeSerEscrito { clase := .obraCierta, manoDeObra := 5 * usd 482 } (usd 482) = false := by
  decide

example : debeSerEscrito { clase := .obraCierta, manoDeObra := 5 * usd 482 + 1 } (usd 482) = true := by
  decide

/-- Un contrato a destajo de 365 días puede ser verbal; de 366, escrito. -/
example : debeSerEscrito { clase := .destajo, duracionDias := 365 } (usd 482) = false := by
  decide

example : debeSerEscrito { clase := .destajo, duracionDias := 366 } (usd 482) = true := by
  decide

/-! ## Art. 20: el contrato del adolescente -/

/-- Art. 20: "En caso de no haberse celebrado contrato escrito, el adolescente
podrá probar la relación laboral por cualquier medio, inclusive con el
juramento deferido." -/
def puedeProbarPorCualquierMedio (edad : Nat) (hayContratoEscrito : Bool) : Bool :=
  adolescenteDeQuince edad && !hayContratoEscrito

/-- Art. 20: "Siempre que una persona se beneficie del trabajo de un
adolescente, se presume, para todos los efectos legales, la existencia de una
relación laboral." -/
def relacionLaboralPresumida (seBeneficiaDelTrabajoDeAdolescente : Bool) : Bool :=
  seBeneficiaDelTrabajoDeAdolescente

example : puedeProbarPorCualquierMedio 16 false = true := by decide
example : puedeProbarPorCualquierMedio 16 true = false := by decide
example : puedeProbarPorCualquierMedio 25 false = false := by decide

/-! ## Art. 21: requisitos del contrato escrito -/

/-- Art. 21: "En el contrato escrito deberán consignarse, necesariamente,
cláusulas referentes a:" los seis puntos siguientes. -/
structure Clausulas where
  /-- 1. "La clase o clases de trabajo objeto del contrato;" -/
  claseDeTrabajo : Bool
  /-- 2. "La manera como ha de ejecutarse: si por unidades de tiempo, por
  unidades de obra, por tarea, etc.;" -/
  maneraDeEjecutarse : Bool
  /-- 3. "La cuantía y forma de pago de la remuneración;" -/
  cuantiaYFormaDePago : Bool
  /-- 4. "Tiempo de duración del contrato;" -/
  duracion : Bool
  /-- 5. "Lugar en que debe ejecutarse la obra o el trabajo; y,". -/
  lugar : Bool
  /-- 6. "La declaración de si se establecen o no sanciones". -/
  declaracionDeSanciones : Bool
  deriving Repr

def clausulasCompletas (c : Clausulas) : Bool :=
  c.claseDeTrabajo && c.maneraDeEjecutarse && c.cuantiaYFormaDePago && c.duracion
    && c.lugar && c.declaracionDeSanciones

/-- Si falta una sola cláusula, el contrato escrito no cumple el Art. 21. -/
theorem falta_clausula (c : Clausulas) (h : c.cuantiaYFormaDePago = false) :
    clausulasCompletas c = false := by
  simp [clausulasCompletas, h]

/-! ## Art. 40: derechos exclusivos del trabajador -/

/-- Art. 40: "El empleador no podrá hacer efectivas las obligaciones contraídas
por el trabajador en los contratos que, debiendo haber sido celebrados por
escrito, no lo hubieren sido". -/
def empleadorPuedeExigir (debioSerEscrito constaPorEscrito : Bool) : Bool :=
  !debioSerEscrito || constaPorEscrito

/-- Art. 40: "pero el trabajador sí podrá hacer valer los derechos emanados de
tales contratos." -/
def trabajadorPuedeExigir (_debioSerEscrito _constaPorEscrito : Bool) : Bool := true

/-- Art. 40: "todo motivo de nulidad que afecte a un contrato de trabajo sólo
podrá ser alegado por el trabajador." -/
def puedeAlegarNulidad (esElTrabajador : Bool) : Bool := esElTrabajador

/-- Un contrato que debía ser escrito y no lo fue: el empleador no puede
exigir, el trabajador sí. -/
theorem falta_de_escritura (d : DatosDeContrato) (s : Centavos)
    (h : debeSerEscrito d s = true) :
    empleadorPuedeExigir (debeSerEscrito d s) false = false ∧
      trabajadorPuedeExigir (debeSerEscrito d s) false = true := by
  simp [empleadorPuedeExigir, trabajadorPuedeExigir, h]

/-- La falta de escritura nunca perjudica al trabajador respecto de lo que
tendría con el contrato escrito. -/
theorem escritura_no_quita_derechos (d s : Bool) :
    trabajadorPuedeExigir d s = true := rfl

/-! ## Artículo innumerado posterior al 16: teletrabajo -/

/-- `innumerado-tras-16-1` Artículo innumerado del teletrabajo, agregado por la ley del R.O.-S. 229,
22-VI-2020: "El teletrabajo puede revestir una de las siguientes
formas:" autónomos, móviles, parciales y ocasionales. -/
inductive FormaTeletrabajo where
  | autonomo
  | movil
  | parcial
  | ocasional
  deriving Repr, DecidableEq

/-- `innumerado-tras-16-1` Artículo innumerado del teletrabajo: "No se considerará teletrabajo si el
trabajador presta servicios en lugares designados y habilitados por el
empleador, aun cuando se encuentren ubicados fuera de las dependencias de la
empresa." -/
def esTeletrabajo (usaTecnologiasDeLaInformacion sinPresenciaEnSitioEspecifico
    lugarDesignadoPorElEmpleador : Bool) : Bool :=
  usaTecnologiasDeLaInformacion && sinPresenciaEnSitioEspecifico
    && !lugarDesignadoPorElEmpleador

/-- Horas continuas de desconexión que el teletrabajo garantiza en cada
período de veinticuatro horas. -/
def horasDeDesconexion : Nat := 12

/-- `innumerado-tras-16-1` Artículo innumerado del teletrabajo: "El tiempo de desconexión deberá ser
de al menos doce horas continuas en un periodo de veinticuatro horas." Recibe
las horas continuas sin órdenes ni requerimientos. -/
def desconexionRespetada (horasContinuasSinRequerimientos : Nat) : Bool :=
  horasDeDesconexion ≤ horasContinuasSinRequerimientos

/-- `innumerado-tras-16-1` Artículo innumerado del teletrabajo: "en ningún caso el empleador podrá
establecer comunicaciones ni formular órdenes u otros requerimientos en días
de descanso, permisos o feriado anual de los trabajadores." -/
def comunicacionPermitida (diaDeDescanso enPermiso enFeriadoAnual : Bool) : Bool :=
  !(diaDeDescanso || enPermiso || enFeriadoAnual)

/-- Dar órdenes en un día de descanso nunca está permitido. -/
theorem descanso_sin_comunicaciones (p f : Bool) : comunicacionPermitida true p f = false := by
  simp [comunicacionPermitida]

/-- Con la desconexión mínima, el empleador puede requerir como máximo doce
horas por día. -/
theorem desconexion_deja_a_lo_sumo_doce_horas (h : Nat) (hr : desconexionRespetada h = true)
    (hd : h ≤ 24) : 24 - h ≤ 12 := by
  have h12 : 12 ≤ h := of_decide_eq_true hr
  omega

example : desconexionRespetada 12 = true := by decide
example : desconexionRespetada 11 = false := by decide
example : esTeletrabajo true true true = false := by decide
example : esTeletrabajo true true false = true := by decide

end LeyesEcuador.CodigoTrabajo
