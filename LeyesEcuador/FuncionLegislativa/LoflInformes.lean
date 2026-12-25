import LeyesEcuador.FuncionLegislativa.LoflMayorias
import LeyesEcuador.Constitucion.EstadoExcepcion
import LeyesEcuador.Constitucion.Ambiente

/-!
# Informes anuales, estado de excepción y resoluciones especiales (Ley Orgánica de la Función Legislativa, Arts. 44 a 49)

Autor: Daniel Sánchez

Los plazos para tratar los informes anuales, la revocatoria del estado de
excepción y las dos resoluciones que piden dos tercios: introducir semillas
genéticamente modificadas y declarar de interés nacional la extracción en áreas
protegidas. La Constitución (Arts. 166, 401 y 407) no fija mayoría para ninguna
de las tres decisiones; la fija esta ley.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Arts. 44 y 47: informes -/

/-- Art. 44: el Pleno, "en el plazo máximo de diez días desde la presentación del informe anual de
labores, designará una comisión especializada para que lo analice", y la comisión "en el plazo
máximo de treinta días elaborará un informe motivado". -/
def informePresidencialATiempo (diasHastaDesignar diasDeLaComision : Nat) : Bool :=
  decide (diasHastaDesignar ≤ 10) && decide (diasDeLaComision ≤ 30)

/-- El Pleno recibe el informe de la comisión a lo más cuarenta días después del informe a la
nación. -/
theorem informe_en_cuarenta_dias (a b : Nat) (h : informePresidencialATiempo a b = true) :
    a + b ≤ 40 := by
  simp only [informePresidencialATiempo, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Art. 47: las demás autoridades informan "durante la tercera semana de enero de cada año"; las
comisiones analizan "dentro del plazo de treinta días", y la convocatoria va "con al menos ocho días
de anticipación a su comparecencia". `diaDeEnero` cuenta desde el 1 de enero. La tercera semana se
toma del 15 al 21 (I-2609). -/
def comparecenciaDeInformeValida (diaDeEnero diasDeAnticipacion : Nat) : Bool :=
  decide (15 ≤ diaDeEnero) && decide (diaDeEnero ≤ 21) && decide (8 ≤ diasDeAnticipacion)

/-- La convocatoria sale a más tardar el 13 de enero, aunque la comparecencia sea el último día de
la semana. -/
theorem convocatoria_hasta_el_13 (dia anticipacion : Nat)
    (h : comparecenciaDeInformeValida dia anticipacion = true) : dia - anticipacion ≤ 13 := by
  simp only [comparecenciaDeInformeValida, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-! ## Arts. 45 y 46: estado de excepción -/

/-- Art. 45: la Presidencia notifica el estado de excepción "dentro de las cuarenta y ocho horas
siguientes a la firma del decreto correspondiente". -/
def notificacionExcepcionATiempo (horas : Nat) : Bool := decide (horas ≤ 48)

/-- Es el plazo del Art. 166 de la Constitución. -/
theorem notificacion_es_la_del_art166 (d : DecretoExcepcion) :
    notificacionExcepcionATiempo d.horasHastaNotificar = notificadoATiempo d := rfl

/-- Art. 46: "La mayoría absoluta de los integrantes de la Asamblea Nacional, podrá solicitar" la
revocatoria; la Presidencia de la Asamblea convoca al Pleno "dentro del plazo máximo de tres días de
recibida la petición", y el Pleno resuelve "en un solo debate y con el voto favorable de la mayoría
absoluta de sus integrantes". -/
def revocaExcepcion (firmantes diasHastaConvocar debates votos miembros : Nat) : Bool :=
  absolutaLofl firmantes miembros && decide (diasHastaConvocar ≤ 3) && debates == 1
    && absolutaLofl votos miembros

/-- Si quienes firmaron la petición votan a favor, el decreto queda revocado: la firma y el voto
piden lo mismo. -/
theorem firmantes_bastan_para_revocar (f n d : Nat) (hd : d ≤ 3)
    (h : absolutaLofl f n = true) : revocaExcepcion f d 1 f n = true := by
  simp [revocaExcepcion, h, hd]

/-- Revocar el decreto pide menos que destituir a quien lo firmó: 77 votos contra 101. -/
example : revocaExcepcion 77 3 1 77 151 = true ∧ calificada 77 151 = false := by decide

/-! ## Arts. 48 y 49: resoluciones especiales -/

/-- Art. 48: "en dos debates y mediante resolución especial, aprobará o rechazará, con el voto
favorable de la mayoría calificada de sus integrantes, la petición de la Presidenta o del Presidente
de la República, en relación con la introducción de semillas y cultivos genéticamente modificados".
"Para estos debates el Pleno contará obligatoriamente con los informes de las comisiones
respectivas". Art. 49: la misma regla para "la explotación de recursos no renovables en áreas
protegidas y en zonas declaradas como intangibles, incluida la explotación forestal". -/
def resolucionEspecial (peticionPresidencial informesDeComisiones : Bool)
    (debates votos miembros : Nat) : Bool :=
  peticionPresidencial && informesDeComisiones && debates == 2 && calificada votos miembros

/-- Sin la petición presidencial no hay votación que valga, como en el Art. 407 de la Constitución.
-/
theorem sin_peticion_no_hay_resolucion (i : Bool) (d v n : Nat) (declaratoria : Bool) :
    resolucionEspecial false i d v n = false ∧
      extraccionPermitida .areaProtegida false declaratoria = false := by
  simp [resolucionEspecial, extraccionPermitida]

/-- La declaratoria de la Asamblea no abre la minería metálica en un área protegida: esa prohibición
no tiene excepción en la Constitución, y ni dos tercios de la Asamblea la levantan. -/
theorem dos_tercios_no_abren_la_mineria_metalica (p i : Bool) (d v n : Nat) :
    mineriaMetalicaPermitida .areaProtegida p (resolucionEspecial p i d v n) = false := rfl

/-- Los Arts. 48 y 49 piden que haya informes; el Art. 8 pide "previo el informe favorable de las
comisiones respectivas". Con un informe desfavorable y 101 votos, unos artículos aprueban la
resolución y el otro no. Rigen los dos, así que el informe tiene que ser favorable. -/
theorem el_art8_pide_informe_favorable :
    resolucionEspecial true true 2 101 151 = true ∧
      apruebaDecision .interesNacional 2 101 151 151 false = false := by decide

/-- Las dos resoluciones cuyo cumplimiento sigue una comisión. -/
inductive ResolucionEspecial where
  | semillas
  | interesNacional
  deriving Repr, DecidableEq

/-- Si el informe de seguimiento contiene indicios de responsabilidad, el Pleno lo remite a la
Contraloría o a la Fiscalía. Art. 48: "con el voto favorable de la mayoría absoluta de sus
integrantes". Art. 49: "el Pleno por decisión de la mayoría simple". -/
def remiteIndicios (r : ResolucionEspecial) (votos presentes miembros : Nat) : Bool :=
  match r with
  | .semillas => absolutaLofl votos miembros
  | .interesNacional => mayoriaSimple votos presentes

/-- Dos artículos seguidos y casi iguales piden mayorías distintas para lo mismo: con 77 presentes,
40 votos remiten los indicios sobre un área protegida y no los de un cultivo modificado. -/
theorem remitir_indicios_no_es_igual :
    remiteIndicios .interesNacional 40 77 151 = true ∧
      remiteIndicios .semillas 40 77 151 = false := by decide

/-- Lo que alcanza para las semillas alcanza para el interés nacional. -/
theorem semillas_mas_exigente (v p n : Nat) (hp : p ≤ n)
    (h : remiteIndicios .semillas v p n = true) :
    remiteIndicios .interesNacional v p n = true :=
  absoluta_alcanza_simple v p n hp h

end LeyesEcuador.FuncionLegislativa
