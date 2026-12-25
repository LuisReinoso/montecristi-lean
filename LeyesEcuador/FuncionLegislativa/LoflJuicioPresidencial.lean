import LeyesEcuador.FuncionLegislativa.LoflJuicioPolitico
import LeyesEcuador.CodigoMonetario.ComfGobierno
import LeyesEcuador.LOGJCC.CorteConstitucional

/-!
# Juicio político a la Presidencia y remoción de las Juntas (Ley Orgánica de la Función Legislativa, Arts. 86 a 95.6)

Autor: Daniel Sánchez

El juicio a la Presidencia y a la Vicepresidencia de la República pide más firmas
que el de otras autoridades y un dictamen previo de la Corte Constitucional; a
cambio, sus plazos son más cortos. Al final está la remoción de los miembros de las
Juntas de política financiera y monetaria, que copia el procedimiento con otras
cifras.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Arts. 86 a 89: solicitud y admisibilidad -/

/-- Art. 86: el juicio cabe "en los casos previstos en el artículo 129 de la Constitución de la
República". El Art. 131 de la Constitución habla de incumplimiento de funciones; el Art. 129, solo
de estos delitos. -/
inductive CasoDelArt129 where
  | seguridadDelEstado
  | concusionCohechoPeculadoOEnriquecimiento
  | genocidioTorturaDesaparicionSecuestroUHomicidioPolitico
  | incumplimientoDeFunciones
  deriving Repr, DecidableEq

def abreJuicioPresidencial : CasoDelArt129 → Bool
  | .incumplimientoDeFunciones => false
  | _ => true

/-- No hacer bien el trabajo le cuesta el cargo a un ministro y no a la Presidencia de la República,
que por eso no puede ser enjuiciada. -/
theorem incumplir_no_es_causa_presidencial :
    abreJuicioPresidencial .incumplimientoDeFunciones = false ∧
      abreJuicioPresidencial .seguridadDelEstado = true := ⟨rfl, rfl⟩

/-- Los requisitos de los Arts. 87 y 88. -/
structure SolicitudPresidencial where
  firmas : Nat
  miembros : Nat
  fundamentadaConCargosPorEscrito : Bool
  anunciaTodaLaPrueba : Bool
  declaraFirmasVeridicas : Bool
  dictamenDeAdmisibilidad : Bool
  deriving Repr

/-- Art. 87: la solicitud lleva "las firmas de al menos una tercera parte de los miembros de la
Asamblea Nacional" y "el anuncio de la totalidad de la prueba que se presentará". Art. 89: si "el
dictamen de admisibilidad sea negativo, el Consejo de Administración Legislativa, archivará la
solicitud". -/
def juicioPresidencialAdmitido (s : SolicitudPresidencial) : Bool :=
  puedeSolicitarJuicio s.firmas s.miembros && s.fundamentadaConCargosPorEscrito
    && s.anunciaTodaLaPrueba && s.declaraFirmasVeridicas && s.dictamenDeAdmisibilidad

/-- 51 firmas de 151 y el dictamen favorable; sin el dictamen no hay juicio aunque firmen todos. -/
example : juicioPresidencialAdmitido ⟨51, 151, true, true, true, true⟩ = true ∧
    juicioPresidencialAdmitido ⟨50, 151, true, true, true, true⟩ = false ∧
    juicioPresidencialAdmitido ⟨151, 151, true, true, true, false⟩ = false := by decide

/-- Art. 88: si la solicitud no está completa, los solicitantes la completan "dentro del plazo de
tres días"; "De no completarse dentro del mencionado plazo se ordenará, sin más trámite, el archivo
inmediato". `completadaElDia` es el día en que se completó, si hizo falta y se hizo. -/
def seArchivaPorIncompleta (completa : Bool) (completadaElDia : Option Nat) : Bool :=
  !completa &&
    match completadaElDia with
    | none => true
    | some d => decide (3 < d)

example : seArchivaPorIncompleta false (some 3) = false ∧
    seArchivaPorIncompleta false (some 4) = true ∧ seArchivaPorIncompleta true none = false := by decide

/-! ## Arts. 88 a 94: plazos -/

/-- Los plazos máximos del trámite en la Asamblea, en días. Art. 88: "en un plazo máximo de tres
días" va al Consejo. Art. 89: con el dictamen, "en un plazo máximo de tres días". Art. 90:
contestación "en el plazo de diez días" y "el plazo de diez días adicionales para la actuación de
las pruebas". Art. 91: informe "en el plazo máximo de diez días improrrogables". Art. 92: difusión
"en un plazo máximo de tres días", espera de "cuarenta y ocho horas luego de la difusión del
informe" y orden del día "en el plazo de cinco días". Art. 94: convocatoria final "En el plazo de
cinco días de concluido el debate". -/
def plazosDelJuicioPresidencial : List Nat := [3, 3, 10, 10, 10, 3, 2, 5, 5]

/-- Suman 51 días en la Asamblea y seis en la Corte, contados desde el sorteo. -/
theorem juicio_presidencial_en_57_dias :
    plazosDelJuicioPresidencial.sum = 51 ∧
      24 * plazosDelJuicioPresidencial.sum + LOGJCC.horasTotalesDictamen LOGJCC.plazosJuicioPolitico
        = 24 * 57 := by decide

/-- Sin contar los días de la Corte, es más rápido que el juicio a un ministro, que puede tomar 65
días antes de llegar al Pleno. -/
theorem presidencial_mas_corto_que_ministerial (a b c : Bool) :
    plazosDelJuicioPresidencial.sum < diasHastaElPleno a b c := by
  have := (entre_65_y_77_dias a b c).1
  have h : plazosDelJuicioPresidencial.sum = 51 := by decide
  omega

/-- Art. 93: la interpelación dura "el lapso de dos horas", la defensa "el lapso máximo de tres
horas", cada parte replica "por un tiempo máximo de una hora" y cada asambleísta habla "por un
tiempo máximo de diez minutos, sin derecho a réplica". -/
def minutosDelJuicioPresidencial (intervienen : Nat) : Nat := 120 + 180 + 2 * 60 + 10 * intervienen

/-- Los tiempos son los del Art. 84. Lo que cambia es que la Presidencia se juzga en dos sesiones:
el debate y, después, la votación sin debate del Art. 94. -/
theorem mismos_tiempos_que_un_ministro (n : Nat) :
    minutosDelJuicioPresidencial n = minutosDelJuicio n := rfl

/-- Art. 94: "En el plazo de cinco días de concluido el debate señalado en el artículo anterior, la
Presidenta o Presidente de la Asamblea Nacional convocará a la sesión del Pleno a fin de que
resuelva motivadamente sin debate". `horas` van del fin del debate a la convocatoria. -/
def convocatoriaFinalATiempo (horas : Nat) : Bool := decide (horas ≤ 5 * 24)

/-- El Art. 129 de la Constitución dice: "En un plazo de setenta y dos horas, concluido el
procedimiento establecido en la ley, la Asamblea Nacional resolverá motivadamente". -/
def resolucionATiempoArt129 (horas : Nat) : Bool := decide (horas ≤ 72)

/-- Los dos plazos no encajan si las setenta y dos horas corren desde el fin del debate: una
convocatoria del cuarto día está a tiempo con la ley y la decisión ya no lo está con la
Constitución. La ley solo cabe en la Constitución si la convocatoria es parte del procedimiento y
las horas empiezan después (I-2621). -/
theorem cinco_dias_no_caben_en_72_horas :
    convocatoriaFinalATiempo 96 = true ∧ resolucionATiempoArt129 96 = false := by decide

/-! ## Art. 95: censura y destitución -/

/-- Art. 95: la censura pide "el voto favorable de la mayoría calificada de los integrantes de la
Asamblea Nacional". "En ningún caso podrá volverse a proponer juicio político por los mismos
hechos." Art. 94: "De no presentarse en dicha sesión una moción de censura y destitución se
archivará la solicitud." -/
def censuraPresidencial (juzgadaPorLosMismosHechos hayMocion : Bool) (votos miembros : Nat) : Bool :=
  !juzgadaPorLosMismosHechos && hayMocion && calificada votos miembros

/-- La mayoría es la del Art. 129 de la Constitución; la ley agrega que no hay segundo juicio por lo
mismo. -/
theorem censura_como_art129 (v n : Nat) :
    censuraPresidencial false true v n = censura v n ∧ censuraPresidencial true true v n = false := by
  simp [censuraPresidencial, censura, calificada]

/-- Con 100 votos de 151 la Presidencia sigue en el cargo, y esos hechos no vuelven a juzgarse. -/
example : censuraPresidencial false true 100 151 = false ∧
    censuraPresidencial true true 151 151 = false := by decide

/-! ## Arts. 95.1 a 95.6: remoción de los miembros de las Juntas

Los seis artículos hablan de dos juntas, la de Política y Regulación Financiera y la de Política y
Regulación Monetaria. Desde la ley publicada en el R.O.-6S. 142, 13-X-2025, el Art. 9, numeral 24, habla de
una sola, y los Arts. 95.1 a 95.6 quedaron como estaban (I-2622). -/

/-- Art. 95.1: la solicitud la presenta "el Presidente de" la República o la Asamblea, que "deberá
contar con las firmas, de al menos una" tercera parte de sus miembros. -/
def solicitaRemocionJunta (pideLaPresidencia : Bool) (firmas miembros : Nat) : Bool :=
  pideLaPresidencia || alMenos 1 3 firmas miembros

/-- Es la regla del Art. 15 del Código Orgánico Monetario y Financiero. -/
theorem remocion_como_comf (p : Bool) (f m : Nat) :
    solicitaRemocionJunta p f m = CodigoMonetario.puedeSolicitarRemocion p f m := rfl

/-- Los plazos en días. Art. 95.1: calificación "en un plazo máximo de tres (3) días". Art. 95.2: la
comisión conoce "dentro del plazo de cinco (5) días" y la defensa tiene "el plazo de quince (15)
días". Art. 95.3: informe "en el plazo de cinco (5) días", con "una prórroga de hasta cinco días
adicionales". Art. 95.4: "cuarenta y ocho horas luego de la difusión del informe" y orden del día
"en el plazo de cinco (5) días". Los artículos no fijan plazo para que la Presidencia de la Asamblea
avise al Consejo ni para difundir el informe. -/
def plazosDeRemocion (prorroga : Bool) : List Nat :=
  [3, 5, 15, 5] ++ (if prorroga then [5] else []) ++ [2, 5]

/-- 35 o 40 días: menos que el juicio político a un ministro o a la Presidencia. -/
theorem remocion_en_40_dias :
    (plazosDeRemocion false).sum = 35 ∧ (plazosDeRemocion true).sum = 40 ∧
      (plazosDeRemocion true).sum < plazosDelJuicioPresidencial.sum := by decide

/-- Art. 95.6: la remoción pide "el voto favorable de las dos terceras partes de los miembros de la
Asamblea Nacional". Art. 95.5: "De no presentarse al término del debate una moción de remoción y
destitución, se archivará la solicitud." -/
def remueveMiembroDeJunta (hayMocion : Bool) (votos miembros : Nat) : Bool :=
  hayMocion && alMenos 2 3 votos miembros

/-- Remover a un miembro de la Junta pide los votos de un ministro, no los de las demás autoridades
del Art. 131 de la Constitución. -/
theorem junta_como_ministro (h : Bool) (v n : Nat) :
    remueveMiembroDeJunta h v n = censuraAutoridad .ministro h v n := rfl

/-- Art. 95.5: habla primero la persona acusada, "por el lapso máximo de tres (3) horas", después
quienes acusan "por el lapso de dos horas", y solo la defensa replica, "por un tiempo máximo de una
hora". En minutos, defensa y acusación. -/
def minutosDefensaYAcusacion : Nat × Nat := (180 + 60, 120)

/-- La defensa tiene el doble de tiempo que la acusación. En el juicio político del Art. 84 la
relación es de cuatro horas a tres. -/
theorem defensa_con_el_doble_de_tiempo :
    minutosDefensaYAcusacion.1 = 2 * minutosDefensaYAcusacion.2 := by decide

end LeyesEcuador.FuncionLegislativa
