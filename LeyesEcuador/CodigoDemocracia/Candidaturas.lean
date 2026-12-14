import LeyesEcuador.Constitucion.Elecciones

/-!
# Candidaturas: requisitos, paridad, plazos de inscripción y objeciones (Código de la Democracia, Arts. 3, 85, 95, 96, 98, 99, 101 a 108, 112, 163 y 336)

Autor: Daniel Sánchez

Quién puede ser candidato, cómo se arman las listas (paridad, alternancia y
jóvenes), con cuánta anticipación se convoca y se inscribe, y cuántos días
toma, como máximo, objetar una candidatura hasta el fallo del Tribunal
Contencioso Electoral.

Los plazos se cuentan en días desde el hecho que los abre, sin distinguir días
hábiles (I-1006).
-/

namespace LeyesEcuador.CodigoDemocracia

open Constitucion

/-! ## Art. 95: requisitos -/

/-- Art. 95, numeral 1: "Para Presidenta o Presidente y vicepresidenta o
vicepresidente de la República, se requiere ser ecuatorianos por nacimiento,
haber cumplido treinta y cinco años de edad a la fecha de inscripción de su
candidatura, estar en goce de los derechos políticos y no encontrarse incurso
en ninguna de las inhabilidades o prohibiciones establecidas en la
Constitución". -/
def cumpleArt95Presidencia (c : Candidatura) : Bool :=
  c.ecuatorianoPorNacimiento && 35 ≤ c.edadAlInscribirse
    && c.enGoceDerechosPoliticos && !c.incursoEnInhabilidad

/-- El numeral 1 del Art. 95 es la misma regla que el Art. 142 de la
Constitución. -/
theorem art95_es_art142 (c : Candidatura) : cumpleArt95Presidencia c = cumpleArt142 c := rfl

/-- Lo que el Art. 95, numeral 2, necesita saber de una candidatura a la
Asamblea o a un gobierno local. -/
structure CandidaturaLocal where
  edadAlInscribirse : Nat
  enGoceDerechosPoliticos : Bool
  incursoEnInhabilidad : Bool
  nacioEnLaJurisdiccion : Bool
  /-- Años de residencia ininterrumpida previos a la inscripción. -/
  aniosResidencia : Nat
  enRegistroDeLaJurisdiccion : Bool
  deriving Repr

/-- Art. 95, numeral 2: se requiere "haber cumplido dieciocho años de edad al
momento de inscribir la candidatura; estar en goce de los derechos políticos,
no encontrarse incurso en ninguna de las inhabilidades o prohibiciones
establecidas en la Constitución; y, haber nacido en la respectiva
jurisdicción". Y quien no nació ahí "deberá haber vivido en ella de forma
ininterrumpida los dos últimos años previos a la inscripción de la
candidatura, en cuyo caso deberá constar en el registro electoral del último
proceso electoral de la jurisdicción a la que desea representar". -/
def cumpleArt95Local (c : CandidaturaLocal) : Bool :=
  18 ≤ c.edadAlInscribirse && c.enGoceDerechosPoliticos && !c.incursoEnInhabilidad
    && (c.nacioEnLaJurisdiccion || (2 ≤ c.aniosResidencia && c.enRegistroDeLaJurisdiccion))

/-- Quien cumple el Art. 95, numeral 2, y tiene nacionalidad ecuatoriana
cumple el Art. 119 de la Constitución. La ley no repite la nacionalidad; el
Art. 119 la exige igual. -/
theorem art95_local_cumple_119 (c : CandidaturaLocal) (ecuatoriano : Bool)
    (he : ecuatoriano = true) (h : cumpleArt95Local c = true) :
    cumpleArt119
      { nacionalidadEcuatoriana := ecuatoriano
        edadAlInscribirse := c.edadAlInscribirse
        enGoceDerechosPoliticos := c.enGoceDerechosPoliticos } = true := by
  simp only [cumpleArt95Local, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  simp only [cumpleArt119, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨he, h.1.1.1⟩, h.1.1.2⟩

def forastero : CandidaturaLocal :=
  ⟨30, true, false, false, 1, true⟩

/-- Un año de residencia no alcanza; dos sí. -/
example : cumpleArt95Local forastero = false := by decide

example : cumpleArt95Local { forastero with aniosResidencia := 2 } = true := by decide

/-! ## Art. 96: renuncias previas -/

/-- Art. 96, numerales 4 y 5: jueces, consejeros electorales, miembros de la
Corte Constitucional y del servicio exterior no pueden ser candidatos "salvo
que hayan renunciado a sus funciones seis meses antes de la fecha señalada para
la elección". Seis meses se cuentan en meses calendario; `mesesAntes` son los
meses completos entre la renuncia y la elección. -/
def renunciaATiempo (renuncio : Bool) (mesesAntes : Nat) : Bool := renuncio && 6 ≤ mesesAntes

/-- Art. 96, numeral 6: los servidores de libre nombramiento y remoción y los de
período fijo pueden ser candidatos si "hayan renunciado con anterioridad a la
fecha de la inscripción de su candidatura". `diaRenuncia` y `diaInscripcion`
cuentan días en una misma escala. -/
def renunciaAntesDeInscribir (diaRenuncia diaInscripcion : Nat) : Bool :=
  diaRenuncia < diaInscripcion

/-- El Art. 96 sigue al Art. 113 de la Constitución: un magistrado en funciones
no puede ser candidato, y uno que renunció seis meses antes sí. -/
theorem art96_como_art113 :
    renunciaATiempo false 12 = false ∧ renunciaATiempo true 6 = true ∧
      puedeSerCandidato magistradoEnFuncion = false ∧
      puedeSerCandidato magistradoRenunciado = true := by decide

/-! ## Arts. 3, 99 y 163: paridad, alternancia y jóvenes -/

/-- Art. 99: "Las listas se conformarán paritariamente con secuencia de mujer -
hombre u hombre - mujer hasta completar el total de candidaturas principales y
suplentes." Es la alternancia del Art. 65 de la Constitución. -/
def listaParitaria (l : List Sexo) : Bool := alternadaYSecuencial l

/-- Una lista que cumple el Art. 99 es paritaria: la diferencia entre mujeres
y hombres es a lo sumo uno. -/
theorem lista_art99_paritaria (l : List Sexo) (h : listaParitaria l = true) :
    mujeres l ≤ hombres l + 1 ∧ hombres l ≤ mujeres l + 1 :=
  alternancia_da_paridad l h

/-- Art. 99, numeral 2: "del total de listas que la organización política
inscriba a nivel nacional para estas dignidades, el cincuenta por ciento (50%)
estarán encabezadas por mujeres". Con un número impar de listas, la mitad se
redondea hacia arriba: con cinco listas, tres (I-1007). `cabezas` es el sexo de
quien encabeza cada lista. -/
def mitadEncabezadaPorMujeres (cabezas : List Sexo) : Bool :=
  cabezas.length ≤ 2 * mujeres cabezas

example : mitadEncabezadaPorMujeres [.mujer, .hombre, .mujer, .hombre] = true := by decide
example : mitadEncabezadaPorMujeres [.mujer, .hombre, .mujer, .hombre, .hombre] = false := by
  decide

/-- Art. 99, numeral 1: "al menos una de estas listas estará encabezada por
mujeres". -/
def algunaEncabezadaPorMujer (cabezas : List Sexo) : Bool := 0 < mujeres cabezas

/-- Con al menos una lista, la regla del 50 % implica la del numeral 1. -/
theorem mitad_implica_alguna (c : List Sexo) (h0 : c ≠ [])
    (h : mitadEncabezadaPorMujeres c = true) : algunaEncabezadaPorMujer c = true := by
  have hl : 0 < c.length := List.length_pos_iff.mpr h0
  simp only [mitadEncabezadaPorMujeres, algunaEncabezadaPorMujer, decide_eq_true_eq] at *
  omega

/-- Art. 99, numeral 8: "En cada una de las listas para elecciones
pluripersonales que inscriba la organización política cualquiera sea la
circunscripción, al menos el veinticinco por ciento (25%) incluirá a mujeres u
hombres jóvenes." Sin redondeo: una lista de cinco necesita dos jóvenes. -/
def cuotaJovenesArt99 (jovenes total : Nat) : Bool := alMenos 1 4 jovenes total

/-- Art. 3: "Las candidaturas a elecciones pluripersonales incorporarán una
cuota de jóvenes no inferior al veinticinco por ciento (25%) en cada lista a
inscribirse". -/
def cuotaJovenesArt3 (jovenes total : Nat) : Bool := total ≤ 4 * jovenes

/-- El Art. 3 y el numeral 8 del Art. 99 piden lo mismo. -/
theorem art3_es_art99 (j t : Nat) : cuotaJovenesArt3 j t = cuotaJovenesArt99 j t := by
  simp only [cuotaJovenesArt3, cuotaJovenesArt99, alMenos, Nat.mul_one, Nat.mul_comm]

example : cuotaJovenesArt99 1 5 = false := by decide
example : cuotaJovenesArt99 2 5 = true := by decide

/-- Art. 99, numeral 9: "En elecciones de todos los binomios, las candidaturas
se integran con la participación de una mujer y un hombre o viceversa." Art.
163: "Los binomios deberán integrarse con la participación de una mujer y un
hombre o viceversa." -/
def binomioParitario (a b : Sexo) : Bool := a != b

/-- Un binomio paritario es una lista alternada de dos. -/
theorem binomio_es_lista_alternada (a b : Sexo) :
    binomioParitario a b = alternadaYSecuencial [a, b] := by
  cases a <;> cases b <;> rfl

/-! ## Arts. 85, 98 y 336: anticipación de la convocatoria y de la inscripción -/

/-- Art. 85: "El Consejo Nacional Electoral hará la convocatoria para las
elecciones, con al menos ciento veinte días de anticipación al día de las
votaciones, excepto en los casos que la Constitución y la ley prevean plazos
distintos." -/
def convocatoriaATiempo (diasAntesDeLaEleccion : Nat) : Bool := 120 ≤ diasAntesDeLaEleccion

/-- Art. 98: la organización política presentará las candidaturas "para su
inscripción cuando menos cien días antes del día de las elecciones". -/
def inscripcionATiempo (diasAntesDeLaEleccion : Nat) : Bool := 100 ≤ diasAntesDeLaEleccion

/-- Entre la convocatoria y el último día de inscripción hay al menos veinte
días. -/
theorem veinte_dias_para_inscribir (c i : Nat) (hc : convocatoriaATiempo c = true)
    (hi : i = 100) : 20 ≤ c - i := by
  simp only [convocatoriaATiempo, decide_eq_true_eq] at hc
  omega

/-- Art. 336: los afiliados y adherentes no pueden ser candidatos de otra
organización "a menos que hayan renunciado con noventa días de anticipación a
la fecha del cierre de las inscripciones de candidaturas en el proceso
electoral que corresponda". -/
def puedePostularPorOtra (renuncio : Bool) (diasAntesDelCierre : Nat) (autorizado : Bool) :
    Bool :=
  (renuncio && 90 ≤ diasAntesDelCierre) || autorizado

/-- Como las inscripciones cierran a más tardar cien días antes de la elección,
la renuncia tiene que haber sido al menos 190 días antes de votar. -/
theorem renuncia_190_dias_antes (r : Nat) (h : puedePostularPorOtra true r false = true) :
    190 ≤ r + 100 := by
  simp [puedePostularPorOtra] at h
  omega

/-! ## Arts. 101 a 107: objeciones, impugnaciones y apelaciones -/

/-- Art. 101: notificar la nómina "dentro del plazo de un día"; objetar "en el
plazo de dos días de notificada la nómina de candidaturas a calificarse"; correr
traslado "en el plazo de un día"; contestar "en el plazo de dos días";
resolver "en el plazo de dos días"; y notificar "en el plazo de un día". -/
def plazosObjecion : List Nat := [1, 2, 1, 2, 2, 1]

/-- Art. 102: impugnar "en el plazo de dos días ante el Consejo Nacional
Electoral"; enviar el expediente "en el plazo de dos días"; resolver "en el
plazo de tres días"; comunicar a la junta "en el plazo de un día" y notificar
"en el mismo plazo". -/
def plazosImpugnacion : List Nat := [2, 2, 3, 1, 1]

/-- Art. 103: apelar "en el plazo de tres días de recibida la notificación de
dicha resolución"; enviar el expediente "en el plazo de tres días"; y el
Tribunal tiene "un plazo máximo de quince días para resolver". -/
def plazosApelacion : List Nat := [3, 3, 15]

/-- Del día en que se presentan las candidaturas al fallo del Tribunal
Contencioso Electoral pasan, como máximo, 39 días: 9 de objeción, 9 de
impugnación y 21 de apelación. -/
theorem objecion_completa_39_dias :
    plazosObjecion.sum + plazosImpugnacion.sum + plazosApelacion.sum = 39 := by decide

/-- Como la inscripción es al menos cien días antes (Art. 98), una objeción
llevada hasta el Tribunal se resuelve al menos 61 días antes de la elección. -/
theorem objecion_antes_de_la_eleccion :
    100 - (plazosObjecion.sum + plazosImpugnacion.sum + plazosApelacion.sum) = 61 := by decide

/-- Art. 104: la lista corregida "deberá ser presentada en el plazo de dos
días"; el recurso ante el Tribunal va "en el plazo de tres días desde la
notificación de la resolución"; el Tribunal resuelve "en el plazo máximo de
quince días contados a partir del día siguiente de la fecha de admisión a
trámite que deberá realizarse en el plazo máximo de dos días de receptado el
expediente completo". Art. 106: el recurso contra la negativa de inscripción
va "dentro de dos días de producida la negativa" y el Tribunal resuelve en el
mismo plazo. -/
def diasMaximosTribunal : Nat := 2 + 15

theorem tribunal_resuelve_en_17_dias : diasMaximosTribunal = 17 := rfl

/-- Art. 105, numeral 3: no se niega la inscripción por requisitos incumplidos
si "se subsanen en las 48 horas siguientes a la notificación del incumplimiento
existente". -/
def puedeNegarInscripcion (sinDemocraciaInterna sinParidad incumpleRequisitos : Bool)
    (horasHastaSubsanar : Option Nat) : Bool :=
  sinDemocraciaInterna || sinParidad ||
    (incumpleRequisitos && match horasHastaSubsanar with
      | some h => 48 < h
      | none => true)

/-- Subsanar a las 48 horas salva la candidatura; a las 49 no. -/
example : puedeNegarInscripcion false false true (some 48) = false := by decide
example : puedeNegarInscripcion false false true (some 49) = true := by decide

/-- Una lista sin paridad se niega aunque cumpla todo lo demás (Art. 105,
numeral 2). -/
theorem sin_paridad_se_niega (h : Option Nat) (a c : Bool) :
    puedeNegarInscripcion a true c h = true := by
  simp [puedeNegarInscripcion]

/-- Art. 107: las juntas provinciales comunican las listas calificadas "dentro
de las veinticuatro horas posteriores a la calificación". -/
def comunicacionATiempo (horas : Nat) : Bool := horas ≤ 24

/-! ## Arts. 108 y 112: una sola dignidad y reemplazos -/

/-- Art. 108: "Ninguna persona podrá ser candidato o candidata para más de una
dignidad de elección popular, y si de hecho, esto se produjere en una o en
distintas circunscripciones, quedan anuladas ambas candidaturas." Candidaturas
válidas de una persona según cuántas inscribió. -/
def candidaturasValidas (inscritas : Nat) : Nat := if inscritas ≤ 1 then inscritas else 0

/-- Nadie queda con más de una candidatura, y quien inscribe dos se queda sin
ninguna. -/
theorem a_lo_sumo_una (n : Nat) : candidaturasValidas n ≤ 1 := by
  unfold candidaturasValidas
  split <;> omega

example : candidaturasValidas 2 = 0 := by decide

/-- Art. 112: si las papeletas ya estaban impresas, "serán utilizadas las
papeletas ya impresas, computándose para el nuevo candidato los votos emitidos
para el inscrito anteriormente". Votos del reemplazante. -/
def votosDelReemplazante (votosPorElInscrito votosPorElReemplazante : Nat) : Nat :=
  votosPorElInscrito + votosPorElReemplazante

end LeyesEcuador.CodigoDemocracia
