import LeyesEcuador.FuncionLegislativa.LoflMayorias
import LeyesEcuador.Constitucion.Garantias
import LeyesEcuador.COIP.Ejecucion

/-!
# Indulto y amnistía (Ley Orgánica de la Función Legislativa, Arts. 96 a 101)

Autor: Daniel Sánchez

El trámite común del indulto humanitario y de la amnistía, los delitos que no los
admiten, los votos y cuándo puede volver a tratarse una petición negada. La
Constitución (Art. 120, numeral 13) fija los dos tercios y una lista de delitos
excluidos; esta ley la amplía con tres más.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Art. 96: trámite -/

/-- Los plazos máximos del Art. 96, en días: la petición va al Consejo "en el plazo máximo de tres
días", que dictamina "en el plazo máximo de quince días"; pasa a la comisión "en el plazo de dos
días"; la comisión informa "dentro del plazo de treinta días", con "una prórroga de veinte días para
la remisión del informe"; se difunde "en el plazo máximo de dos días"; y entra al Pleno "En el plazo
máximo de treinta días a partir de la difusión del informe". -/
def plazosDelIndulto (prorroga : Bool) : List Nat :=
  [3, 15, 2, 30] ++ (if prorroga then [20] else []) ++ [2, 30]

theorem indulto_en_102_dias :
    (plazosDelIndulto false).sum = 82 ∧ (plazosDelIndulto true).sum = 102 := by decide

/-- Art. 96: la comisión aprueba el informe "con el voto favorable de la mayoría absoluta de sus
integrantes". -/
def apruebaInformeDeIndulto (votos integrantes : Nat) : Bool := absolutaLofl votos integrantes

/-! ## Arts. 97 y 99: delitos excluidos -/

/-- Los delitos que la ley distingue (Arts. 97 y 99). En "secuestro y homicidio por razones
políticas o de conciencia" la razón política se exige a los dos (I-2620). -/
inductive DelitoPedido where
  | contraLaAdministracionPublica
  | genocidio
  | tortura
  | desaparicionForzada
  | secuestroPorRazonesPoliticas
  | homicidioPorRazonesPoliticas
  | lesaHumanidad
  | crimenDeGuerra
  | agresionAUnEstado
  /-- Delito político, o conexo con uno político, que no está en la lista. -/
  | politicoOConexo
  | otro
  deriving Repr, DecidableEq

/-- Arts. 97 y 99: ni el indulto ni la amnistía caben "por delitos contra la administración pública,
genocidio, tortura, desaparición forzada de personas, secuestro y homicidio por razones políticas o
de conciencia, crímenes de lesa humanidad, crímenes de guerra y crímenes de agresiones a un Estado".
-/
def excluidoPorLaLey : DelitoPedido → Bool
  | .politicoOConexo => false
  | .otro => false
  | _ => true

/-- La lista del Art. 120, numeral 13, de la Constitución, que el Art. 9, numeral 14, de esta ley
repite: "No se concederán por delitos cometidos contra la administración pública ni por genocidio,
tortura, desaparición forzada de personas, secuestro y homicidio por razones políticas o de
conciencia." -/
def excluidoPorArt120 : DelitoPedido → Bool
  | .contraLaAdministracionPublica | .genocidio | .tortura | .desaparicionForzada
  | .secuestroPorRazonesPoliticas | .homicidioPorRazonesPoliticas => true
  | _ => false

/-- El delito en la lista del Art. 80 de la Constitución. -/
def comoDelitoInternacional : DelitoPedido → DelitoInternacional
  | .genocidio => .genocidio
  | .lesaHumanidad => .lesaHumanidad
  | .crimenDeGuerra => .crimenDeGuerra
  | .desaparicionForzada => .desaparicionForzada
  | .agresionAUnEstado => .agresion
  | _ => .otro

/-- La ley excluye exactamente lo que excluyen, juntos, los Arts. 80 y 120 de la Constitución. -/
theorem exclusiones_de_la_constitucion (d : DelitoPedido) :
    excluidoPorLaLey d = (excluidoPorArt120 d || noAmnistiable (comoDelitoInternacional d)) := by
  cases d <;> rfl

/-- Lo que la ley agrega está en el indulto. El Art. 80 de la Constitución solo prohíbe la amnistía
por crímenes de lesa humanidad, de guerra y de agresión, y el Art. 120 no los nombra; el Art. 97 de
esta ley prohíbe también indultarlos. -/
theorem la_ley_agrega_tres_al_indulto (d : DelitoPedido) :
    (excluidoPorLaLey d && !excluidoPorArt120 d) = true ↔
      d = .lesaHumanidad ∨ d = .crimenDeGuerra ∨ d = .agresionAUnEstado := by
  cases d <;> decide

/-! ## Arts. 97 a 100: concesión -/

/-- Arts. 97 y 98: el indulto es para quienes estén "privadas de su libertad, en virtud de una
sentencia ejecutoriada", por motivos humanitarios, y se aprueba "en una sola discusión" con "la
mayoría calificada de los integrantes de la Asamblea Nacional". -/
def concedeIndulto (delito : DelitoPedido) (privadaDeLibertad sentenciaEjecutoriada motivoHumanitario : Bool)
    (votos miembros : Nat) : Bool :=
  !excluidoPorLaLey delito && privadaDeLibertad && sentenciaEjecutoriada && motivoHumanitario
    && calificada votos miembros

/-- Arts. 99 y 100: la amnistía es "por delitos políticos o conexos con los políticos", "a petición
de parte en cualquier etapa preprocesal y procesal penal", y pide "la mayoría calificada de las y
los integrantes de la Asamblea Nacional". -/
def concedeAmnistia (delito : DelitoPedido) (aPeticionDeParte : Bool) (votos miembros : Nat) : Bool :=
  delito == .politicoOConexo && aPeticionDeParte && calificada votos miembros

/-- Un homicidio por razones políticas es un delito con motivo político y no admite amnistía. -/
theorem homicidio_politico_sin_amnistia (p : Bool) (v n : Nat) :
    concedeAmnistia .homicidioPorRazonesPoliticas p v n = false := by
  simp [concedeAmnistia]

/-- Sin sentencia ejecutoriada no hay indulto; la amnistía no la necesita. -/
theorem amnistia_antes_de_la_sentencia (v n : Nat) (h : calificada v n = true) (l m : Bool) :
    concedeIndulto .politicoOConexo l false m v n = false ∧
      concedeAmnistia .politicoOConexo true v n = true := by
  simp [concedeIndulto, concedeAmnistia, h]

/-! ## Arts. 98 y 100: volver a pedir -/

/-- Art. 98: "Si el indulto es negado, podrá volver a tratarse en el transcurso de un año desde la
negativa, siempre y cuando existan hechos o circunstancias supervinientes". Se lee que dentro del
año hacen falta hechos nuevos y que después ya no (I-2619). -/
def indultoVuelveATratarse (diasDesdeLaNegativa : Nat) (hechosSupervinientes : Bool) : Bool :=
  hechosSupervinientes || decide (365 < diasDesdeLaNegativa)

/-- Art. 100: "Si la amnistía es negada, no podrá volver a tratarse en el trascurso de un año, desde
la negativa." -/
def amnistiaVuelveATratarse (diasDesdeLaNegativa : Nat) : Bool := decide (365 < diasDesdeLaNegativa)

/-- Un hecho nuevo reabre el indulto al día siguiente; la amnistía espera el año completo. -/
theorem hecho_nuevo_solo_ayuda_al_indulto :
    indultoVuelveATratarse 1 true = true ∧ amnistiaVuelveATratarse 1 = false ∧
      amnistiaVuelveATratarse 365 = false := by decide

/-- El indulto presidencial del Art. 74 del COIP también espera un año, y pide además conducta
ejemplar. El de la Asamblea no la pide. -/
theorem indulto_presidencial_mas_estricto (d : Nat) (h : 365 < d) :
    indultoVuelveATratarse d false = true ∧ COIP.puedePedirIndultoDeNuevo d false = false := by
  simp [indultoVuelveATratarse, COIP.puedePedirIndultoDeNuevo, h]

/-! ## Arts. 97 y 101: efectos -/

/-- Qué queda después de cada decisión. -/
structure Efectos where
  extingueLaPena : Bool
  extingueAntecedentes : Bool
  extingueReparacionALaVictima : Bool
  deriving Repr, DecidableEq

/-- Art. 97: el indulto "no extingue la reparación integral a la víctima dispuesta en la sentencia
condenatoria y no supone la eliminación de los antecedentes penales". Puede ser perdón, conmutación
o rebaja; aquí se toma el perdón. -/
def efectosDelIndulto : Efectos := ⟨true, false, false⟩

/-- Art. 101: la amnistía "extingue el ejercicio de la acción penal, la pena y sus efectos
jurídicos", y "quedan cancelados todos los efectos de tal sentencia, inclusive los civiles". -/
def efectosDeLaAmnistia : Efectos := ⟨true, true, true⟩

/-- La víctima conserva la reparación con el indulto y, según el texto del Art. 101, la pierde con
la amnistía. -/
theorem la_amnistia_borra_lo_civil :
    efectosDelIndulto.extingueReparacionALaVictima = false ∧
      efectosDeLaAmnistia.extingueReparacionALaVictima = true := ⟨rfl, rfl⟩

end LeyesEcuador.FuncionLegislativa
