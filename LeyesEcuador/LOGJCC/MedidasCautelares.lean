import LeyesEcuador.LOGJCC.NormasComunes

/-!
# Medidas cautelares (LOGJCC, Arts. 26, 27, 32, 33, 35 y 37)

Autor: Daniel Sánchez

Cuándo proceden las medidas cautelares, cuándo no, qué medidas no se pueden ordenar, y cuándo
se revocan. Los hechos (si hay amenaza, si el daño sería irreversible) se reciben ya
calificados por el juez.
-/

namespace LeyesEcuador.LOGJCC

/-! ## Art. 26: qué medidas se pueden ordenar -/

/-- Las medidas que nombra el Art. 26, y cualquier otra. -/
inductive MedidaCautelar where
  | comunicacionInmediata
  | suspensionProvisionalDelActo
  | vigilanciaPolicial
  | visitaAlLugar
  | privativaDeLibertad
  | otra
  deriving Repr, DecidableEq

/-- Art. 26: "En ningún caso se podrán ordenar medidas privativas de la libertad." La lista del
artículo es de ejemplos ("tales como"): cualquier otra medida adecuada es admisible. -/
def medidaAdmisible (m : MedidaCautelar) : Bool := m != .privativaDeLibertad

theorem privativa_nunca (m : MedidaCautelar) :
    medidaAdmisible m = false ↔ m = .privativaDeLibertad := by
  cases m <;> simp [medidaAdmisible]

/-! ## Art. 27: requisitos e improcedencia -/

/-- Lo que el juez sabe de una petición de medidas cautelares. -/
structure PeticionCautelar where
  /-- Ya se viola un derecho. -/
  violacion : Bool
  /-- Hay una amenaza inminente de violarlo. -/
  amenazaInminente : Bool
  danoIrreversible : Bool
  intensidadOFrecuencia : Bool
  medidasEnViaAdministrativaUOrdinaria : Bool
  ejecucionDeOrdenJudicial : Bool
  enAccionExtraordinariaDeProteccion : Bool
  /-- Se dirige contra otra medida cautelar por el mismo hecho (Art. 37). -/
  contraOtraMedidaPorElMismoHecho : Bool
  deriving Repr

/-- Art. 27: "Se considerará grave cuando pueda ocasionar daños irreversibles o por la
intensidad o frecuencia de la violación." -/
def amenazaGrave (p : PeticionCautelar) : Bool := p.danoIrreversible || p.intensidadOFrecuencia

/-- Art. 27: las medidas "procederán cuando la jueza o juez tenga conocimiento de un hecho por
parte de cualquier persona que amenace de modo inminente y grave con violar un derecho o viole
un derecho." La gravedad se exige a la amenaza, no a la violación ya ocurrida (I-1104). -/
def requisitosCautelares (p : PeticionCautelar) : Bool :=
  p.violacion || (p.amenazaInminente && amenazaGrave p)

/-- Art. 27: "No procederán cuando existan medidas cautelares en las vías administrativas u
ordinarias, cuando se trate de ejecución de órdenes judiciales o cuando se interpongan en la
acción extraordinaria de protección de derechos." Art. 37: "No se podrá interponer una medida
cautelar contra otra medida cautelar por el mismo hecho violatorio o amenaza a los derechos." -/
def improcedenteCautelar (p : PeticionCautelar) : Bool :=
  p.medidasEnViaAdministrativaUOrdinaria || p.ejecucionDeOrdenJudicial
    || p.enAccionExtraordinariaDeProteccion || p.contraOtraMedidaPorElMismoHecho

def procedeCautelar (p : PeticionCautelar) : Bool :=
  requisitosCautelares p && !improcedenteCautelar p

/-- Ninguna causal de improcedencia se salva con una violación grave. -/
theorem improcedencia_prevalece (p : PeticionCautelar) (h : improcedenteCautelar p = true) :
    procedeCautelar p = false := by
  simp [procedeCautelar, h]

/-- Una amenaza que no es grave no basta. -/
theorem amenaza_leve_no_basta (p : PeticionCautelar) (hv : p.violacion = false)
    (hg : amenazaGrave p = false) : procedeCautelar p = false := by
  simp [procedeCautelar, requisitosCautelares, hv, hg]

/-- En la acción extraordinaria de protección nunca hay medidas cautelares. -/
theorem sin_cautelares_en_la_extraordinaria (p : PeticionCautelar)
    (h : p.enAccionExtraordinariaDeProteccion = true) : procedeCautelar p = false :=
  improcedencia_prevalece p (by simp [improcedenteCautelar, h])

/-- Toda medida que la ley permite cabe en el Art. 87 de la Constitución: hay una violación o una
amenaza. -/
theorem cautelar_legal_es_constitucional (p : PeticionCautelar) (c : Bool)
    (h : procedeCautelar p = true) :
    Constitucion.cautelarConstitucional p.violacion p.amenazaInminente c = true := by
  simp only [procedeCautelar, requisitosCautelares, Constitucion.cautelarConstitucional,
    Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  exact h.1.imp id And.left

/-- La ley pide más que la Constitución: el Art. 87 habla de "amenaza" sin calificarla, y el
Art. 27 de la ley la exige inminente y grave. Una amenaza inminente que no es grave cabe en el
primero y no en el segundo. -/
theorem ley_mas_exigente_con_la_amenaza :
    ∃ p : PeticionCautelar,
      Constitucion.cautelarConstitucional p.violacion p.amenazaInminente false = true ∧
        procedeCautelar p = false :=
  ⟨⟨false, true, false, false, false, false, false, false⟩, by decide⟩

/-- Una amenaza inminente de daño irreversible, sin otra vía, procede. -/
example : procedeCautelar ⟨false, true, true, false, false, false, false, false⟩ = true := by
  decide

/-! ## Arts. 32 y 33: petición y resolución -/

/-- Art. 33: "No se exigirán pruebas para ordenar estas medidas ni tampoco se requiere
notificación formal a las personas o instituciones involucradas." Art. 32: en la petición
conjunta con una garantía "no se requerirá la calificación del requerimiento para que proceda
la orden de medidas cautelares". La decisión depende solo de la petición: ni las pruebas ni la
notificación ni la calificación de la demanda son parámetros. -/
def ordenaCautelar (p : PeticionCautelar) (_hayPruebas _notificado _demandaCalificada : Bool) :
    Bool :=
  procedeCautelar p

theorem sin_pruebas_igual (p : PeticionCautelar) (a b c a' b' c' : Bool) :
    ordenaCautelar p a b c = ordenaCautelar p a' b' c' := rfl

/-! ## Art. 35: revocatoria -/

/-- Art. 35: "La revocatoria de las medidas cautelares procederá sólo cuando se haya evitado o
interrumpido la violación de derechos, hayan cesado los requisitos previstos en esta ley o se
demuestre que no tenían fundamento." Además: "Para que proceda la revocatoria, la institución o
persona a quien se haya delegado o las partes, deberán informar a la jueza o juez sobre la
ejecución de las medidas." -/
def procedeRevocatoria (violacionEvitadaOInterrumpida cesaronLosRequisitos sinFundamento
    informaronLaEjecucion : Bool) : Bool :=
  (violacionEvitadaOInterrumpida || cesaronLosRequisitos || sinFundamento)
    && informaronLaEjecucion

/-- Sin informe sobre la ejecución no hay revocatoria. -/
theorem sin_informe_no_se_revoca (a b c : Bool) : procedeRevocatoria a b c false = false := by
  simp [procedeRevocatoria]

/-- Art. 35: el auto que niega la revocatoria "podrá ser apelado en el término de tres días." -/
def diasParaApelarLaNegativaDeRevocatoria : Nat := 3

/-- La orden de medidas cautelares no se apela (Art. 33), pero la negativa a revocarlas sí, y
en el mismo número de días que la sentencia (Art. 24). -/
theorem negativa_de_revocatoria_apelable :
    apelable .resolucionDeMedidasCautelares = false
      ∧ diasParaApelarLaNegativaDeRevocatoria = diasHabilesParaApelar := ⟨rfl, rfl⟩

end LeyesEcuador.LOGJCC
