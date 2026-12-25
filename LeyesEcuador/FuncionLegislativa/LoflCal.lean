import LeyesEcuador.FuncionLegislativa.LoflMayorias

/-!
# Consejo de Administración Legislativa (Ley Orgánica de la Función Legislativa, Arts. 13 a 15)

Autor: Daniel Sánchez

Quiénes integran el Consejo (CAL), con cuántos se instala, cuántos votos
necesita y con qué anticipación se lo convoca. El Consejo decide con cuatro votos
de siete, que son más de la mitad pero no "la mitad más uno" del Art. 8.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-- Art. 13: lo integra la Presidencia, "quien lo presidirá, dos vicepresidentas o
vicepresidentes y cuatro vocales". -/
def miembrosCal : Nat := 1 + 2 + 4

/-- Son los siete del Art. 122 de la Constitución. -/
theorem cal_es_el_organo_constitucional : miembrosCal = miembrosDirectiva := rfl

/-! ## Art. 15: quórum y votos -/

/-- Art. 15: "El quórum de instalación del Consejo de Administración Legislativa es de cuatro de sus
miembros." -/
def quorumCal (presentes : Nat) : Bool := decide (4 ≤ presentes)

/-- Los votos a favor, contando el dirimente: si hay empate y la Presidencia votó a favor, su voto
vale una vez más.

Art. 15: "En caso de empate, la Presidenta o el Presidente de la Asamblea Nacional tendrá voto
dirimente." La ley no dice si el voto dirimente suma para llegar a los cuatro (I-2604). -/
def votosConDirimente (favor contra : Nat) (dirimeAFavor : Bool) : Nat :=
  favor + if favor == contra && dirimeAFavor then 1 else 0

/-- Art. 15: "Sus decisiones se adoptarán con igual número de votos", es decir, con cuatro. -/
def decideCal (favor contra : Nat) (dirimeAFavor : Bool) : Bool :=
  quorumCal (favor + contra) && decide (4 ≤ votosConDirimente favor contra dirimeAFavor)

/-- Con el quórum justo de cuatro, solo se decide por unanimidad: el voto dirimente en un empate de
dos a dos lleva a tres. -/
theorem cal_quorum_justo_unanimidad (f c : Nat) (d : Bool) (hq : f + c = 4)
    (h : decideCal f c d = true) : f = 4 ∧ c = 0 := by
  simp only [decideCal, quorumCal, votosConDirimente, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  have h2 := h.2
  split at h2 <;> omega

/-- En un Consejo de siete, el voto dirimente solo cambia el resultado en el empate de tres a
tres. -/
theorem dirimente_solo_tres_a_tres (f c : Nat) (hn : f + c ≤ miembrosCal)
    (h : decideCal f c true = true) (h0 : decideCal f c false = false) : f = 3 ∧ c = 3 := by
  simp only [miembrosCal] at hn
  simp only [decideCal, quorumCal, votosConDirimente, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.false_eq_true, and_false,
    ite_false] at h h0
  have h2 := h.2
  split at h2 <;> omega

example : decideCal 3 3 true = true ∧ decideCal 3 3 false = false ∧ decideCal 2 2 true = false := by
  decide

/-- Cuatro de siete es más de la mitad, la mayoría absoluta de la Constitución. No llega a la
"mitad más uno" del Art. 8, que en siete es cinco: el Consejo decide con una regla propia. -/
theorem cuatro_de_siete :
    mayoriaAbsoluta 4 miembrosCal = true ∧ absolutaLofl 4 miembrosCal = false := by decide

/-! ## Art. 14: decisiones que nombran los cuatro votos -/

/-- Art. 14, numeral 7: modifica el orden del día "con el voto favorable de cuatro miembros".
Numeral 15: autoriza "con el voto favorable de al menos cuatro de sus miembros, la entrega de
información relativa a algún punto específico tratado durante las sesiones reservadas". Art. 15:
declara una sesión reservada "con el voto de al menos cuatro de sus integrantes". Estas reglas piden
cuatro votos de miembros y no mencionan el dirimente. -/
def cuatroVotosDelCal (votos : Nat) : Bool := decide (4 ≤ votos)

/-- Lo que se aprueba con esos cuatro votos es también una decisión del Consejo. -/
theorem cuatro_votos_deciden (f c : Nat) (d : Bool) (h : cuatroVotosDelCal f = true) :
    decideCal f c d = true := by
  simp only [cuatroVotosDelCal, decide_eq_true_eq] at h
  simp only [decideCal, quorumCal, votosConDirimente, Bool.and_eq_true, decide_eq_true_eq]
  split <;> omega

/-- Lo reservado sale con los mismos votos que lo reservó. -/
example : cuatroVotosDelCal 4 = true ∧ cuatroVotosDelCal 3 = false := by decide

/-! ## Art. 15: convocatoria -/

/-- Art. 15: se reúne por convocatoria de la Presidencia "o a solicitud de por lo menos cuatro de
sus integrantes". -/
def puedeReunirseCal (convocaPresidencia : Bool) (solicitantes : Nat) : Bool :=
  convocaPresidencia || decide (4 ≤ solicitantes)

/-- Quienes bastan para pedir la sesión bastan para el quórum y para decidir, aunque la Presidencia
no convoque ni vote. -/
theorem cuatro_gobiernan_el_cal :
    puedeReunirseCal false 4 = true ∧ quorumCal 4 = true ∧ decideCal 4 0 false = true := by decide

/-- Art. 15: las convocatorias ordinarias van "con al menos veinticuatro horas de anticipación a su
celebración y, de manera extraordinaria, con por lo menos tres horas de anticipación". -/
def convocatoriaCalValida (extraordinaria : Bool) (horasAntes : Nat) : Bool :=
  if extraordinaria then decide (3 ≤ horasAntes) else decide (24 ≤ horasAntes)

/-- Art. 15: los cambios del orden del día se piden "hasta con dos horas de anticipación a la hora
prevista en la convocatoria para su celebración". -/
def cambioDeOrdenCalATiempo (horasAntes : Nat) : Bool := decide (2 ≤ horasAntes)

/-- Toda convocatoria válida deja al menos una hora para pedir cambios: quien pide el cambio una
hora después de una convocatoria hecha a tiempo todavía llega. -/
theorem siempre_hay_una_hora_para_cambios (e : Bool) (h : Nat)
    (hv : convocatoriaCalValida e h = true) : cambioDeOrdenCalATiempo (h - 1) = true := by
  cases e <;> simp [convocatoriaCalValida, cambioDeOrdenCalATiempo] at * <;> omega

/-- En una sesión extraordinaria convocada con el mínimo de tres horas, a las dos horas ya es tarde.
-/
example : convocatoriaCalValida true 3 = true ∧ cambioDeOrdenCalATiempo (3 - 2) = false := by decide

/-- Art. 129: en el Consejo "Los cambios de orden del día en estos casos se presentarán con el apoyo
de una legisladora o legislador integrante", y los del Consejo y de las comisiones, "hasta doce y
dos horas de anticipación previo a la hora de instalación de la sesión, respectivamente". Leído en
ese orden, son doce para el Consejo y dos para una comisión (I-2633). -/
def cambioDeOrdenArt129 (enElConsejo : Bool) (horasAntes : Nat) : Bool :=
  if enElConsejo then decide (12 ≤ horasAntes) else decide (2 ≤ horasAntes)

/-- Los Arts. 15 y 129 no piden lo mismo al Consejo: entre dos y once horas antes de la sesión, el
cambio llega a tiempo con el primero y tarde con el segundo. -/
theorem art15_y_art129_no_coinciden (h : Nat) (h1 : 2 ≤ h) (h2 : h ≤ 11) :
    cambioDeOrdenCalATiempo h = true ∧ cambioDeOrdenArt129 true h = false := by
  have : ¬ 12 ≤ h := by omega
  simp [cambioDeOrdenCalATiempo, cambioDeOrdenArt129, h1, this]

/-- Con doce horas, nadie podría pedir cambios en una sesión extraordinaria convocada con el mínimo
de tres. -/
example : convocatoriaCalValida true 3 = true ∧ cambioDeOrdenArt129 true 3 = false := by decide

/-- Art. 20, numeral 10: la Secretaría avisa "por lo menos con veinticuatro horas de anticipación,
las convocatorias para las sesiones ordinarias y tres horas de antelación para las sesiones
extraordinarias". -/
def avisoSecretariaCal (extraordinaria : Bool) : Nat := if extraordinaria then 3 else 24

/-- El aviso de la Secretaría y la convocatoria del Art. 15 usan los mismos mínimos. -/
theorem aviso_coincide_con_convocatoria (e : Bool) (h : Nat) :
    convocatoriaCalValida e h = decide (avisoSecretariaCal e ≤ h) := by
  cases e <;> rfl

end LeyesEcuador.FuncionLegislativa
