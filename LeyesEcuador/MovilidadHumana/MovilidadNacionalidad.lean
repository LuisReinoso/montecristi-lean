import LeyesEcuador.MovilidadHumana.MovilidadNaturalizacion

/-!
# Suspensión, negativa, renuncia y nulidad de la naturalización (Ley Orgánica de Movilidad Humana, Arts. 77C y 79 a 81A)

Autor: Daniel Sánchez

Qué procesos detienen un trámite de naturalización y cuándo se archiva, por qué se niega la carta, quién puede
renunciar a la nacionalidad y cuándo se anula una carta ya concedida.

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025. La causal del Art. 79, numeral 2, perdió en 2025 el límite de cinco años de pena
(ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

open Constitucion

/-! ## Art. 77C: suspensión y archivo -/

/-- Las cinco circunstancias que suspenden el proceso. -/
inductive CausaDeSuspension where
  /-- Cesación, cancelación o revocatoria del refugio. -/
  | finDelRefugio
  | alertaInternacional
  | expulsion
  | deportacion
  | procesoPenal
  deriving DecidableEq, Repr

/-- En qué quedó cada proceso. -/
inductive ResultadoDelProceso where
  | pendiente
  /-- Se resolvió contra la persona: perdió el refugio, fue detenida por la orden internacional, se dictó la
  expulsión o la deportación, o tiene condena ejecutoriada. -/
  | adverso (conPenaPrivativaDeLibertad : Bool)
  | favorable
  deriving DecidableEq, Repr

inductive EstadoDelTramite where
  | continua
  | suspendido
  | archivado
  deriving DecidableEq, Repr

/-- Si un proceso terminado lleva al archivo. En el proceso penal, el Art. 77C pide que "se dicta sentencia
condenatoria ejecutoriada con pena privativa de libertad"; en los demás basta la resolución adversa. -/
def llevaAlArchivo : CausaDeSuspension × ResultadoDelProceso → Bool
  | (.procesoPenal, .adverso conPena) => conPena
  | (_, .adverso _) => true
  | _ => false

/-- Art. 77C: "La suspensión se mantendrá mientras subsistan las circunstancias que la provocan". Si uno de los
procesos termina mal para la persona, "la autoridad de movilidad humana resolverá el archivo definitivo del
expediente de naturalización". -/
def estadoDelTramite (procesos : List (CausaDeSuspension × ResultadoDelProceso)) : EstadoDelTramite :=
  if procesos.any llevaAlArchivo then .archivado
  else if procesos.any (fun p => p.2 == .pendiente) then .suspendido
  else .continua

/-- Un proceso que termina bien no deja huella: el trámite sigue. -/
theorem favorable_continua (c : CausaDeSuspension) : estadoDelTramite [(c, .favorable)] = .continua := by
  cases c <;> decide

/-- Una condena penal sin pena privativa de libertad no lleva al archivo por el Art. 77C. Si es por un delito,
niega la carta por el Art. 79. -/
example : estadoDelTramite [(.procesoPenal, .adverso false)] = .continua ∧
    estadoDelTramite [(.procesoPenal, .adverso true)] = .archivado ∧
    estadoDelTramite [(.procesoPenal, .pendiente)] = .suspendido := by decide

/-! ## Art. 79: improcedencia -/

/-- Art. 79: no se concede la carta por "No cumplir con los requisitos previstos en esta Ley", por "Haber recibido
sentencia condenatoria ejecutoriada" por crímenes del Estatuto de Roma, "por cualquier delito previsto en la Ley
ecuatoriana" o por tráfico de sustancias sujetas a fiscalización, y por "Ser considerado una amenaza o riesgo para
la seguridad interna según la información que dispone el Estado ecuatoriano". -/
def cartaImprocedente (cumpleRequisitos condenaEjecutoriadaPorDelito amenaza : Bool) : Bool :=
  !cumpleRequisitos || condenaEjecutoriadaPorDelito || amenaza

/-- La regla anterior a la ley del R.O.-7S. 151, que solo contaba delitos con pena "superior a cinco años". Se
guarda para comparar (Art. 79). -/
def cartaImprocedenteAntes (cumpleRequisitos condenaEjecutoriada amenaza : Bool) (diasDePenaDelDelito : Nat) :
    Bool :=
  !cumpleRequisitos || (condenaEjecutoriada && decide (diasDeAnios 5 < diasDePenaDelDelito)) || amenaza

/-- La reforma de 2025 es más estricta: todo lo que antes impedía la carta la impide hoy. -/
theorem reforma_mas_estricta (r c a : Bool) (d : Nat) (h : cartaImprocedenteAntes r c a d = true) :
    cartaImprocedente r c a = true := by
  revert h
  cases r <;> cases c <;> cases a <;> simp [cartaImprocedenteAntes, cartaImprocedente]

/-- Y hay casos nuevos: una condena por un delito con pena de un año. -/
example : cartaImprocedenteAntes true true false 365 = false ∧ cartaImprocedente true true false = true := by
  decide

/-! ## Art. 80: renuncia -/

/-- Art. 80: pueden renunciar "las personas que han adquirido la misma por naturalización y quienes han adquirido
la nacionalidad por adopción o por naturalización de sus padres, una vez que hayan cumplido dieciocho años,
siempre y cuando la persona renunciante no se convierta en persona apátrida". "La renuncia a la nacionalidad
deberá ser manifestada de forma expresa."

La edad se pide para todas las vías (I-3114). -/
def puedeRenunciar (p : Persona) (declaracionExpresa : Bool) : Bool :=
  !porNacimiento p && porNaturalizacion p && decide (18 ≤ p.edad) && p.otraNacionalidad && declaracionExpresa

/-- Art. 80: "La nacionalidad ecuatoriana por nacimiento no es susceptible de renuncia, conforme lo establece la
Constitución de la República." -/
theorem nacimiento_no_renuncia (p : Persona) (d : Bool) (h : porNacimiento p = true) :
    puedeRenunciar p d = false ∧ ecuatoriano { p with renuncioExpresamente := true } = true :=
  ⟨by simp [puedeRenunciar, h], nacimiento_no_se_renuncia p h⟩

/-- Quien puede renunciar por la ley deja de ser ecuatoriano según la Constitución, y le queda otra
nacionalidad. -/
theorem renuncia_valida (p : Persona) (d : Bool) (h : puedeRenunciar p d = true) :
    ecuatoriano { p with renuncioExpresamente := true } = false ∧ p.otraNacionalidad = true := by
  simp only [puedeRenunciar, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨renuncia_naturalizado p h.1.1.1.1, h.1.2⟩

example : puedeRenunciar { cartaNaturalizacion := true, edad := 40, otraNacionalidad := false } true = false ∧
    puedeRenunciar { adoptadaMenor := true, edad := 18, otraNacionalidad := true } true = true ∧
    puedeRenunciar { adoptadaMenor := true, edad := 17, otraNacionalidad := true } true = false := by decide

/-! ## Arts. 81 y 81A: nulidad y lesividad -/

/-- Art. 81: "previa acción de lesividad", la naturalización se declara nula "cuando esta haya sido otorgada sobre
la base de ocultación de hechos relevantes, documentos falsos o el cometimiento de fraude a la ley en el
procedimiento de concesión".

Art. 81A: no se puede declarar lesivo el acto de quienes, "previo a obtener la carta de naturalización, hayan sido
reconocidas como apátridas" ni de quienes "hayan renunciado a su nacionalidad de origen" para obtenerla. -/
def cartaAnulable (ocultacionOFalsedadOFraude accionDeLesividad fueApatrida renuncioAlOrigen : Bool) : Bool :=
  ocultacionOFalsedadOFraude && accionDeLesividad && !fueApatrida && !renuncioAlOrigen

/-- Los dos casos protegidos son los de quien quedaría sin ninguna nacionalidad: ni siquiera el fraude anula su
carta. -/
theorem carta_protegida (f l r a : Bool) : cartaAnulable f l true r = false ∧ cartaAnulable f l a true = false := by
  simp [cartaAnulable]

end LeyesEcuador.MovilidadHumana
