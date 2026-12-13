import LeyesEcuador.Basico
import LeyesEcuador.LOSEP.Ingreso
import LeyesEcuador.LOSEP.Nepotismo
import LeyesEcuador.LOSEP.OrganizacionYHuelga

/-!
# Ámbito, caución, prohibiciones, planificación y carrera (LOSEP, Arts. 3, 21, 24, 56, 67, 83 y 116)

Autor: Daniel Sánchez

El círculo de parientes de las prohibiciones del Art. 24, literal j, y del Art.
116 es el mismo del nepotismo (`Nepotismo.lean`). La prohibición de suspender
el trabajo se conecta con la huelga legal de `OrganizacionYHuelga.lean`, y las
exclusiones de la carrera del Art. 83 con las del derecho de organización.
-/

namespace LeyesEcuador.LOSEP

/-! ## Art. 3: ámbito -/

/-- Art. 3: las escalas de los gobiernos autónomos descentralizados "no
excederán los techos y pisos para cada puesto o grupo ocupacional establecidos
por el Ministerio del Trabajo, en ningún caso el piso será inferior a un
salario básico unificado del trabajador privado en general." -/
def remuneracionDeGADValida (remuneracion piso techo salarioBasico : Centavos) : Bool :=
  decide (max piso salarioBasico ≤ remuneracion) && decide (remuneracion ≤ techo)

example : remuneracionDeGADValida (usd 400) (usd 350) (usd 900) (usd 470) = false := by decide
example : remuneracionDeGADValida (usd 500) (usd 350) (usd 900) (usd 470) = true := by decide

/-- Art. 3: entran al ámbito las corporaciones, fundaciones y sociedades "cuya
participación en el capital o patrimonio esté compuesto por más del cincuenta
por ciento por aporte de las instituciones del Estado". -/
def entidadEnElAmbito (porcentajePublico : Nat) : Bool := decide (50 < porcentajePublico)

/-- Una entidad con exactamente la mitad de aporte público cuenta para la mora
del Art. 9, pero no entra al ámbito del Art. 3. -/
theorem mitad_publica_art3_vs_art9 :
    entidadEnElAmbito 50 = false ∧ entidadCuentaParaLaMora 50 = true := ⟨rfl, rfl⟩

theorem ambito_dentro_de_mora (p : Nat) (h : entidadEnElAmbito p = true) :
    entidadCuentaParaLaMora p = true := by
  simp only [entidadEnElAmbito, entidadCuentaParaLaMora, decide_eq_true_eq] at h ⊢
  omega

/-! ## Art. 21: caución -/

/-- Art. 21: quienes "desempeñen funciones de recepción, inversión, control,
administración y custodia de recursos públicos, tienen obligación de prestar
caución a favor de las respectivas instituciones del Estado, en forma previa a
asumir el puesto." -/
def puedeAsumirSegunCaucion (manejaRecursosPublicos caucionRendida : Bool) : Bool :=
  !manejaRecursosPublicos || caucionRendida

/-- Art. 21: no podrán rendir caución a favor de otros servidores las
autoridades que enumera el segundo inciso (Presidente, ministros, jueces,
asambleístas, alcaldes y demás). -/
def puedeRendirCaucionPorOtro (autoridadDelSegundoInciso : Bool) : Bool :=
  !autoridadDelSegundoInciso

/-! ## Art. 24 y Art. 116: prohibiciones -/

/-- Art. 24, literal j: se prohíbe obtener beneficios para "su cónyuge o
conviviente en unión de hecho legalmente reconocida, sus parientes hasta el
cuarto grado de consanguinidad o segundo de afinidad." El Art. 116 usa el mismo
círculo para los obsequios. -/
def beneficiarioProhibido : Vinculo → Bool
  | .conyuge => true
  | .unionDeHecho => true
  | v => parienteHasta 4 2 v

/-- El círculo del Art. 24, literal j, y del Art. 116 es el del nepotismo del
Art. 6. -/
theorem beneficiario_igual_nepotismo (v : Vinculo) :
    beneficiarioProhibido v = vinculoDeNepotismo v := by
  cases v <;> rfl

/-- Art. 116: el servidor que reciba de particulares pagos "por el cumplimiento
de sus deberes oficiales" o acepte beneficios para sí o para sus parientes
"será destituido con apego a la ley, previo el sumario administrativo
correspondiente". `paraSiMismo` cubre al propio servidor. -/
def destitucionPorDadiva (recibioPago paraSiMismo : Bool) (beneficiario : Vinculo)
    (sumario : Bool) : Bool :=
  recibioPago && (paraSiMismo || beneficiarioProhibido beneficiario) && sumario

/-- Un obsequio a un primo hermano lleva a la destitución; a un sobrino nieto
(quinto grado), no por esta vía. -/
example : destitucionPorDadiva true false (.consanguinidad 4) true = true := by decide
example : destitucionPorDadiva true false (.consanguinidad 5) true = false := by decide

/-- Art. 24, literal h: se prohíbe "Paralizar a cualquier título los servicios
públicos". Literal n: se prohíbe "Suspender el trabajo, salvo el caso de huelga
declarada de conformidad con las causales, requisitos, procedimiento y las
condiciones previstas en la Constitución de la República y esta Ley." -/
def suspensionProhibida (paralizaElServicio huelgaLegal : Bool) : Bool :=
  paralizaElServicio || !huelgaLegal

/-- Una huelga que no es ilegal según `innumerado-tras-49-23` no paraliza el
servicio, así que la suspensión no cae en los literales h ni n. -/
theorem huelga_legal_permitida (h : HechosDeLaHuelga) (hl : huelgaIlegal h = false) :
    suspensionProhibida h.paralizoElServicio (!huelgaIlegal h) = false := by
  simp only [huelgaIlegal, Bool.or_eq_false_iff] at hl
  simp [suspensionProhibida, huelgaIlegal, hl]

/-- Art. 24, literal m: se prohíbe "Negar las vacaciones injustificadamente a
las servidoras y servidores públicos". -/
def negativaDeVacacionesProhibida (negadas justificadas : Bool) : Bool := negadas && !justificadas

/-! ## Art. 56: planificación del talento humano -/

/-- Art. 56: la planificación institucional "se presentará treinta días
posteriores a la expedición de las Directrices Presupuestarias". Se lee como
plazo máximo (I-915). -/
def planificacionEnPlazo (diasDesdeLasDirectrices : Nat) : Bool :=
  decide (diasDesdeLasDirectrices ≤ 30)

/-- Quién aprueba la planificación del talento humano. -/
inductive AprobacionDeLaPlanificacion where
  | ministerioDelTrabajo
  | organoLegislativoDelGAD
  | noAplica
  deriving Repr, DecidableEq

/-- Clase de entidad, para el Art. 56. -/
inductive EntidadPublica where
  | general
  | gobiernoAutonomo
  /-- Fuerzas Armadas y Policía Nacional, universidades y escuelas
  politécnicas, empresas públicas. -/
  | excluida
  deriving Repr, DecidableEq

/-- Art. 56: "Esta norma no se aplicará a los miembros activos de las Fuerzas
Armadas y Policía Nacional, Universidades y Escuelas Politécnicas Públicas y a
las entidades sujetas al ámbito de la Ley Orgánica de Empresas Públicas." Los
gobiernos autónomos someten la suya "a su respectivo órgano legislativo." -/
def aprobacionDeLaPlanificacion : EntidadPublica → AprobacionDeLaPlanificacion
  | .general => .ministerioDelTrabajo
  | .gobiernoAutonomo => .organoLegislativoDelGAD
  | .excluida => .noAplica

/-! ## Art. 67: designación del ganador -/

/-- Art. 67: "La designación se hará en base a los mejores puntajes que hayan
obtenido en el concurso." La persona designada tiene un puntaje que ningún otro
supera. -/
def designacionValida (puntajeDesignado : Nat) (puntajes : List Nat) : Bool :=
  puntajes.all (· ≤ puntajeDesignado)

example : designacionValida 92 [85, 92, 70] = true := by decide
example : designacionValida 85 [85, 92, 70] = false := by decide

/-! ## Art. 83: exclusiones de la carrera -/

/-- Art. 83: excluidos de la carrera, entre otros, los de dirección política y
administrativa (a), "Las o los que ejerzan funciones con nombramiento a período
fijo por mandato legal" (b), "Las o los dignatarios elegidos por votación
popular" (c), las Fuerzas Armadas y la Policía (g), los de libre nombramiento
y remoción (h) y los cuerpos colegiados (j). El contrato ocasional no está en
la lista; el Art. 58 lo deja fuera de la carrera mientras dure. -/
def excluidaPorElArt83 : Condicion → Bool
  | .carrera => false
  | .contratoOcasional => false
  | _ => true

/-- Las exclusiones del Art. 83 están todas en las del derecho de organización. -/
theorem excluida_de_carrera_no_se_organiza (c : Condicion) (h : excluidaPorElArt83 c = true) :
    puedeOrganizarse c = false := by
  cases c <;> simp_all [excluidaPorElArt83, puedeOrganizarse]

/-- El derecho de organización es solo de la carrera. -/
theorem organizacion_solo_carrera (c : Condicion) : puedeOrganizarse c = true ↔ c = .carrera := by
  cases c <;> simp [puedeOrganizarse]

/-- Art. 83: la servidora o servidor de carrera que ocupe un puesto de los
literales a o b "perderá su condición de carrera y podrá ser libremente
removido, salvo que se desempeñe por encargo, subrogación o nombramiento
provisional." -/
def pierdeLaCarrera (ocupaPuestoAoB encargoSubrogacionOProvisional : Bool) : Bool :=
  ocupaPuestoAoB && !encargoSubrogacionOProvisional

/-- Art. 83: los excluidos "no estarán sujetos a los procesos de evaluación de
desempeño determinados en esta Ley". -/
def sujetoAEvaluacionDeLaLey (c : Condicion) : Bool := !excluidaPorElArt83 c

end LeyesEcuador.LOSEP
