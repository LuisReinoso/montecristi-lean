import LeyesEcuador.Basico
import LeyesEcuador.CodigoTrabajo.Terminacion

/-!
# Contratos de grupo y de equipo (Código del Trabajo, Arts. 31, 32 y 34)

Autor: Daniel Sánchez

Cómo se reparte una remuneración única entre los integrantes de un grupo,
cuánto cuesta despedir a un integrante de un equipo y qué pasa con el tamaño
del equipo cuando alguien sale. Los Arts. 24 a 30 están derogados. El Art. 33
(jefe de equipo) solo define quién representa al equipo y no tiene regla
calculable.
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 31: trabajo de grupo -/

/-- Art. 31: "Si se fijare una remuneración única para el grupo, los
individuos tendrán derecho a sus remuneraciones según lo pactado, a falta de
convenio especial, según su participación en el trabajo." Con convenio rige lo
pactado; sin él, el reparto es proporcional a la participación. -/
def repartoDeGrupo (convenio : Option (List Centavos)) (remuneracionUnica : Centavos)
    (participaciones : List Nat) : List Centavos :=
  match convenio with
  | some pactado => pactado
  | none => repartir remuneracionUnica participaciones

/-- Sin convenio, el reparto no entrega más que la remuneración única. -/
theorem reparto_sin_convenio_no_excede (u : Centavos) (ps : List Nat) :
    (repartoDeGrupo none u ps).sum ≤ u :=
  repartir_sum_le u ps

/-- Art. 31: "Si un individuo se separare del grupo antes de la terminación del
trabajo, tendrá derecho a la parte proporcional de la remuneración que le
corresponda en la obra realizada." La parte es la fracción de obra realizada
sobre la obra total (I-72). -/
def partePorSalida (remuneracion : Centavos) (obraRealizada obraTotal : Nat) : Centavos :=
  remuneracion * obraRealizada / obraTotal

/-- Quien sale antes de terminar no cobra más que su remuneración completa. -/
theorem parte_por_salida_le (r : Centavos) {a t : Nat} (h : a ≤ t) :
    partePorSalida r a t ≤ r := by
  unfold partePorSalida
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm t r]
  exact Nat.mul_le_mul_left r h

/-- Quien cumple toda la obra cobra toda su remuneración. -/
theorem parte_por_salida_completa (r : Centavos) {t : Nat} (h : 0 < t) :
    partePorSalida r t t = r := by
  unfold partePorSalida
  exact Nat.mul_div_cancel r h

example : repartoDeGrupo none 1000 [1, 1] = [500, 500] := by decide
example : repartoDeGrupo (some [700, 300]) 1000 [1, 1] = [700, 300] := by decide
example : partePorSalida 1000 1 4 = 250 := by decide

/-! ## Art. 32: contrato de equipo -/

/-- Art. 32: "el empleador no podrá despedir a uno o más trabajadores del
equipo y, en caso de hacerlo, se considerará como despido de todo el grupo y
pagará las indemnizaciones correspondientes a todos y cada uno de sus
integrantes." Hay excepción en tres casos: "indisciplina o desobediencia
graves a los reglamentos internos legalmente aprobados", "falta de probidad o
conducta inmoral del trabajador" e "injurias graves irrogadas al empleador, su
cónyuge, conviviente en unión de hecho, ascendientes o descendientes o a su
representante". En ellos el empleador "notificará al jefe o representante del equipo para la sustitución
del trabajador". Sin causa grave se pagan tantas indemnizaciones como
integrantes; con causa grave, ninguna. -/
def indemnizacionesPorDespido (integrantes : Nat) (causaGrave : Bool) : Nat :=
  if causaGrave then 0 else integrantes

/-- Sin causa grave, despedir a uno es despedir a todos. -/
theorem despedir_a_uno_es_despedir_a_todos (n : Nat) :
    indemnizacionesPorDespido n false = n := rfl

/-- Con causa grave no hay despido sino sustitución. -/
theorem causa_grave_no_indemniza (n : Nat) : indemnizacionesPorDespido n true = 0 := rfl

/-- Lo que cuesta el despido de todo el equipo: la indemnización del Art. 188,
ya formalizada, de cada integrante. Cada uno trae su remuneración y sus días
de servicio. -/
def costoDespidoDelEquipo (integrantes : List (Centavos × Nat)) : Centavos :=
  (integrantes.map (fun m => indemnizacionDespido m.1 m.2)).sum

theorem le_sum_de_miembro {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

/-- Despedir a un integrante cuesta al menos lo que cuesta su propia
indemnización, y por lo general mucho más. -/
theorem costo_equipo_ge_individual (integrantes : List (Centavos × Nat)) {m : Centavos × Nat}
    (h : m ∈ integrantes) :
    indemnizacionDespido m.1 m.2 ≤ costoDespidoDelEquipo integrantes :=
  le_sum_de_miembro (List.mem_map.mpr ⟨m, h, rfl⟩)

/-! ## Art. 34: sustitución de trabajador -/

/-- Art. 34: "Si un trabajador dejare de pertenecer al equipo podrá ser
sustituido por otro, previa aceptación del empleador." Y: "Si el empleador
pusiere auxiliares o ayudantes a disposición del equipo, no se los
considerará miembros de éste." Recibe solo los miembros; los auxiliares no
cuentan. -/
def miembrosTrasSalida (miembros : Nat) (hayReemplazo aceptaElEmpleador : Bool) : Nat :=
  if hayReemplazo && aceptaElEmpleador then miembros else miembros - 1

/-- Con reemplazo aceptado, el equipo conserva su tamaño. -/
theorem reemplazo_aceptado_conserva (n : Nat) : miembrosTrasSalida n true true = n := rfl

/-- Sin la aceptación del empleador, el reemplazo no cuenta. -/
theorem reemplazo_sin_aceptacion (n : Nat) : miembrosTrasSalida n true false = n - 1 := rfl

example : miembrosTrasSalida 5 false true = 4 := by decide
example : indemnizacionesPorDespido 5 false = 5 := by decide

end LeyesEcuador.CodigoTrabajo
