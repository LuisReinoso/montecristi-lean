import LeyesEcuador.Ninez.ConaMedidasSocioeducativas

/-!
# Vida y disciplina en los centros de adolescentes infractores (Código de la Niñez y Adolescencia, Arts. 398 a 423)

Autor: Daniel Sánchez

Traslados (Art. 398), visitas (Arts. 408 a 412), faltas (Arts. 417 y 418), sanciones (Art. 419) y el
procedimiento para imponerlas (Art. 420).
-/

namespace LeyesEcuador.Ninez

/-! ## Art. 398: traslados -/

inductive CausaDeTraslado where
  | cercaniaFamiliar
  | enfermedadConPeligroDeMuerte
  | trastornoMental
  | seguridad
  | hacinamiento
  | otra
  deriving Repr, DecidableEq

/-- Art. 398: el traslado cabe por "Cercanía familiar"; "Padecimiento de una o varias enfermedades
por la que el adolescente corre peligro de muerte"; un trastorno mental, "para lo cual certificará
un psiquiatra con su informe"; "Seguridad del adolescente o del centro"; y "Condiciones de
hacinamiento". -/
def cabeTraslado (c : CausaDeTraslado) (informePsiquiatrico : Bool) : Bool :=
  match c with
  | .otra => false
  | .trastornoMental => informePsiquiatrico
  | _ => true

inductive ParteDelTraslado where
  | coordinador
  | adolescente
  | representante
  deriving Repr, DecidableEq

/-- Art. 398: "Solo el adolescente puede recurrir la decisión del traslado". Pedirlo pueden también
el coordinador y el representante legal. -/
def puedeRecurrirElTraslado (p : ParteDelTraslado) : Bool := p == .adolescente

/-! ## Arts. 408 a 412: visitas -/

/-- Art. 408: los adolescentes "Pueden negarse a recibir determinadas visitas". Art. 410: "Se
prohíbe las visitas en horas de la noche." Art. 411: "Está prohibido el ingreso de todo tipo de
armas, alcohol y sustancias catalogadas sujetas a fiscalización, teléfonos o equipos de
comunicación", y a quien lo intente se le detiene. -/
def visitaPermitida (enHorario deNoche enListaDeNoAutorizados llevaObjetoProhibido : Bool) : Bool :=
  enHorario && !deNoche && !enListaDeNoAutorizados && !llevaObjetoProhibido

/-- Art. 412: "Las personas mayores de dieciocho años, tienen derecho a la visita íntima de su
pareja." Desde los dieciocho cumplidos (I-1901). -/
def tieneDerechoAVisitaIntima (edad : Nat) : Bool := decide (18 ≤ edad)

theorem adolescentes_sin_visita_intima {e : Nat} (h : esAdolescente e = true) :
    tieneDerechoAVisitaIntima e = false := by
  simp only [esAdolescente, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [tieneDerechoAVisitaIntima, decide_eq_false_iff_not]
  omega

/-! ## Arts. 416 a 420: faltas y sanciones -/

/-- Las ocho faltas del Art. 417 y las diecinueve del Art. 418. -/
inductive FaltaDisciplinaria where
  | ponerEnRiesgoLaSeguridad
  | desobedecerOrdenMinima
  | inobservarElOrdenEnActividades
  | desobedecerHorarios
  | interferirConElConteo
  | transitarPorAreasDeSeguridad
  | descuidarElAseo
  | arrojarBasura
  | agredir
  | destruirInstalaciones
  | allanarOficinas
  | violentarCorrespondencia
  | desobedecerNormasDeSeguridad
  | lesionesLeves
  | participarEnRinas
  | obstaculizarRequisas
  | lanzarObjetosPeligrosos
  | obstruirCerraduras
  | conexionesPeligrosas
  | negociosIlicitos
  | desordenesColectivos
  | introducirObjetosNoAutorizados
  | inutilizarElCentro
  | amenazarOCoaccionar
  | resistirViolentamente
  | poseerHerramientasFueraDeAreas
  | negarseADiligencias
  deriving Repr, DecidableEq

/-- Art. 417: "Cometen faltas leves los adolescentes que incurran en cualquiera de los siguientes
actos", y nombra ocho. Art. 418: "Cometen faltas graves los adolescentes que incurran en cualquiera
de los siguientes actos", y nombra diecinueve. -/
def FaltaDisciplinaria.grave : FaltaDisciplinaria → Bool
  | .ponerEnRiesgoLaSeguridad | .desobedecerOrdenMinima | .inobservarElOrdenEnActividades
  | .desobedecerHorarios | .interferirConElConteo | .transitarPorAreasDeSeguridad
  | .descuidarElAseo | .arrojarBasura => false
  | _ => true

/-- Las únicas sanciones del Art. 419: "Amonestación", "Disculpa y reparación del daño causado en su
totalidad", "Restricción de las comunicaciones externas" y "Restricción de llamadas telefónicas". -/
inductive SancionDisciplinaria where
  | amonestacion
  | disculpaYReparacion
  | restriccionDeComunicaciones
  | restriccionDeLlamadas
  deriving Repr, DecidableEq

/-- Un procedimiento disciplinario. Las horas van desde la notificación hasta la audiencia. -/
structure ProcedimientoDisciplinario where
  notificadoConDocumentos : Bool
  horasHastaLaAudiencia : Nat
  adolescenteHabloAlFinal : Bool
  resueltoEnLaAudiencia : Bool
  constaPorEscrito : Bool
  denuncianteEnReserva : Bool
  deriving Repr

/-- Art. 420: "Luego de veinticuatro horas de la notificación, se convocará a audiencia en la que se
escuchará a las partes. El adolescente siempre será escuchado como última intervención." El
coordinador, "en la misma audiencia, resolverá y dejará constancia por escrito del hecho, la falta y
la sanción o absolución." Y: "No se hará público los nombres ni apellidos del denunciante".

Las veinticuatro horas son un mínimo para preparar la defensa, no un máximo (I-1925). -/
def procedimientoDisciplinarioValido (p : ProcedimientoDisciplinario) : Bool :=
  p.notificadoConDocumentos && decide (24 ≤ p.horasHastaLaAudiencia) && p.adolescenteHabloAlFinal &&
    p.resueltoEnLaAudiencia && p.constaPorEscrito && p.denuncianteEnReserva

/-- Una audiencia el mismo día de la notificación no vale. -/
example : procedimientoDisciplinarioValido ⟨true, 5, true, true, true, true⟩ = false ∧
    procedimientoDisciplinarioValido ⟨true, 24, true, true, true, true⟩ = true := by decide

/-! ## Art. 423: norma supletoria -/

/-- Art. 423: "Las normas contempladas en el Código Orgánico Integral Penal son supletorias a este
Libro en lo no previsto y en lo que sea pertinente." Con la regla propia en `cona`, la del COIP solo
entra si falta y es pertinente. -/
def reglaAplicable {α : Type} (cona coip : Option α) (pertinente : Bool) : Option α :=
  match cona with
  | some r => some r
  | none => if pertinente then coip else none

/-- La regla propia desplaza a la del COIP. Por eso el internamiento preventivo dura noventa días y
no el plazo de la prisión preventiva de adultos. -/
theorem regla_propia_primero {α : Type} (r : α) (c : Option α) (p : Bool) :
    reglaAplicable (some r) c p = some r := rfl

example : reglaAplicable (some 90) (some (COIP.plazoCaducidad (COIP.anios 7))) true = some 90 := rfl

end LeyesEcuador.Ninez
