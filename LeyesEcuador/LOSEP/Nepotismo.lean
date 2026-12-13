import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.ServicioPublico

/-!
# Nepotismo, inhabilidades y pluriempleo (LOSEP, Arts. 6, 7, 8, 10 a 13 y 117)

Autor: Daniel Sánchez

El parentesco se describe por su línea y su grado. La LOSEP usa casi siempre
el mismo límite: hasta el cuarto grado de consanguinidad y el segundo de
afinidad, más el cónyuge y el conviviente en unión de hecho. Los grados se
reciben ya contados según el Código Civil.

El Art. 10 repite la lista de delitos del Art. 233 de la Constitución, y el
Art. 12 desarrolla el Art. 230.1: los dos se prueban contra
`ServicioPublico.lean`. El Art. 12 admite más excepciones que el Art. 230.1
(I-904).
-/

namespace LeyesEcuador.LOSEP

open Constitucion

/-! ## Parentesco -/

/-- Vínculo de una persona con la autoridad. -/
inductive Vinculo where
  | conyuge
  | unionDeHecho
  /-- Pariente por consanguinidad, con su grado. -/
  | consanguinidad (grado : Nat)
  /-- Pariente por afinidad, con su grado. -/
  | afinidad (grado : Nat)
  /-- Sin parentesco. -/
  | ninguno
  deriving Repr, DecidableEq

/-- Parientes hasta el grado `c` de consanguinidad y el grado `a` de afinidad,
contados desde el primer grado. No incluye al cónyuge. -/
def parienteHasta (c a : Nat) : Vinculo → Bool
  | .consanguinidad g => decide (1 ≤ g ∧ g ≤ c)
  | .afinidad g => decide (1 ≤ g ∧ g ≤ a)
  | _ => false

/-- Art. 6: se prohíbe a la autoridad nominadora contratar "a sus parientes
comprendidos hasta el cuarto grado de consanguinidad y segundo de afinidad, a
su cónyuge o con quien mantenga unión de hecho." -/
def vinculoDeNepotismo : Vinculo → Bool
  | .conyuge => true
  | .unionDeHecho => true
  | v => parienteHasta 4 2 v

/-- Un primo hermano (cuarto grado) está comprendido; su hijo (quinto) no. -/
example : vinculoDeNepotismo (.consanguinidad 4) = true := by decide
example : vinculoDeNepotismo (.consanguinidad 5) = false := by decide
/-- Un cuñado (segundo de afinidad) está comprendido; el tercero de afinidad no. -/
example : vinculoDeNepotismo (.afinidad 2) = true := by decide
example : vinculoDeNepotismo (.afinidad 3) = false := by decide

/-- Ampliar los grados nunca saca a nadie de la prohibición. -/
theorem parienteHasta_monotono {c c' a a' : Nat} (hc : c ≤ c') (ha : a ≤ a') (v : Vinculo)
    (h : parienteHasta c a v = true) : parienteHasta c' a' v = true := by
  cases v <;> simp_all [parienteHasta] <;> omega

/-! ## Art. 6: prohibición de nepotismo -/

/-- Quién hace el nombramiento respecto de quien es nombrado. -/
structure Designacion where
  /-- Vínculo con la autoridad nominadora (o con la delegada, o con un
  miembro del cuerpo colegiado de la institución). -/
  vinculo : Vinculo
  /-- El nombramiento es en la misma entidad. -/
  mismaEntidad : Bool
  /-- La persona es servidora de carrera nombrada antes de la elección y
  posesión de la autoridad. -/
  carreraAnteriorALaAutoridad : Bool
  deriving Repr, DecidableEq

/-- Art. 6: se prohíbe "designar, nombrar, posesionar y/o contratar en la
misma entidad" a los parientes señalados. "La prohibición señalada se
extiende a los parientes de los miembros de cuerpos colegiados o directorios
de la respectiva institución." Y: "Se exceptúa a las servidoras y servidores
de carrera que mantengan una relación de parentesco con las autoridades,
siempre y cuando éstas hayan sido nombradas con anterioridad a la elección y
posesión de la autoridad nominadora." El texto pone la excepción en el inciso
de la delegación; el modelo la aplica a toda designación (I-905). -/
def esNepotismo (d : Designacion) : Bool :=
  vinculoDeNepotismo d.vinculo && d.mismaEntidad && !d.carreraAnteriorALaAutoridad

/-- Sin parentesco no hay nepotismo. -/
theorem sin_vinculo_sin_nepotismo (m c : Bool) : esNepotismo ⟨.ninguno, m, c⟩ = false := by
  simp [esNepotismo, vinculoDeNepotismo, parienteHasta]

/-- Art. 6: si al posesionarse la autoridad sus parientes trabajan con
contratos ocasionales o civiles, "los contratos seguirán vigentes hasta la
culminación de su plazo y la autoridad nominadora estará impedida de
renovarlos. Los cargos de libre nombramiento y remoción se darán por
concluidos al momento de la posesión". -/
inductive EfectoDeLaPosesion where
  | sigueHastaElPlazoSinRenovar
  | concluye
  | sinEfecto
  deriving Repr, DecidableEq

/-- Qué pasa con el puesto de un pariente cuando se posesiona la autoridad. -/
def efectoDeLaPosesion (vinculo : Vinculo) (esContrato esLibreNombramiento : Bool) :
    EfectoDeLaPosesion :=
  if !vinculoDeNepotismo vinculo then .sinEfecto
  else if esLibreNombramiento then .concluye
  else if esContrato then .sigueHastaElPlazoSinRenovar
  else .sinEfecto

/-- Art. 6: "En ningún caso se podrá contratar asesoras o asesores que tengan
parentesco, dentro de cuarto grado de consanguinidad o segundo de afinidad,
con la servidora o el servidor público al cual deban prestar sus servicios de
asesoría." Aquí el texto no nombra al cónyuge. -/
def asesorProhibido (v : Vinculo) : Bool := parienteHasta 4 2 v

/-- Art. 6: no pueden ser jefes de misión diplomática "el cónyuge o parientes
hasta el cuarto grado de consanguinidad y segundo de afinidad del Presidente
de la República o Vicepresidente de la República, salvo que se trate de
diplomáticos de carrera que hayan sido nombrados con anterioridad a la
posesión". -/
def jefeDeMisionProhibido (v : Vinculo) (diplomaticoDeCarreraAnterior : Bool) : Bool :=
  (v == .conyuge || parienteHasta 4 2 v) && !diplomaticoDeCarreraAnterior

/-- Todo asesor prohibido por parentesco cae también en la prohibición
general. -/
theorem asesor_en_la_general (v : Vinculo) (h : asesorProhibido v = true) :
    vinculoDeNepotismo v = true := by
  cases v <;> simp_all [asesorProhibido, vinculoDeNepotismo]

/-! ## Art. 7: sanciones -/

/-- Art. 7: los nombramientos incursos en nepotismo "carecerán de validez
jurídica, no causarán egreso económico alguno y serán considerados nulos".
Y será destituida "la autoridad nominadora que designe o contrate personal
contraviniendo la prohibición de nepotismo establecida en esta Ley,
conjuntamente con la persona ilegalmente nombrada o contratada". -/
structure ConsecuenciasDelNepotismo where
  nombramientoValido : Bool
  destitucionDeLaAutoridad : Bool
  destitucionDelNombrado : Bool
  deriving Repr, DecidableEq

def consecuencias (d : Designacion) : ConsecuenciasDelNepotismo :=
  { nombramientoValido := !esNepotismo d
    destitucionDeLaAutoridad := esNepotismo d
    destitucionDelNombrado := esNepotismo d }

/-- Un nombramiento nulo siempre lleva a destituir a quien lo hizo. -/
theorem nulo_implica_destitucion (d : Designacion)
    (h : (consecuencias d).nombramientoValido = false) :
    (consecuencias d).destitucionDeLaAutoridad = true := by
  simp_all [consecuencias]

/-- Art. 7: el responsable de talento humano que registró el nombramiento a
sabiendas responde solidariamente, pero "Se excluye de esta sanción a los
servidores que previo al registro y posesión del nombramiento o contrato
notificaron por escrito a la autoridad nominadora, sobre la inobservancia de
esta norma." -/
def responsableSolidario (aSabiendas notificoPorEscrito : Bool) : Bool :=
  aSabiendas && !notificoPorEscrito

/-! ## Art. 8: parientes del Contralor -/

/-- Art. 8: no se inscriben nombramientos de administradores de fondos y
ordenadores de gastos que estuvieren "comprendidos hasta el cuarto grado de
consanguinidad o segundo de afinidad con el Contralor, Subcontralor y
Directores Regionales de la Contraloría General del Estado". El texto no
nombra al cónyuge. -/
def inscripcionProhibidaPorContraloria (v : Vinculo) : Bool := parienteHasta 4 2 v

/-- Los grados del Art. 8 son los del Art. 6: todo caso del Art. 8 es un
vínculo de nepotismo. -/
theorem art8_dentro_de_art6 (v : Vinculo) (h : inscripcionProhibidaPorContraloria v = true) :
    vinculoDeNepotismo v = true :=
  asesor_en_la_general v h

/-- Pero el cónyuge del Contralor queda fuera del texto del Art. 8. -/
example : inscripcionProhibidaPorContraloria .conyuge = false := rfl

/-! ## Art. 10: prohibiciones por delitos -/

/-- Delitos que nombra el Art. 10. -/
inductive Delito where
  | peculado
  | enriquecimientoIlicito
  | concusion
  | cohecho
  | traficoDeInfluencias
  | ofertaDeTraficoDeInfluencias
  | testaferrismo
  | lavadoDeActivos
  /-- Asociación ilícita relacionada con actos de corrupción. -/
  | asociacionIlicitaPorCorrupcion
  /-- Delincuencia organizada relacionada con actos de corrupción. -/
  | delincuenciaOrganizadaPorCorrupcion
  | defraudacionAlEstado
  | aduanero
  | estupefacientes
  | acosoSexual
  | explotacionSexual
  | trataDePersonas
  | traficoIlicito
  | violacion
  /-- Cualquier otro delito. -/
  | otro
  deriving Repr, DecidableEq

/-- Art. 233 de la Constitución: los delitos cuya condena ejecutoriada impide
"desempeñar empleos o cargos públicos". -/
def delitoDelArt233 : Delito → Bool
  | .peculado | .enriquecimientoIlicito | .concusion | .cohecho | .traficoDeInfluencias
  | .ofertaDeTraficoDeInfluencias | .testaferrismo | .lavadoDeActivos
  | .asociacionIlicitaPorCorrupcion | .delincuenciaOrganizadaPorCorrupcion => true
  | _ => false

/-- Art. 10: quienes tengan sentencia condenatoria ejecutoriada por "delitos
de: peculado, enriquecimiento ilícito, concusión, cohecho, tráfico de
influencias, oferta de realizar tráfico de influencias, y testaferrismo; así
como, lavado de activos, asociación ilícita y delincuencia organizada
relacionados con actos de corrupción" o por "defraudaciones a las
instituciones del Estado", y quienes hayan sido condenados por "delitos
aduaneros, tráfico de sustancias estupefacientes y psicotrópicas, lavado de
activos, acoso sexual, explotación sexual, trata de personas, tráfico ilícito
o violación." -/
def prohibidoPorCondena : Delito → Bool
  | .otro => false
  | _ => true

/-- Art. 10: "Estarán prohibidos de ejercer un cargo, un puesto, función o
dignidad en el sector público, las personas que tengan bienes o capitales en
paraísos fiscales." -/
def prohibidoParaCargoPublico (condenas : List Delito) (bienesEnParaisosFiscales : Bool) :
    Bool :=
  condenas.any prohibidoPorCondena || bienesEnParaisosFiscales

/-- Todo delito del Art. 233 de la Constitución impide también el cargo
según el Art. 10, como manda la Constitución. -/
theorem art10_cubre_art233 (d : Delito) (h : delitoDelArt233 d = true) :
    prohibidoPorCondena d = true ∧
      inhabilitadoPorCorrupcion (delitoDelArt233 d) .empleoOCargoPublico = true := by
  cases d <;> simp_all [delitoDelArt233, prohibidoPorCondena, inhabilitadoPorCorrupcion]

/-- El Art. 10 va más allá de la Constitución: una condena por violación
también impide el cargo. -/
example : prohibidoPorCondena .violacion = true ∧ delitoDelArt233 .violacion = false :=
  ⟨rfl, rfl⟩

/-! ## Art. 11: remoción de quien está impedido -/

/-- Art. 11: "Si el infractor no fuere separado en el plazo máximo de
cuarenta y cinco días, contados a partir de la solicitud de remoción, lo hará
el Contralor General del Estado." -/
def separaElContralor (diasDesdeLaSolicitud : Nat) (separado : Bool) : Bool :=
  !separado && decide (45 < diasDesdeLaSolicitud)

example : separaElContralor 45 false = false := by decide
example : separaElContralor 46 false = true := by decide

/-! ## Arts. 12, 13 y 117: pluriempleo -/

/-- El segundo puesto que una persona quiere ejercer. -/
inductive SegundoPuesto where
  /-- Docencia en universidades y escuelas politécnicas. -/
  | docenciaUniversitaria
  /-- Docencia de un músico de orquesta sinfónica en un conservatorio. -/
  | docenciaEnConservatorio
  /-- Directorio que integra una autoridad por su cargo. -/
  | directorioPorElCargo
  /-- Vocal de una junta parroquial. -/
  | vocalDeJuntaParroquial
  /-- Cualquier otro puesto público. -/
  | otro
  deriving Repr, DecidableEq

/-- Art. 12: "Ninguna persona desempeñará, al mismo tiempo, más de un puesto o
cargo público". Se exceptúa a los docentes universitarios "siempre que el
ejercicio de la docencia lo permita y no interfiera con el desempeño de la
función pública". "Igual excepción se aplicará a los músicos profesionales de
las orquestas sinfónicas del país". También a las autoridades "que, por el
ejercicio de sus cargos, deban integrar directorios y organismos similares
del sector público", y a los vocales de juntas parroquiales "siempre y cuando
su horario de trabajo lo permita." -/
def pluriempleoPermitido (p : SegundoPuesto) (horarioPermite : Bool) : Bool :=
  match p with
  | .docenciaUniversitaria => horarioPermite
  | .docenciaEnConservatorio => horarioPermite
  | .directorioPorElCargo => true
  | .vocalDeJuntaParroquial => horarioPermite
  | .otro => false

/-- En la docencia universitaria, el Art. 12 es la regla del Art. 230.1 de la
Constitución. -/
theorem docencia_conforme_art230 (h : Bool) :
    pluriempleoPermitido .docenciaUniversitaria h = puedeTenerDosCargos true h := by
  cases h <;> rfl

/-- Fuera de las excepciones, el Art. 12 prohíbe lo mismo que el Art. 230.1. -/
theorem otro_conforme_art230 (h : Bool) :
    pluriempleoPermitido .otro h = puedeTenerDosCargos false h := by
  cases h <;> rfl

/-- El Art. 12 permite a un vocal de junta parroquial seguir como servidor,
caso que el Art. 230.1 no exceptúa (I-904). -/
theorem vocal_parroquial_fuera_del_art230 :
    pluriempleoPermitido .vocalDeJuntaParroquial true = true ∧
      puedeTenerDosCargos false true = false := ⟨rfl, rfl⟩

/-- Art. 12: al servidor de carrera electo "se le otorgará de manera
obligatoria licencia sin remuneración por el periodo de tiempo para el cual
fue electo". Días de licencia. -/
def licenciaPorEleccion (esDeCarrera : Bool) (diasDelPeriodo : Nat) : Nat :=
  if esDeCarrera then diasDelPeriodo else 0

/-- Art. 13: "Quien desempeñare dos o más puestos cuya simultaneidad prohíbe
esta ley, será removido de aquellos y perderá de hecho todos los puestos."
Puestos que conserva. -/
def puestosConservados (puestos : List SegundoPuesto) (horarioPermite : Bool) : Nat :=
  if puestos.all (pluriempleoPermitido · horarioPermite) then puestos.length + 1 else 0

/-- Con un solo puesto prohibido se pierden todos, también el principal. -/
theorem un_prohibido_pierde_todo (ps : List SegundoPuesto) (h : Bool) :
    puestosConservados (.otro :: ps) h = 0 := by
  simp [puestosConservados, pluriempleoPermitido]

/-- Art. 117: ninguna autoridad o servidor "percibirá dos o más
remuneraciones provenientes de funciones, puestos o empleos desempeñados en
las entidades y organismos contemplados en el artículo 3 de esta ley". Se
exceptúan los honorarios de capacitación, "siempre que existan
disponibilidades presupuestarias y las labores se realicen fuera de la
jornada ordinaria de trabajo." -/
def segundoIngresoPermitido (esHonorarioDeCapacitacion hayPresupuesto fueraDeJornada : Bool) :
    Bool :=
  esHonorarioDeCapacitacion && hayPresupuesto && fueraDeJornada

/-- Art. 117: quienes integran cuerpos colegiados por designación o
delegación no cobran dietas: "no se procederá al pago de dietas por su
participación en los mismos". -/
def dietaPorCuerpoColegiado (_ : Centavos) : Centavos := 0

/-- Ni siquiera la capacitación se paga si es dentro de la jornada. -/
theorem capacitacion_en_jornada (p : Bool) : segundoIngresoPermitido true p false = false := by
  simp [segundoIngresoPermitido]

end LeyesEcuador.LOSEP
