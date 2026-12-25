import LeyesEcuador.LeyCompanias.CompaniasLimitada

/-!
# Impugnación de acuerdos, representación y formas de la junta (Ley de Compañías, Arts. 211, 215, 215.1, 216, 216.1 a 216.7, 231, 233, 238 y 238.1)

Autor: Daniel Sánchez

Quién puede representar a un accionista, la impugnación judicial de los acuerdos, la
suspensión administrativa que resuelve la Superintendencia y sus términos, los activos
esenciales, la junta universal y los acuerdos sin sesión. También la accionista extranjera
(`innumerado-tras-221-1`).

Los términos van en días hábiles y los plazos en días de calendario (I-1227).
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Representación en la junta (Art. 211) -/

/-- Quien se presenta como representante de un accionista. -/
inductive Representante where
  | tercero
  | representanteLegalDelAccionista
  | administrador
  | comisario
  | miembroPrincipalDeFiscalizacion
  /-- Suplente; `actuo` dice si intervino por el principal en el ejercicio cuyas cuentas
  se tratan. -/
  | suplente (actuo : Bool)
  | auditorExternoODeSuFirma
  deriving Repr, DecidableEq

/-- Art. 211: "No podrán ser representantes de los accionistas los administradores,
entendiéndose como tales incluso los miembros principales de cualquier órgano
administrativo. Tampoco podrán serlo los comisarios de la compañía ni los miembros
principales de los órganos de fiscalización". Los suplentes tampoco "cuando hubieren
intervenido por los principales durante el ejercicio económico cuyas cuentas o informes
vayan a ser objeto de conocimiento y resolución de la junta general." Tampoco los auditores
externos ni el personal de su firma. Y "Las prohibiciones previstas en este artículo no
comprenden a los representantes legales de los accionistas." -/
def puedeRepresentar : Representante → Bool
  | .tercero => true
  | .representanteLegalDelAccionista => true
  | .suplente actuo => !actuo
  | _ => false

/-- Art. 211: "La representación es indivisible. Por lo tanto no podrá concurrir, deliberar y
votar en junta más de un representante por el mismo representado." -/
def representacionValida (representantes : List Representante) : Bool :=
  decide (representantes.length = 1) && representantes.all puedeRepresentar

example : representacionValida [.tercero] = true := by decide
example : representacionValida [.tercero, .tercero] = false := by decide
example : representacionValida [.suplente true] = false := by decide

/-! ## Impugnación de acuerdos (Arts. 215 y 215.1) -/

/-- Art. 215: la acción "deberá ejercitarse en el plazo de un año a partir de la fecha del
acuerdo o resolución, salvo que tenga por objeto acuerdos que por sus circunstancias, causa
o contenido resultaren contrarios al orden público, en cuyo caso la acción prescribirá en
cinco años." -/
def aniosParaImpugnar (contrarioAlOrdenPublico : Bool) : Nat :=
  if contrarioAlOrdenPublico then 5 else 1

/-- Art. 215: el plazo corre "desde la fecha de adopción del acuerdo si hubiera sido adoptado en
junta general o en reunión del Directorio u otro órgano colegiado de administración, y desde
la fecha de recepción de la copia del acta si el acuerdo hubiera sido adoptado por una junta
con vocación de no instalación de sesión formal." -/
def inicioParaImpugnar (sinSesion : Bool) (adopcion recepcionDelActa : Nat) : Nat :=
  if sinSesion then recepcionDelActa else adopcion

/-- Art. 215: "están legitimados los accionistas que hubieran adquirido tal condición antes de la
adopción del acuerdo. Para la impugnación de los acuerdos que sean contrarios al orden
público, estará legitimado cualquier accionista, aunque hubiera adquirido esa condición
después del acuerdo." -/
def legitimadoParaImpugnar (contrarioAlOrdenPublico eraAccionistaAntes : Bool) : Bool :=
  contrarioAlOrdenPublico || eraAccionistaAntes

/-- Impugnación admisible: legitimado y con menos años completos que el plazo. -/
def puedeImpugnar (contrarioAlOrdenPublico eraAccionistaAntes : Bool) (aniosCompletos : Nat) :
    Bool :=
  legitimadoParaImpugnar contrarioAlOrdenPublico eraAccionistaAntes &&
    decide (aniosCompletos < aniosParaImpugnar contrarioAlOrdenPublico)

/-- Todo el que puede impugnar por la vía ordinaria podría hacerlo si el acuerdo además fuera
contrario al orden público. -/
theorem orden_publico_amplia (e : Bool) (a : Nat) (h : puedeImpugnar false e a = true) :
    puedeImpugnar true e a = true := by
  simp only [puedeImpugnar, legitimadoParaImpugnar, aniosParaImpugnar, Bool.false_or,
    Bool.true_or, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true,
    ↓reduceIte] at *
  omega

example : puedeImpugnar false true 0 = true ∧ puedeImpugnar false true 1 = false := by decide
example : puedeImpugnar true false 4 = true ∧ puedeImpugnar true false 5 = false := by decide

/-- Art. 215: no procede "cuando haya sido dejado sin efecto o sustituido válidamente por otro
adoptado antes de que se hubiera interpuesto la demanda de impugnación." Si la sustitución es
posterior, "el juez dictará auto de terminación del procedimiento por desaparición
sobrevenida del objeto." -/
inductive EfectoDeLaSustitucion where
  | laImpugnacionSigue
  | noProcede
  | terminaElProcedimiento
  deriving Repr, DecidableEq

def efectoDeSustituirElAcuerdo (diaDeLaDemanda : Nat) (diaDeLaSustitucion : Option Nat) :
    EfectoDeLaSustitucion :=
  match diaDeLaSustitucion with
  | none => .laImpugnacionSigue
  | some s => if s < diaDeLaDemanda then .noProcede else .terminaElProcedimiento

/-- Los motivos de impugnación que el Art. 215.1 limita. El campo dice si se da la salvedad. -/
inductive MotivoDeImpugnacion where
  | requisitoProcedimental (relevante : Bool)
  | informacionIncorrecta (esencialParaElVoto : Bool)
  | personaNoLegitimada (determinanteParaElQuorum : Bool)
  | votoInvalidoOMalContado (determinanteParaLaMayoria : Bool)
  | otro
  deriving Repr, DecidableEq

/-- Art. 215.1: no procede la impugnación por requisitos "meramente procedimentales", salvo que se
trate de "una infracción relativa a la forma y plazo previo de la convocatoria, a las reglas
esenciales de constitución del órgano o a las mayorías necesarias para la adopción de los
acuerdos"; ni por "La participación en la reunión de personas no legitimadas, salvo que esa
participación hubiera sido determinante para la constitución del órgano"; ni por votos
inválidos, "salvo que el voto inválido o el error de cómputo hubieran sido determinantes para
la consecución de la mayoría exigible." -/
def motivoAdmisible : MotivoDeImpugnacion → Bool
  | .requisitoProcedimental relevante => relevante
  | .informacionIncorrecta esencial => esencial
  | .personaNoLegitimada determinante => determinante
  | .votoInvalidoOMalContado determinante => determinante
  | .otro => true

/-- Art. 215.1, literal d): unos votos inválidos a favor son determinantes si sin ellos la
resolución no se habría aprobado. -/
def votosInvalidosDeterminantes (aFavor enContra invalidosAFavor : Nat) : Bool :=
  resolucionAprobada aFavor enContra && !resolucionAprobada (aFavor - invalidosAFavor) enContra

example : votosInvalidosDeterminantes 60 40 10 = false := by decide
example : votosInvalidosDeterminantes 60 40 20 = true := by decide

/-- Sin votos inválidos no hay nada que determinar. -/
theorem sin_invalidos_no_determina (f c : Nat) : votosInvalidosDeterminantes f c 0 = false := by
  simp [votosInvalidosDeterminantes]

/-! ## Suspensión por la Superintendencia (Arts. 216 a 216.7) -/

/-- Art. 216: el Superintendente suspende la decisión adoptada en contravención a la ley, los
reglamentos o el estatuto, o con abuso del voto. "La suspensión podrá ser ordenada siempre que
dicha resolución no se hubiere ejecutado al momento de la recepción de la petición." -/
def suspensionProcede (contravencion abusoDelVoto ejecutadaAlRecibirLaPeticion : Bool) : Bool :=
  (contravencion || abusoDelVoto) && !ejecutadaAlRecibirLaPeticion

/-- Art. 216.1: la solicitud se presenta "dentro del término de diez días siguientes a la fecha de
la clausura de la junta general", o "dentro del término de cinco días siguientes a la fecha de
recepción de la copia del acta si el acuerdo hubiera sido adoptado por una junta con vocación
de no instalación de sesión formal." Y hay que probar que el reclamante no concurrió o que,
concurriendo, "dieron su voto en contra de la decisión". -/
def solicitudDeSuspensionValida (sinSesion concurrio votoEnContra : Bool) (diasHabiles : Nat) :
    Bool :=
  decide (diasHabiles ≤ if sinSesion then 5 else 10) && (!concurrio || votoEnContra)

example : solicitudDeSuspensionValida false false false 10 = true := by decide
example : solicitudDeSuspensionValida false false false 11 = false := by decide
example : solicitudDeSuspensionValida true true true 6 = false := by decide
example : solicitudDeSuspensionValida false true false 1 = false := by decide

/-- Los términos máximos del procedimiento de suspensión, en días hábiles. -/
structure TerminosDeSuspension where
  admision : Nat
  correccion : Nat
  notificacion : Nat
  contestacion : Nat
  conclusiones : Nat
  descargos : Nat
  resolucion : Nat

/-- Art. 216.2: la Superintendencia decide sobre la admisibilidad "Dentro del término de tres días
siguientes a la fecha de presentación de la petición", y las correcciones se hacen "dentro del
término de tres días contado desde la notificación del requerimiento de la Superintendencia."
Art. 216.3: la notificación a la compañía "se efectuará dentro del término de cinco días contado
después de la admisión de la petición." Art. 216.4: "la compañía tendrá el término de cinco días
adicionales para presentar su contestación." Art. 216.5: las conclusiones preliminares se
notifican "dentro del término de los diez días posteriores a la fecha de recepción de la
contestación"; las partes tienen "el término común de tres días" para sus descargos; y la
resolución se emite "dentro del término de los diez días posteriores a la finalización del
término común previsto en el inciso precedente." -/
def terminosDeSuspension : TerminosDeSuspension :=
  { admision := 3, correccion := 3, notificacion := 5, contestacion := 5, conclusiones := 10,
    descargos := 3, resolucion := 10 }

/-- Duración máxima desde la petición hasta la resolución. Si hay que corregir la petición, se
suma el término de corrección y otro de admisión (I-1234). -/
def duracionMaximaDeLaSuspension (hayCorreccion : Bool) : Nat :=
  let t := terminosDeSuspension
  t.admision + (if hayCorreccion then t.correccion + t.admision else 0) + t.notificacion +
    t.contestacion + t.conclusiones + t.descargos + t.resolucion

/-- Sin correcciones, la resolución llega como máximo en 36 días hábiles; con ellas, en 42. -/
example : duracionMaximaDeLaSuspension false = 36 ∧ duracionMaximaDeLaSuspension true = 42 := by
  decide

/-- Art. 216.2: "Si el peticionario no efectúa las correcciones solicitadas, la Superintendencia
ordenará el archivo de la petición". -/
def peticionSeArchiva (diasHabilesDesdeElRequerimiento : Nat) (corrigio : Bool) : Bool :=
  !corrigio && decide (terminosDeSuspension.correccion < diasHabilesDesdeElRequerimiento)

/-- Art. 216.6: la impugnación judicial de la resolución "deberá ser presentada dentro del término de
diez días siguientes a la fecha en que fuere notificada la resolución administrativa que se
buscare impugnar." Se impugna "únicamente con efecto devolutivo": la suspensión sigue mientras
tanto. -/
def impugnacionJudicialATiempo (diasHabilesDesdeLaNotificacion : Nat) : Bool :=
  decide (diasHabilesDesdeLaNotificacion ≤ 10)

/-- Lo que hizo quien demanda la nulidad del acuerdo. -/
structure DemandanteDeNulidad where
  tieneInteres : Bool
  aproboLaResolucion : Bool
  ejecutoSabiendoODebiendoSaberElVicio : Bool
  calloElDefectoDeForma : Bool

/-- Art. 216.7: la nulidad se demanda si en el término del Art. 216.1 "no se hubiere presentado la
solicitud a la que se refiere la norma de dicho artículo, que dicha solicitud hubiere sido
inadmitida por cualquier concepto", o si el Superintendente no suspendió debiendo hacerlo. -/
def viaDeNulidadAbierta (huboSolicitudATiempo inadmitida superintendenteNoSuspendio : Bool) : Bool :=
  !huboSolicitudATiempo || inadmitida || superintendenteNoSuspendio

/-- Art. 216.7: "Las acciones de nulidad podrán ser interpuestas por todo el que tenga interés en ello,
excepto quienes hubieren aprobado la resolución cuya nulidad se demanda", quienes la ejecutaron
"sabiendo o debiendo saber el vicio que los invalidaba" y quienes, "habiendo tenido ocasión de alertar defectos de forma en el proceso
de adopción del acuerdo en el momento oportuno, no lo hubieran hecho." -/
def puedeDemandarNulidad (d : DemandanteDeNulidad) : Bool :=
  d.tieneInteres && !d.aproboLaResolucion && !d.ejecutoSabiendoODebiendoSaberElVicio && !d.calloElDefectoDeForma

/-- Quien votó a favor no puede pedir la nulidad, tenga el interés que tenga. -/
theorem quien_aprobo_no_demanda (d : DemandanteDeNulidad) (h : d.aproboLaResolucion = true) :
    puedeDemandarNulidad d = false := by
  simp [puedeDemandarNulidad, h]

/-! ## Accionista extranjera -/

/- `innumerado-tras-221-1`: la accionista que es sociedad extranjera presenta su certificación
"durante el mes de diciembre de cada año". Si no lo hace antes de la junta que conoce los estados
financieros, "no podrá concurrir, ni intervenir ni votar en dicha junta general." Y "La sociedad
extranjera que incumpliere esta obligación por dos o más años consecutivos podrá ser excluida de la
compañía". Es la regla del Art. 115 para la socia de la limitada. -/
def accionistaExtranjera (presentoAntesDeLaJunta : Bool) (aniosSinPresentar : Nat) : Bool × Bool :=
  (sociaExtranjeraPuedeVotar presentoAntesDeLaJunta, sociaExtranjeraExcluible aniosSinPresentar)

/-- Un año sin presentar deja sin voto, pero no permite excluir. -/
example : accionistaExtranjera false 1 = (false, false) := by decide
example : accionistaExtranjera false 2 = (false, true) := by decide

/-! ## Activos esenciales (Art. 231) -/

/-- Art. 231, numeral 4: "Se presume el carácter esencial del activo cuando el importe de la operación
supere el veinticinco por ciento del valor de los activos que figuren en el último estado de
situación aprobado por la junta general." La operación la decide la junta y da derecho de
separación a los accionistas. -/
def activoEsencial (importe activosTotales : Nat) : Bool :=
  decide (activosTotales * 25 < importe * 100)

example : activoEsencial (usd 250) (usd 1000) = false := by decide
example : activoEsencial (usd 251) (usd 1000) = true := by decide

/-! ## Lugar y convocatoria de la junta (Arts. 233 y 238) -/

/-- Art. 238: la junta se entiende convocada y válida "en cualquier tiempo y en cualquier lugar, para
tratar cualquier asunto, siempre que esté presente todo el capital social, y los asistentes
acepten, por unanimidad, la celebración de la junta universal y el orden del día propuesto." -/
def juntaUniversalValida (capitalPresente capitalSocial : Nat) (aceptacionUnanime : Bool) : Bool :=
  decide (capitalSocial ≤ capitalPresente) && aceptacionUnanime

/-- Art. 233: "Las juntas generales de accionistas se reunirán físicamente en el domicilio principal
de la compañía y/o por vía telemática. En caso contrario serán nulas." La universal puede
reunirse en cualquier lugar. -/
def lugarDeJuntaValido (enElDomicilio telematica universal : Bool) : Bool :=
  enElDomicilio || telematica || universal

example : juntaUniversalValida 99 100 true = false := by decide
example : lugarDeJuntaValido false false (juntaUniversalValida 100 100 true) = true := by decide

/-- Art. 233: "se entenderá que los accionistas que asistan a la reunión correspondiente han renunciado
al derecho a ser convocados, a menos que manifiesten su inconformidad con la falta de
convocatoria antes que la reunión se lleve a cabo." Quien renunció "perderá el derecho de impugnar,
apelar, recurrir o demandar la nulidad" por defectos en la convocatoria. -/
def puedeAlegarFaltaDeConvocatoria (fueConvocado renunciaExpresa asistio protestoAntes : Bool) :
    Bool :=
  !fueConvocado && !renunciaExpresa && (!asistio || protestoAntes)

example : puedeAlegarFaltaDeConvocatoria false false true false = false := by decide
example : puedeAlegarFaltaDeConvocatoria false false true true = true := by decide
example : puedeAlegarFaltaDeConvocatoria false false false false = true := by decide

/-! ## Acuerdos sin sesión (Art. 238.1) -/

/-- Respuesta de un accionista a la propuesta de votar sin sesión. -/
structure RespuestaADistancia where
  capitalPagado : Nat
  /-- Día en que respondió, contado desde la convocatoria; `none` si no respondió. -/
  dia : Option Nat
  aceptaElMecanismo : Bool
  votaAFavor : Bool

/-- Art. 238.1: el plazo para responder "no podrá ser superior a cinco días contados a partir de la fecha
en que se realice la convocatoria." Si alguien se opone o no responde, "este mecanismo decaerá." -/
def mecanismoSigue (plazo : Nat) (rs : List RespuestaADistancia) : Bool :=
  decide (plazo ≤ 5) && !rs.isEmpty && rs.all fun r =>
    r.aceptaElMecanismo && match r.dia with
      | some d => decide (d ≤ plazo)
      | none => false

/-- Art. 238.1: con la conformidad de todos, "La decisión se adoptará por mayoría de votos del capital
pagado de la sociedad." `none` si el mecanismo decae. -/
def acuerdoSinSesion (plazo : Nat) (rs : List RespuestaADistancia) : Option Bool :=
  if mecanismoSigue plazo rs then
    some (mayoriaAbsoluta ((rs.filter (·.votaAFavor)).map (·.capitalPagado)).sum
      (rs.map (·.capitalPagado)).sum)
  else none

example : acuerdoSinSesion 5 [⟨60, some 5, true, true⟩, ⟨40, some 1, true, false⟩] = some true := by
  decide
/-- El silencio de un accionista con el 1 % hace caer el mecanismo. -/
example : acuerdoSinSesion 5 [⟨99, some 1, true, true⟩, ⟨1, none, true, true⟩] = none := by decide
example : acuerdoSinSesion 6 [⟨100, some 1, true, true⟩] = none := by decide

/-- Art. 238.1: el representante legal informa el resultado "dentro de los cinco días siguientes a la
recepción de los documentos en los que se exprese el voto." -/
def resultadoInformadoATiempo (diasDesdeLaRecepcion : Nat) : Bool :=
  decide (diasDesdeLaRecepcion ≤ 5)

end LeyesEcuador.LeyCompanias
