import LeyesEcuador.COGEP.Terminos

/-!
# Recursos (COGEP, Arts. 251, 252, 255, 257 a 262, 264, 266, 270 a 275, 277 y 279 a 281)

Autor: Daniel Sánchez

Las clases de recursos, los términos para interponerlos y contestarlos, los efectos de la
apelación, la casación con su caución y el recurso de hecho. Los términos corren en días hábiles
(`enTermino`, Art. 73). En materia de niñez y adolescencia el Código acorta varios términos; el
modelo lo recibe como la materia del proceso.
-/

namespace LeyesEcuador.COGEP

/-! ## Arts. 251 y 252: clases de recursos -/

/-- Art. 251: "Se prevén los siguientes recursos: aclaración, reforma, ampliación, revocatoria,
apelación, casación y de hecho." -/
inductive Recurso where
  | aclaracion
  | reforma
  | ampliacion
  | revocatoria
  | apelacion
  | casacion
  | deHecho
  deriving Repr, DecidableEq

/-- Los siete recursos del Art. 251. -/
def recursosPrevistos : List Recurso :=
  [.aclaracion, .reforma, .ampliacion, .revocatoria, .apelacion, .casacion, .deHecho]

theorem siete_recursos : recursosPrevistos.length = 7 := rfl

/-- Los recursos horizontales los resuelve el mismo órgano que dictó la providencia (capítulo II
del Título IV); los verticales, otro. -/
def Recurso.horizontal : Recurso → Bool
  | .aclaracion | .reforma | .ampliacion | .revocatoria => true
  | _ => false

/-- Art. 252: "Es improcedente interponer en el mismo acto procesal, recursos horizontales y
verticales sucesivos, excepto en el caso de aclaración o ampliación." Se lee como un recurso
horizontal seguido de uno vertical (I-605). -/
def interposicionConjuntaProcedente (primero segundo : Recurso) : Bool :=
  !(primero.horizontal && !segundo.horizontal) || primero == .aclaracion ||
    primero == .ampliacion

example : interposicionConjuntaProcedente .revocatoria .apelacion = false := by decide

example : interposicionConjuntaProcedente .ampliacion .apelacion = true := by decide

/-- Art. 251: "Concedido o negado cualquier recurso no se lo podrá interponer por segunda vez." -/
def puedeInterponerse (yaConcedidoONegado : Bool) : Bool := !yaConcedidoONegado

/-! ## Materia del proceso -/

/-- La materia cambia algunos términos. -/
inductive Materia where
  /-- Cualquier materia sin término especial. -/
  | general
  /-- Niñez y adolescencia. -/
  | ninez
  deriving Repr, DecidableEq

/-! ## Art. 255: aclaración, ampliación, revocatoria y reforma -/

/-- Art. 255: si la resolución se dictó fuera de audiencia, la petición "se formulará por escrito
dentro del término de tres días siguientes a su notificación". -/
def terminoRecursoHorizontal : Nat := 3

/-- Art. 255: la petición escrita se notifica "a la contraparte por el término de cuarenta y ocho
horas, vencido este término y dentro de las veinticuatro horas siguientes, resolverá lo que
corresponda." Horas desde la notificación de la petición hasta el límite para resolver. -/
def horasMaximasParaResolverHorizontal : Nat := 48 + 24

theorem horizontal_en_tres_dias : horasMaximasParaResolverHorizontal = 72 := rfl

/-- Art. 255: "Si se ha solicitado la aclaración o ampliación de la sentencia o auto definitivo,
los términos para interponer los recursos que procedan, correrán a partir del día siguiente al de
su notificación." Día desde el que corre el término para recurrir. -/
def inicioDelTerminoParaRecurrir (notificacionDeLaSentencia : Nat)
    (notificacionDeLaAclaracion : Option Nat) : Nat :=
  notificacionDeLaAclaracion.getD notificacionDeLaSentencia

example : inicioDelTerminoParaRecurrir 10 none = 10 := rfl

example : inicioDelTerminoParaRecurrir 10 (some 16) = 16 := rfl

/-! ## Arts. 257 a 260: apelación -/

/-- Art. 257: la apelación fundamentada "se presentará por escrito dentro del término de diez
días contados a partir de la notificación de la sentencia o auto escrito". Y: "En materia de la
niñez y adolescencia, el término será de cinco días." -/
def terminoParaApelar : Materia → Nat
  | .general => 10
  | .ninez => 5

/-- Art. 258: "Con la fundamentación se notificará a la contraparte para que la conteste en el
término de diez días. En materia de niñez y adolescencia el término para contestar será de cinco
días." -/
def terminoParaContestarLaApelacion : Materia → Nat
  | .general => 10
  | .ninez => 5

/-- Art. 260: "Recibido el expediente, el tribunal convocará a audiencia en el término de quince
días". Y: "En materia de niñez y adolescencia la audiencia se convocará en el término de diez
días." -/
def terminoParaConvocarAudienciaDeApelacion : Materia → Nat
  | .general => 15
  | .ninez => 10

/-- Apelación a tiempo: dentro del término contado desde la notificación escrita (Art. 79:
"Para la interposición de recursos, los términos se contarán a partir de la notificación de la
sentencia o auto escrito."). -/
def apelacionOportuna (cal : Calendario) (m : Materia) (notificacion acto : Nat) : Bool :=
  enTermino cal (terminoParaApelar m) notificacion acto

/-- Los términos de niñez y adolescencia nunca son más largos que los generales. -/
theorem ninez_mas_corto (m : Materia) :
    terminoParaApelar .ninez ≤ terminoParaApelar m ∧
      terminoParaContestarLaApelacion .ninez ≤ terminoParaContestarLaApelacion m ∧
      terminoParaConvocarAudienciaDeApelacion .ninez ≤
        terminoParaConvocarAudienciaDeApelacion m := by
  cases m <;> decide

/-- Una apelación a tiempo en niñez y adolescencia también lo estaría en otra materia. -/
theorem apelacion_ninez_vale_en_general (cal : Calendario) {n a : Nat}
    (h : apelacionOportuna cal .ninez n a = true) : apelacionOportuna cal .general n a = true :=
  enTermino_mono_dias cal (by decide) h

/-- Días hábiles, como máximo, entre la notificación de la sentencia y la convocatoria a la
audiencia de segunda instancia, sin contar el envío del expediente. -/
def terminosHastaLaAudienciaDeApelacion (m : Materia) : Nat :=
  terminoParaApelar m + terminoParaContestarLaApelacion m +
    terminoParaConvocarAudienciaDeApelacion m

example : terminosHastaLaAudienciaDeApelacion .general = 35 := rfl

example : terminosHastaLaAudienciaDeApelacion .ninez = 20 := rfl

/-- Sentencia notificada el lunes (día 0) en un juicio de alimentos: la apelación del viernes de
la semana siguiente (día 11) llega tarde; en materia general llegaría a tiempo. -/
example : apelacionOportuna (semanaHabil []) .ninez 0 11 = false ∧
    apelacionOportuna (semanaHabil []) .general 0 11 = true := by decide

/-! ## Arts. 259, 261, 262 y 264: efectos de la apelación -/

/-- Art. 261: los tres efectos con que se concede la apelación. -/
inductive Efecto where
  /-- Art. 261: "Sin efecto suspensivo, es decir se cumple lo ordenado en la resolución impugnada". -/
  | noSuspensivo
  /-- Art. 261: "Con efecto suspensivo, es decir no se continúa con la sustanciación del proceso". -/
  | suspensivo
  /-- Art. 261: "Con efecto diferido, es decir, que se continúa con la tramitación de la causa". -/
  | diferido
  deriving Repr, DecidableEq

/-- Qué resolución se apela. -/
inductive ResolucionApelada where
  /-- Sentencia o auto interlocutorio que pone fin al proceso. -/
  | poneFin
  /-- Resolución de la audiencia preliminar que deniega una excepción previa o una prueba. -/
  | niegaExcepcionOPrueba
  /-- Cualquier otra resolución apelable. -/
  | otra
  deriving Repr, DecidableEq

/-- Art. 262: la apelación procede "Sin efecto suspensivo, únicamente en los casos previstos en la
Ley"; "Con efecto suspensivo, cuando se trate de sentencias y de autos interlocutorios que pongan
fin al proceso haciendo imposible su continuación"; y con efecto diferido "especialmente cuando se
la interponga contra una resolución dictada dentro de la audiencia preliminar, en la que se
deniegue la procedencia de una excepción de resolución previa o la práctica de determinada
prueba." Art. 261: "Por regla general, la apelación se concederá con efecto suspensivo." La regla
especial de otra norma que niega el efecto suspensivo (alimentos, procedimiento ejecutivo) se
recibe como dato y prevalece (I-606). -/
def efectoDeLaApelacion (r : ResolucionApelada) (leyNiegaEfectoSuspensivo : Bool) : Efecto :=
  if leyNiegaEfectoSuspensivo then .noSuspensivo
  else match r with
    | .niegaExcepcionOPrueba => .diferido
    | _ => .suspensivo

/-- Sin regla especial, la sentencia se apela con efecto suspensivo. -/
theorem sentencia_suspensiva : efectoDeLaApelacion .poneFin false = .suspensivo := rfl

/-- El efecto no suspensivo solo aparece cuando una ley lo dispone. -/
theorem no_suspensivo_solo_por_ley (r : ResolucionApelada) (l : Bool)
    (h : efectoDeLaApelacion r l = .noSuspensivo) : l = true := by
  cases l <;> cases r <;> simp_all [efectoDeLaApelacion]

/-- Art. 259: "A falta de expresión se entenderá que el efecto es suspensivo." -/
def efectoConcedido (expresado : Option Efecto) : Efecto := expresado.getD .suspensivo

/-- Art. 264: en la apelación parcial "se ejecutará la parte no impugnada". De lo que ordena la
resolución, lo que se ejecuta mientras se resuelve la apelación con efecto suspensivo. -/
def montoEjecutableTrasApelacionParcial (condena apelado : Centavos) : Centavos :=
  condena - apelado

example : montoEjecutableTrasApelacionParcial (usd 10000) (usd 4000) = usd 6000 := by decide

/-! ## Arts. 266 y 270 a 275: casación -/

/-- Art. 266: la casación "Se interpondrá de manera escrita dentro del término de treinta días,
posteriores a la ejecutoria del auto o sentencia o del auto que niegue o acepte su ampliación o
aclaración." -/
def terminoParaCasacion : Nat := 30

/-- Art. 270: la o el conjuez "en el término de quince días examinará exclusivamente que el recurso
se lo haya presentado en el término legal y que la forma del escrito de fundamentación tenga la
estructura señalada en el artículo 267." Si no la tiene, ordena completarlo "en el término de
cinco días". -/
inductive DecisionDeAdmisibilidad where
  | admite
  | mandaCompletar
  | inadmite
  deriving Repr, DecidableEq

/-- Art. 270: la admisión mira solo el término y la forma. Si el escrito no tiene la forma, se
manda completarlo; si no se completa en los cinco días, se inadmite. -/
def admisibilidadDeCasacion (enTerminoLegal formaCompleta : Bool)
    (diasParaCompletar : Option Nat) : DecisionDeAdmisibilidad :=
  if !enTerminoLegal then .inadmite
  else if formaCompleta then .admite
  else match diasParaCompletar with
    | none => .mandaCompletar
    | some d => if d ≤ 5 then .admite else .inadmite

/-- Un recurso fuera de término nunca se admite. -/
theorem casacion_tardia_inadmitida (f : Bool) (d : Option Nat) :
    admisibilidadDeCasacion false f d = .inadmite := rfl

/-- Art. 270: al admitir, se concede a la contraparte "el término de treinta días para que sea
contestado de manera fundada". Art. 272: la audiencia se convoca "en el término de treinta días".
-/
def terminoParaContestarCasacion : Nat := 30

def terminoParaConvocarAudienciaDeCasacion : Nat := 30

/-- Art. 271: el monto de la caución se fija "en el término máximo de tres días desde su
presentación." Y: "Si la caución es consignada dentro del término de diez días posteriores a la
notificación del auto de calificación del recurso, se dispondrá la suspensión de la ejecución de
la sentencia o auto. En caso contrario, se ordenará su ejecución." -/
def ejecucionSuspendidaPorCaucion (pidioSuspension : Bool) (diasHastaConsignar : Option Nat) :
    Bool :=
  pidioSuspension && match diasHastaConsignar with
    | some d => decide (d ≤ 10)
    | none => false

example : ejecucionSuspendidaPorCaucion true (some 10) = true := by decide

example : ejecucionSuspendidaPorCaucion true (some 11) = false := by decide

/-- Art. 274: "La admisión del recurso no impedirá que la sentencia o auto se cumpla, salvo que el
proceso verse sobre el estado civil de las personas o que haya sido propuesto por los organismos o
entidades del sector público." Con el Art. 271, tampoco se cumple si se consignó la caución. -/
def seCumpleDuranteLaCasacion (estadoCivil propuestoPorSectorPublico suspendidaPorCaucion : Bool) :
    Bool :=
  !(estadoCivil || propuestoPorSectorPublico || suspendidaPorCaucion)

example : seCumpleDuranteLaCasacion false false false = true := rfl

/-- Cómo resolvió la Corte el recurso. -/
inductive ResultadoDeCasacion where
  | aceptadoTotalmente
  /-- El fallo dice cuánto se devuelve al recurrente. -/
  | aceptadoParcialmente (aDevolver : Centavos)
  | rechazado
  deriving Repr, DecidableEq

/-- Art. 275: "La caución será devuelta por la o el juzgador de instancia si el recurso es
aceptado totalmente". En la aceptación parcial el fallo fija lo que se devuelve y el resto va a la
parte perjudicada. "Si el fallo rechaza el recurso totalmente, la o el juzgador entregará el valor
total de la caución a la parte perjudicada por la demora." Da (al recurrente, a la parte
perjudicada). -/
def repartoDeLaCaucion (caucion : Centavos) : ResultadoDeCasacion → Centavos × Centavos
  | .aceptadoTotalmente => (caucion, 0)
  | .aceptadoParcialmente d => (min d caucion, caucion - min d caucion)
  | .rechazado => (0, caucion)

/-- La caución se reparte entera: no sobra ni falta nada. -/
theorem caucion_se_reparte_entera (c : Centavos) (r : ResultadoDeCasacion) :
    (repartoDeLaCaucion c r).1 + (repartoDeLaCaucion c r).2 = c := by
  cases r with
  | aceptadoTotalmente => simp [repartoDeLaCaucion]
  | aceptadoParcialmente d =>
    exact Nat.add_sub_of_le (Nat.min_le_right d c)
  | rechazado => simp [repartoDeLaCaucion]

/-- Art. 277: "El recurso solo podrá interponerse por la parte que haya recibido agravio en la
sentencia o auto. No podrá interponer el recurso quien no apeló de la sentencia o auto expedido
en primera instancia ni se adhirió a la apelación de la contraparte, cuando la resolución de la o
del superior haya sido totalmente confirmatoria de aquella." -/
def legitimadoParaCasacion (recibioAgravio apeloOSeAdhirio confirmacionTotal : Bool) : Bool :=
  recibioAgravio && (apeloOSeAdhirio || !confirmacionTotal)

/-- Quien no apeló no casa una sentencia que solo confirmó la de primera instancia. -/
theorem sin_apelar_no_casa_la_confirmacion (a : Bool) :
    legitimadoParaCasacion a false true = false := by
  cases a <;> rfl

/-! ## Arts. 279 a 281: recurso de hecho -/

/-- Art. 280: "Dentro del término de tres días siguientes al de la notificación de la providencia
denegatoria, el recurrente podrá interponer el recurso de hecho ante el mismo órgano judicial que
la dictó." -/
def terminoRecursoDeHecho : Nat := 3

/-- Art. 279: el recurso de hecho no procede "Cuando la ley niegue expresamente este recurso o
los de apelación o casación", "Cuando el recurso de apelación o el mismo de hecho no se
interpongan dentro del término legal" ni "Cuando, concedido el recurso de apelación en el efecto
no suspensivo, se interponga el de hecho con respecto al suspensivo." -/
def recursoDeHechoProcedente (leyLoNiega recursoNegadoATiempo hechoATiempo
    reclamaSoloElEfecto : Bool) : Bool :=
  !leyLoNiega && recursoNegadoATiempo && hechoATiempo && !reclamaSoloElEfecto

/-- Art. 281: "Recibido el recurso, en el término de cinco días, lo remitirá al tribunal
competente para la tramitación del mismo, excepto cuando la apelación se conceda con efecto
diferido." Término para remitir, si corresponde. -/
def terminoParaRemitirElHecho (efecto : Efecto) : Option Nat :=
  if efecto = .diferido then none else some 5

/-- El recurso de hecho del lunes siguiente a una negativa notificada el miércoles (día 2) llega a
tiempo: corren jueves, viernes y lunes. -/
example : enTermino (semanaHabil []) terminoRecursoDeHecho 2 7 = true := by decide

end LeyesEcuador.COGEP
