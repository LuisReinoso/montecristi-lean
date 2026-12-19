import LeyesEcuador.COGEP.Terminos

/-!
# Plazos de los derechos y de la notificación de vulneraciones (LOPDP, Arts. 12 a 16, 43 y 46)

Autor: Luis Reinoso

La LOPDP da quince días de plazo para atender los derechos de acceso, rectificación,
eliminación y oposición (Arts. 13 a 16). Para las vulneraciones de seguridad usa términos: cinco
días para que el responsable avise a la Autoridad, dos para que el encargado avise al
responsable (Art. 43) y tres para avisar al titular (Art. 46). El Art. 12 fija cuándo hay que
informar al titular cuyos datos no se obtuvieron de él.

La ley distingue el plazo del término. El modelo cuenta el plazo en días de calendario y el
término en días hábiles con las funciones del COGEP (`COGEP.enPlazo`, `COGEP.enTermino`), que
hacen esa distinción (I-1706). La Disposición General Primera remite al Código Orgánico
Administrativo para el procedimiento; su regla de cómputo no se revisó. Los días se cuentan desde el día siguiente a la solicitud o a la constancia.

Las lecturas que el texto no fija son I-1706 e I-1707 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LOPDP

open COGEP

/-! ## Arts. 13 a 16: quince días para atender un derecho -/

/-- Los derechos con plazo propio en los Arts. 13 a 16. -/
inductive Derecho where
  | acceso
  | rectificacion
  | eliminacion
  | oposicion
  deriving Repr, DecidableEq

/-- Art. 13: el derecho de acceso "deberá ser atendido dentro del plazo de quince (15) días".
Art. 14: "El responsable de tratamiento deberá atender el requerimiento en un plazo de quince
(15) días". Art. 15: "Esta obligación la deberá cumplir en el plazo de quince (15) días de
recibida la solicitud por parte del titular". Art. 16: "Esta solicitud deberá ser atendida
dentro del plazo de quince (15) días." -/
def plazoDelDerecho : Derecho → Nat
  | .acceso | .rectificacion | .eliminacion | .oposicion => 15

/-- Los cuatro derechos tienen el mismo plazo. -/
theorem mismo_plazo (d : Derecho) : plazoDelDerecho d = 15 := by cases d <;> rfl

/-- La respuesta del día `respuesta` a una solicitud del día `solicitud` llega a tiempo. -/
def atendidoATiempo (d : Derecho) (solicitud respuesta : Nat) : Bool :=
  enPlazo (plazoDelDerecho d) solicitud respuesta

example : atendidoATiempo .eliminacion 0 15 = true := rfl
example : atendidoATiempo .eliminacion 0 16 = false := rfl

/-- Lo que se atiende dentro del plazo de quince días también está dentro de un término de
quince días hábiles: leerlo como término nunca acorta el tiempo del titular. -/
theorem a_tiempo_tambien_en_termino (cal : Calendario) (d : Derecho) {s r : Nat}
    (h : atendidoATiempo d s r = true) : enTermino cal (plazoDelDerecho d) s r = true :=
  plazo_dentro_de_termino cal h

/-! ## Art. 12: cuándo informar al titular -/

/-- Art. 12: "Cuando los datos personales no se obtuvieren de forma directa del titular o fueren
obtenidos de una fuente accesible al público, el titular deberá ser informado dentro de los
siguientes treinta (30) días o al momento de la primera comunicación con el titular, cualquiera
de las dos circunstancias que ocurra primero."

Devuelve el último día para informar. `primeraComunicacion` es el día de la primera
comunicación con el titular, si la hubo. Los treinta días se cuentan en calendario (I-1707). -/
def ultimoDiaParaInformar (obtencion : Nat) (primeraComunicacion : Option Nat) : Nat :=
  match primeraComunicacion with
  | some c => min (obtencion + 30) c
  | none => obtencion + 30

/-- Nunca hay más de treinta días para informar. -/
theorem informar_a_mas_tardar_en_30 (o : Nat) (c : Option Nat) :
    ultimoDiaParaInformar o c ≤ o + 30 := by
  cases c <;> simp [ultimoDiaParaInformar]; omega

/-- Si se comunica antes con el titular, hay que informarle en esa comunicación. -/
theorem primera_comunicacion_adelanta (o c : Nat) (h : c ≤ o + 30) :
    ultimoDiaParaInformar o (some c) = c := by
  simp [ultimoDiaParaInformar]; omega

/-! ## Arts. 43 y 46: avisar una vulneración de seguridad -/

/-- Quién avisa y a quién, en los Arts. 43 y 46. -/
inductive Aviso where
  /-- Art. 43: el responsable a la Autoridad de Protección de Datos y a la ARCOTEL. -/
  | responsableAAutoridad
  /-- Art. 43: el encargado al responsable. -/
  | encargadoAResponsable
  /-- Art. 46: el responsable al titular. -/
  | responsableATitular
  deriving Repr, DecidableEq

/-- Art. 43: "a más tardar en el término de cinco (5) días después de que haya tenido constancia
de ella". Y: "dentro del término de dos (2) días contados a partir de la fecha en la que tenga
conocimiento de ella". Art. 46: "dentro del término de tres días contados a partir de la fecha
en la que tuvo conocimiento del riesgo". -/
def terminoDelAviso : Aviso → Nat
  | .responsableAAutoridad => 5
  | .encargadoAResponsable => 2
  | .responsableATitular => 3

/-- El aviso del día `aviso` por una vulneración conocida el día `conocimiento` llega a tiempo. -/
def avisoATiempo (cal : Calendario) (a : Aviso) (conocimiento aviso : Nat) : Bool :=
  enTermino cal (terminoDelAviso a) conocimiento aviso

/-- El encargado que avisa a tiempo al responsable lo hace también dentro del término que tiene
el responsable frente a la Autoridad: la cadena de avisos cabe en el término mayor. -/
theorem encargado_antes_que_autoridad (cal : Calendario) {c a : Nat}
    (h : avisoATiempo cal .encargadoAResponsable c a = true) :
    avisoATiempo cal .responsableAAutoridad c a = true :=
  enTermino_mono_dias cal (by decide) h

/-- El aviso al titular tiene un término más corto que el aviso a la Autoridad. -/
theorem titular_antes_que_autoridad (cal : Calendario) {c a : Nat}
    (h : avisoATiempo cal .responsableATitular c a = true) :
    avisoATiempo cal .responsableAAutoridad c a = true :=
  enTermino_mono_dias cal (by decide) h

/-- Art. 43: el aviso a la Autoridad no es obligatorio si "sea improbable que dicha violación de
la seguridad constituya un riesgo para los derechos y las libertades de las personas físicas".
Art. 46: el aviso al titular procede "cuando conlleve un riesgo a sus derechos fundamentales y
libertades individuales". Si hay riesgo lo decide el responsable y lo califica la Autoridad; el
modelo lo recibe como dato. -/
def debeAvisar (a : Aviso) (hayRiesgo : Bool) : Bool :=
  match a with
  | .encargadoAResponsable => true
  | _ => hayRiesgo

/-- El encargado avisa siempre al responsable, haya o no riesgo: el segundo inciso del Art. 43
no tiene excepción. -/
theorem encargado_avisa_siempre (r : Bool) : debeAvisar .encargadoAResponsable r = true := rfl

end LeyesEcuador.LOPDP
