import LeyesEcuador.Basico
import LeyesEcuador.CodigoCivil.CivilArrendamiento
import LeyesEcuador.COGEP.Terminos

/-!
# El inmueble arrendado, sus reparaciones y las multas (Ley de Inquilinato, Arts. 1, 3 a 7, 23, 26, 51 y 56)

Autor: Daniel Sánchez

Art. 6:

> En caso de reincidencia, la multa equivaldrá a tres cánones de arrendamiento.

El texto es el de la codificación del R.O. 196, 1-XI-2000, con la Ley Reformatoria del R.O.-7S.
433, 21-XII-2026, que cambió casi todos estos artículos. Los contratos anteriores a esa fecha
conservan los efectos pactados (I-3301).

Los montos están en centavos. Los términos se cuentan en días hábiles y los plazos en días de
calendario, con las definiciones del COGEP (I-601).

Lean prueba que la multa del Art. 6 nunca pasa de tres cánones, que el recargo por reparar es el
mismo para las dos partes (Arts. 5 y 7) y que la rebaja del Art. 23 es la del Código Civil.
-/

namespace LeyesEcuador.Inquilinato

open COGEP (Calendario enTermino semanaHabil)

/-! ## Arts. 1 y 51: a qué se aplica la ley -/

inductive Zona where
  | urbana
  | rural
  deriving Repr, DecidableEq

/-- Destino del inmueble. -/
inductive Uso where
  | vivienda
  | viviendaYTaller
  | viviendaYComercio
  | otro
  deriving Repr, DecidableEq

/-- Uso de vivienda, solo o combinado con taller o comercio. -/
def Uso.incluyeVivienda : Uso → Bool
  | .otro => false
  | _ => true

/-- Relación de la que nace la controversia. -/
inductive Relacion where
  | arrendamiento (zona : Zona) (uso : Uso) (sujetoAlCodigoDeComercio : Bool)
  | anticresis (uso : Uso)
  | vecindad (enPropiedadHorizontal : Bool)
  deriving Repr, DecidableEq

/-- Cuánto de la ley se aplica. -/
inductive Alcance where
  | todaLaLey
  /-- Competencia, procedimiento y los Arts. 4, 5 y 13. -/
  | soloProcedimiento
  | ninguno
  deriving Repr, DecidableEq

/-- Art. 1: "La presente Ley es de aplicación obligatoria en los perímetros urbanos del
territorio nacional" y "Se excluyen del ámbito de aplicación los contratos de arrendamiento que
se sujeten al Código de Comercio". Art. 51: los "locales para la vivienda, vivienda y taller y
vivienda y comercio en los perímetros rurales", el anticresis de esos locales y la vecindad en
propiedad horizontal se sujetan a la ley "solo en lo referente a competencia y procedimiento",
y "Regirá también para estos contratos las disposiciones de los artículos 4, 5 y 13." El Art. 51
nombra también los inmuebles urbanos; a ellos se aplica toda la ley, por el Art. 1 (I-3302). -/
def alcance : Relacion → Alcance
  | .arrendamiento _ _ true => .ninguno
  | .arrendamiento .urbana _ false => .todaLaLey
  | .arrendamiento .rural uso false =>
    if uso.incluyeVivienda then .soloProcedimiento else .ninguno
  | .anticresis uso => if uso.incluyeVivienda then .soloProcedimiento else .ninguno
  | .vecindad enPropiedadHorizontal =>
    if enPropiedadHorizontal then .soloProcedimiento else .ninguno

/-- Los límites al canon, la garantía y el plazo mínimo solo protegen al arriendo urbano. -/
theorem toda_la_ley_solo_urbano (r : Relacion) (h : alcance r = .todaLaLey) :
    ∃ uso, r = .arrendamiento .urbana uso false := by
  cases r with
  | arrendamiento zona uso comercio =>
    cases zona <;> cases uso <;> cases comercio <;>
      simp_all [alcance, Uso.incluyeVivienda]
  | anticresis uso => cases uso <;> simp [alcance, Uso.incluyeVivienda] at h
  | vecindad ph => cases ph <;> simp [alcance] at h

/-- Una casa arrendada en el campo solo tiene el procedimiento; un local rural sin vivienda, ni
eso. -/
example : alcance (.arrendamiento .rural .vivienda false) = .soloProcedimiento ∧
    alcance (.arrendamiento .rural .otro false) = .ninguno := by decide

/-! ## Art. 3: condiciones del inmueble -/

/-- Art. 3, letra a): servicios higiénicos, "siquiera uno para cada piso de la casa"; "Cuando en
un mismo piso hubiere dos o más departamentos independientes, cada uno de ellos deberá tener,
por lo menos, un servicio higiénico completo y exclusivo". Mínimo de servicios de un piso. -/
def serviciosDelPiso (departamentos : Nat) : Nat :=
  if 2 ≤ departamentos then departamentos else 1

/-- Mínimo de una casa, dado el número de departamentos de cada piso. -/
def serviciosDeLaCasa (pisos : List Nat) : Nat := (pisos.map serviciosDelPiso).sum

/-- Hay al menos un servicio higiénico por piso. -/
theorem al_menos_uno_por_piso (pisos : List Nat) : pisos.length ≤ serviciosDeLaCasa pisos := by
  induction pisos with
  | nil => simp [serviciosDeLaCasa]
  | cons d ds ih =>
    simp only [serviciosDeLaCasa, List.map_cons, List.sum_cons, List.length_cons,
      serviciosDelPiso] at *
    split <;> omega

/-- Una planta baja con un local, un piso con tres departamentos y otro con dos: seis. -/
example : serviciosDeLaCasa [1, 3, 2] = 6 := by decide

/-- Condiciones del inmueble según el Art. 3. -/
structure Condiciones where
  serviciosHigienicos : Bool
  aireacionYLuz : Bool
  aguaYLuzElectrica : Bool
  hayAguaYLuzEnElSector : Bool
  peligroDeRuina : Bool
  certificadoDeDesinfeccion : Bool
  deriving Repr, DecidableEq

/-- Art. 3: letra b) "Tener aireación y luz suficientes para las habitaciones"; letra c) agua
potable y luz eléctrica "en los sectores urbanos donde existen estos servicios"; letra d) "No
ofrecer peligro de ruina"; letra e) sin plagas, "lo que se acreditará mediante un certificado de
desinfección y control de plagas". "La obtención y el costo del certificado corresponderán al
arrendador". -/
def esArrendable (c : Condiciones) : Bool :=
  c.serviciosHigienicos && c.aireacionYLuz && (c.aguaYLuzElectrica || !c.hayAguaYLuzEnElSector)
    && !c.peligroDeRuina && c.certificadoDeDesinfeccion

example : esArrendable ⟨true, true, false, false, false, true⟩ = true ∧
    esArrendable ⟨true, true, false, true, false, true⟩ = false := by decide

/-! ## Arts. 4 y 5: reparaciones a cargo del arrendador -/

/-- Lo que hizo el arrendador después de que se le notificó la deficiencia. Los días se numeran
como en el calendario del COGEP. -/
structure Respuesta where
  objetaLasReparaciones : Bool
  /-- Día en que las inició, si las inició. -/
  inicio : Option Nat
  /-- Venció el plazo razonable y no las concluyó. -/
  excedioElPlazoRazonable : Bool
  deriving Repr, DecidableEq

/-- Art. 4: la reparación es del arrendador "siempre que el deterioro no sea imputable al
arrendatario". Este puede ejercer sus derechos si el arrendador, "dentro del término de quince
días siguientes a la notificación, objeta las reparaciones o, habiéndolas aceptado, no las
inicia dentro del mismo término o, una vez iniciadas, no las concluye dentro de un plazo
razonable". El silencio cuenta como no haberlas iniciado (I-3303). El desgaste ordinario no da
derecho por sí solo, "salvo que afecte las condiciones exigidas en el artículo 3". -/
def arrendatarioPuedeActuar (cal : Calendario) (afectaCondiciones imputableAlArrendatario : Bool)
    (notificacion hoy : Nat) (r : Respuesta) : Bool :=
  afectaCondiciones && !imputableAlArrendatario &&
    (r.objetaLasReparaciones ||
      match r.inicio with
      | some dia => (decide (notificacion < dia) && !enTermino cal 15 notificacion dia) ||
          r.excedioElPlazoRazonable
      | none => decide (notificacion < hoy) && !enTermino cal 15 notificacion hoy)

/-- Notificación un lunes (día 0) sin respuesta: el término de quince días hábiles vence el
lunes de la cuarta semana (día 21) y el martes el arrendatario ya puede actuar. -/
example : arrendatarioPuedeActuar (semanaHabil []) true false 0 21 ⟨false, none, false⟩ = false ∧
    arrendatarioPuedeActuar (semanaHabil []) true false 0 22 ⟨false, none, false⟩ = true := by
  decide

/-- El daño que causó el propio arrendatario nunca le da derecho. -/
theorem imputable_no_da_derecho (cal : Calendario) (a : Bool) (n h : Nat) (r : Respuesta) :
    arrendatarioPuedeActuar cal a true n h r = false := by
  simp [arrendatarioPuedeActuar]

/-- Art. 4: ante un riesgo para las personas, la habitabilidad o el propio inmueble, el
arrendatario repara "sin necesidad de autorización judicial previa" y lo comunica "dentro del
plazo máximo de setenta y dos horas contado desde su realización". -/
def comunicacionUrgenteOportuna (horasDesdeLaReparacion : Nat) : Bool :=
  decide (horasDesdeLaReparacion ≤ 72)

/-- Art. 4: "El arrendador estará obligado a reembolsar los valores debidamente justificados que
correspondan a las reparaciones indispensables efectuadas", si el deterioro no es imputable al
arrendatario. La ley no dice que la comunicación tardía haga perder el reembolso (I-3304). -/
def reembolsoUrgente (hayRiesgo imputableAlArrendatario : Bool) (justificado : Nat) : Nat :=
  if hayRiesgo && !imputableAlArrendatario then justificado else 0

/-- Art. 5: vencido el plazo que fijó el juez o el acta de mediación, el arrendatario puede
reparar "y descontar de los cánones de arrendamiento el monto efectivamente invertido y
debidamente justificado, incrementado en un 10 % por la mora". -/
def descuentoPorReparar (vencioElPlazo : Bool) (invertido : Nat) : Nat :=
  if vencioElPlazo then invertido + porcentaje 10 invertido else 0

/-- La reparación urgente se reembolsa sin el recargo del 10 %, que solo corre cuando venció un
plazo judicial o de mediación. -/
theorem urgente_no_pasa_del_descuento (riesgo imputable : Bool) (v : Nat) :
    reembolsoUrgente riesgo imputable v ≤ descuentoPorReparar true v := by
  unfold reembolsoUrgente descuentoPorReparar
  split
  · simp
  · exact Nat.zero_le _

/-! ## Art. 6: multas al arrendador -/

/-- Art. 6: por no reparar, cortar los servicios básicos, causar daños o perturbar el uso, "una
multa equivalente a un canon mensual de arrendamiento vigente a la fecha del incumplimiento,
pagadera en favor del arrendatario afectado". "En caso de reincidencia, la multa equivaldrá a
tres cánones de arrendamiento." Si la conducta obligó a desocupar, la multa es "equivalente a
tres cánones mensuales de arrendamiento vigentes a la fecha de la desocupación". Hay una sola
multa: la de desocupación no se suma a la de reincidencia (I-3305). -/
def multaAlArrendador (canonAlIncumplir : Nat) (reincide : Bool)
    (canonAlDesocupar : Option Nat) : Nat :=
  match canonAlDesocupar with
  | some canon => 3 * canon
  | none => if reincide then 3 * canonAlIncumplir else canonAlIncumplir

/-- Art. 6: hay reincidencia si el arrendador, "habiendo sido sancionado mediante sentencia
ejecutoriada por cualquiera de las conductas previstas en el inciso primero, incurra nuevamente
en alguna de ellas durante la vigencia del mismo contrato de arrendamiento". -/
def hayReincidencia (sancionEjecutoriadaAnterior mismoContrato : Bool) : Bool :=
  sancionEjecutoriadaAnterior && mismoContrato

/-- La multa no pasa de tres veces el mayor de los dos cánones. -/
theorem multa_hasta_tres_canones (c : Nat) (r : Bool) (d : Option Nat) :
    multaAlArrendador c r d ≤ 3 * max c (d.getD 0) := by
  unfold multaAlArrendador
  cases d with
  | some x => simp only [Option.getD_some]; omega
  | none => simp only [Option.getD_none]; split <;> omega

/-- Art. 6: si no hizo las reparaciones, "esta multa es compatible y acumulable con el derecho
reconocido al arrendatario en el artículo 5 de esta Ley". Total a favor del arrendatario. -/
def aFavorDelArrendatario (invertido canon : Nat) (reincide : Bool) : Nat :=
  descuentoPorReparar true invertido + multaAlArrendador canon reincide none

/-- Invirtió US$ 400 en un departamento de US$ 300 mensuales: recupera US$ 440 y recibe una multa
de US$ 300. Si el arrendador reincide, la multa es de US$ 900. -/
example : aFavorDelArrendatario (usd 400) (usd 300) false = usd 740 ∧
    aFavorDelArrendatario (usd 400) (usd 300) true = usd 1340 := by decide

/-! ## Arts. 7 y 56: daños y responsabilidad por otras personas -/

/-- Art. 7: los daños "derivados del uso indebido o negligente de él, de su familia, huéspedes,
dependientes" los repara el arrendatario. Si vence el plazo judicial o de mediación, el
arrendador puede reparar y cobrar lo invertido, "incrementados en un 10 % a causa del
incumplimiento del arrendatario". -/
def reembolsoAlArrendador (usoIndebidoONegligente vencioElPlazo : Bool) (invertido : Nat) : Nat :=
  if usoIndebidoONegligente && vencioElPlazo then invertido + porcentaje 10 invertido else 0

/-- El recargo es el mismo cuando incumple el arrendador (Art. 5) que cuando incumple el
arrendatario (Art. 7). -/
theorem mismo_recargo_para_las_dos_partes (invertido : Nat) :
    reembolsoAlArrendador true true invertido = descuentoPorReparar true invertido := rfl

/-- Art. 56: "El arrendador o subarrendador responderá por los actos indebidos o negligentes de
sus dependientes, administradores, encargados o de quienes actúen por su cuenta, cuando dichos
actos afecten el uso y goce legítimo, la conservación o la seguridad del inmueble arrendado". -/
def respondePorTerceros (actuaPorSuCuenta indebidoONegligente afectaAlInmueble : Bool) : Bool :=
  actuaPorSuCuenta && indebidoONegligente && afectaAlInmueble

/-! ## Art. 23: reducción del canon por deterioro -/

/-- Art. 23: por deterioros no imputables al arrendatario, "una reducción proporcional del canon
de arrendamiento mientras subsistan dichas condiciones". Se atiende, entre otras cosas, "al
porcentaje de la superficie o funcionalidad afectada"; aquí ese porcentaje es un dato que fijan
las partes o el juez. Es la rebaja del Código Civil. -/
def canonReducido (canon porcentajeAfectado : Nat) : Nat :=
  canon - CodigoCivil.Arrendamiento.rebajaPorReparaciones canon porcentajeAfectado

/-- El canon reducido y la rebaja del Art. 1869 del Código Civil suman el canon entero. -/
theorem reduccion_es_la_del_codigo_civil (canon p : Nat) :
    canonReducido canon p + CodigoCivil.Arrendamiento.rebajaPorReparaciones canon p = canon := by
  have := CodigoCivil.Arrendamiento.rebaja_no_pasa_de_la_renta canon p
  unfold canonReducido
  omega

/-- Quién fijó la reducción y desde qué día. -/
inductive OrigenDeLaReduccion where
  | acuerdoOMediacion (fecha : Nat)
  | sentencia (demanda ejecutoria : Nat)
  deriving Repr, DecidableEq

/-- Art. 23: "La reducción del canon producirá efectos desde la fecha acordada por las partes o
establecida en el acta de mediación." Si la fija el juez, "producirá efectos desde la fecha de
ejecutoría de la sentencia". -/
def reduccionDesde : OrigenDeLaReduccion → Nat
  | .acuerdoOMediacion fecha => fecha
  | .sentencia _ ejecutoria => ejecutoria

/-- Art. 23: la reducción "cesará una vez efectuadas las reparaciones necesarias y restablecidas
las condiciones del inmueble". Canon que rige un día dado. -/
def canonDelDia (canon porcentajeAfectado : Nat) (origen : OrigenDeLaReduccion)
    (reparado : Option Nat) (dia : Nat) : Nat :=
  if reduccionDesde origen ≤ dia && (reparado.all (fun r => decide (dia < r))) then
    canonReducido canon porcentajeAfectado
  else canon

/-- La demora del juicio la paga el arrendatario: hasta la ejecutoria debe el canon entero. -/
theorem durante_el_juicio_canon_entero (canon p demanda ejecutoria dia : Nat) (rep : Option Nat)
    (h : dia < ejecutoria) :
    canonDelDia canon p (.sentencia demanda ejecutoria) rep dia = canon := by
  have : ¬ ejecutoria ≤ dia := by omega
  simp [canonDelDia, reduccionDesde, this]

example : canonDelDia (usd 300) 25 (.acuerdoOMediacion 10) none 10 = usd 225 ∧
    canonDelDia (usd 300) 25 (.acuerdoOMediacion 10) (some 40) 40 = usd 300 := by decide

/-! ## Art. 26: muebles que no se entregan -/

/-- Art. 26: si pagó de más mientras faltaban los muebles, "tendrá derecho a su reintegro o
compensación". Reintegro por `meses` meses pagados a canon entero. -/
def reintegroPorMuebles (canon porcentajeAfectado meses : Nat) : Nat :=
  (canon - canonReducido canon porcentajeAfectado) * meses

/-- Art. 26: si los bienes "hubieren sido determinantes para la celebración del contrato, y el
arrendador no subsanare el incumplimiento dentro del término de diez días contados desde la
recepción de la notificación", el arrendatario puede terminar el contrato por su cuenta. -/
def puedeTerminarPorMuebles (cal : Calendario) (determinantes : Bool) (recepcion hoy : Nat)
    (subsanado : Bool) : Bool :=
  determinantes && !subsanado && decide (recepcion < hoy) && !enTermino cal 10 recepcion hoy

/-- Notificación recibida un lunes (día 0): el término vence el lunes de la tercera semana. -/
example : puedeTerminarPorMuebles (semanaHabil []) true 0 14 false = false ∧
    puedeTerminarPorMuebles (semanaHabil []) true 0 15 false = true ∧
    puedeTerminarPorMuebles (semanaHabil []) false 0 15 false = false := by decide

end LeyesEcuador.Inquilinato
