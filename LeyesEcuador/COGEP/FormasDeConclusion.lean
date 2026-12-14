import LeyesEcuador.COGEP.Terminos

/-!
# Retiro, desistimiento, allanamiento y abandono (COGEP, Arts. 236 a 240, 243, 245 a 249 y 325)

Autor: Daniel Sánchez

Formas extraordinarias de conclusión del proceso. El abandono corre en un plazo de seis meses que
se cuenta con el Art. 33 del Código Civil (Art. 245), no en días hábiles: el modelo usa las fechas
de `Terminos.lean` (I-604). El plazo termina a la medianoche de su último día; el abandono se
puede declarar desde el día siguiente (I-608).
-/

namespace LeyesEcuador.COGEP

/-! ## Art. 236: retiro de la demanda -/

/-- Art. 236: "La parte actora podrá retirar su demanda antes que esta haya sido citada". Y: "La
misma demanda podrá ser retirada hasta un máximo de dos ocasiones." -/
def retiroProcede (yaCitada : Bool) (retirosPrevios : Nat) : Bool :=
  !yaCitada && decide (retirosPrevios < 2)

example : retiroProcede false 1 = true ∧ retiroProcede false 2 = false := by decide

/-- Una demanda citada ya no se retira. -/
theorem citada_no_se_retira (n : Nat) : retiroProcede true n = false := rfl

/-! ## Arts. 237 a 240: desistimiento -/

/-- Art. 237: "En cualquier estado del proceso antes de la sentencia de primera instancia, la
parte actora podrá desistir de su pretensión y no podrá presentar nuevamente su demanda." Art.
239: para que el desistimiento sea válido debe ser voluntario y hecho por persona capaz, constar
en los autos con firma reconocida, ser aprobado por la o el juzgador y, si es condicional, contar
con "el consentimiento de la parte contraria para admitirlo". -/
def desistimientoValido (antesDeLaSentenciaDePrimeraInstancia voluntarioYCapaz firmaReconocida
    aprobado condicional consienteLaContraparte : Bool) : Bool :=
  antesDeLaSentenciaDePrimeraInstancia && voluntarioYCapaz && firmaReconocida && aprobado &&
    (!condicional || consienteLaContraparte)

/-- Art. 240: no pueden desistir "Quienes no pueden comprometer la causa en arbitraje", quienes
buscan eludir el provecho de la otra parte, quienes representan al Estado sin autorización del
Procurador General del Estado y "Quienes sean actores en los procesos de alimentos." -/
def puedeDesistir (noPuedeComprometerEnArbitraje eludeElProvechoDeOtro
    representaAlEstadoSinAutorizacion actorEnAlimentos : Bool) : Bool :=
  !(noPuedeComprometerEnArbitraje || eludeElProvechoDeOtro || representaAlEstadoSinAutorizacion ||
    actorEnAlimentos)

/-- Quien demanda alimentos nunca puede desistir. -/
theorem alimentos_no_desiste (a b c : Bool) : puedeDesistir a b c true = false := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Art. 238: el desistimiento del recurso produce "la firmeza de la providencia impugnada, salvo
que la contraparte también haya recurrido, en cuyo caso requerirá que ella también desista." -/
def providenciaQuedaFirme (desisteElRecurrente contraparteRecurrio desisteLaContraparte : Bool) :
    Bool :=
  desisteElRecurrente && (!contraparteRecurrio || desisteLaContraparte)

/-! ## Art. 243: allanamiento del Estado -/

/-- Art. 243: "Para que el Estado y sus instituciones puedan allanarse será requisito que la o el
Procurador General del Estado lo autorice expresamente. De no constar esta autorización, el
allanamiento carecerá de valor." -/
def allanamientoDelEstadoVale (autorizacionExpresaDelProcurador : Bool) : Bool :=
  autorizacionExpresaDelProcurador

/-! ## Arts. 245 a 249: abandono -/

/-- Art. 245: el abandono procede cuando las partes "hayan cesado en su prosecución durante el
plazo de seis meses contados desde el día siguiente de la notificación de la última providencia
dictada". Y: "Este plazo se contará conforme al artículo 33 del Código Civil." Art. 246: "El
término para el abandono contará desde el día siguiente de la última notificación de la última
providencia dictada". Aunque el Art. 246 dice término, se cuenta como plazo de meses de calendario
(I-609). Último día del plazo, dada la fecha de esa notificación (I-604). -/
def ultimoDiaDelAbandono (notificacion : Fecha) : Fecha :=
  ultimoDiaDelPlazo notificacion.siguiente 6

/-- El plazo de abandono ya transcurrió el día `hoy` (I-608). -/
def plazoDeAbandonoCumplido (notificacion hoy : Fecha) : Bool :=
  !hoy.noDespuesDe (ultimoDiaDelAbandono notificacion)

/-- Notificación del 31 de agosto de 2026: el plazo empieza el 1 de septiembre, su último día es
el 1 de marzo de 2027 y el abandono puede declararse desde el 2 de marzo. -/
example : ultimoDiaDelAbandono ⟨2026, 8, 31⟩ = ⟨2027, 3, 1⟩ := by decide

example : plazoDeAbandonoCumplido ⟨2026, 8, 31⟩ ⟨2027, 3, 1⟩ = false ∧
    plazoDeAbandonoCumplido ⟨2026, 8, 31⟩ ⟨2027, 3, 2⟩ = true := by decide

/-- Notificación del 30 de agosto: el plazo empieza el 31 y termina el último día de febrero. -/
example : ultimoDiaDelAbandono ⟨2026, 8, 30⟩ = ⟨2027, 2, 28⟩ := by decide

/-- Causas en las que no cabe abandono (Art. 247). -/
structure CausaDelAbandono where
  /-- Numeral 1: derechos de niñas, niños y adolescentes, incapaces, adultos mayores y personas
  con discapacidad. -/
  gruposProtegidos : Bool
  /-- Numeral 2: derechos laborales de los trabajadores. -/
  derechosLaborales : Bool
  /-- Numeral 3: procesos de carácter voluntario. -/
  voluntario : Bool
  /-- Numeral 4: acciones subjetivas contencioso administrativas. -/
  subjetivaContenciosoAdministrativa : Bool
  /-- Numeral 5: etapa de ejecución. -/
  enEjecucion : Bool
  deriving Repr, DecidableEq

/-- Art. 247: "No cabe el abandono en los siguientes casos". -/
def abandonoCabe (c : CausaDelAbandono) : Bool :=
  !(c.gruposProtegidos || c.derechosLaborales || c.voluntario ||
    c.subjetivaContenciosoAdministrativa || c.enEjecucion)

/-- Art. 245: "No se podrá declarar el abandono, transcurrido el plazo fijado en el inciso
anterior, cuando se encuentre pendiente el despacho de escritos por parte del juzgador." Art.
248: "El abandono no podrá ser declarado por la o el juzgador, ni de oficio ni a solicitud de
parte, luego que se haya realizado algún acto o presentado alguna petición, por cualquiera de los
sujetos procesales." -/
def abandonoDeclarable (c : CausaDelAbandono) (notificacion hoy : Fecha)
    (escritosPendientes actoPosterior : Bool) : Bool :=
  abandonoCabe c && plazoDeAbandonoCumplido notificacion hoy && !escritosPendientes &&
    !actoPosterior

/-- Una causa laboral del trabajador nunca se abandona, pase el tiempo que pase. -/
theorem laboral_no_se_abandona (c : CausaDelAbandono) (h : c.derechosLaborales = true)
    (n hoy : Fecha) (e a : Bool) : abandonoDeclarable c n hoy e a = false := by
  simp [abandonoDeclarable, abandonoCabe, h]

/-- Un escrito presentado después del plazo impide el abandono (Art. 248). -/
theorem acto_posterior_impide (c : CausaDelAbandono) (n hoy : Fecha) (e : Bool) :
    abandonoDeclarable c n hoy e true = false := by
  simp [abandonoDeclarable]

/-- Instancia en la que se declara el abandono (Art. 245). -/
inductive Instancia where
  | primera
  | segunda
  | casacion
  deriving Repr, DecidableEq

/-- Efecto del abandono declarado (Art. 249). -/
inductive EfectoDelAbandono where
  /-- Puede presentarse una nueva demanda desde esta fecha. -/
  | nuevaDemandaDesde (fecha : Fecha)
  /-- Art. 249: "se extinguirá el derecho y no podrá interponerse nueva demanda". -/
  | derechoExtinguido
  /-- Art. 249: "se tendrá por desistida la apelación o dicho recurso y por firme la resolución recurrida".
  -/
  | recursoDesistido
  deriving Repr, DecidableEq

/-- Art. 249: "Si se declara el abandono por primera vez en primera instancia, el demandante podrá
presentar una nueva demanda sobre las mismas pretensiones, después de seis meses contados a partir
del auto que lo declaró. Si se declara el abandono por segunda ocasión sobre la misma pretensión,
se extinguirá el derecho y no podrá interponerse nueva demanda." Los seis meses corren desde el
día siguiente al auto y la demanda cabe desde el día que sigue al último (I-608). -/
def efectoDelAbandono (instancia : Instancia) (abandonosPrevios : Nat) (auto : Fecha) :
    EfectoDelAbandono :=
  match instancia with
  | .primera =>
    if abandonosPrevios = 0 then .nuevaDemandaDesde (ultimoDiaDelPlazo auto.siguiente 6).siguiente
    else .derechoExtinguido
  | _ => .recursoDesistido

/-- El segundo abandono en primera instancia extingue el derecho. -/
theorem segundo_abandono_extingue (n : Nat) (f : Fecha) :
    efectoDelAbandono .primera (n + 1) f = .derechoExtinguido := rfl

/-- Abandono declarado el 15 de enero de 2027: la nueva demanda cabe desde el 17 de julio. -/
example : efectoDelAbandono .primera 0 ⟨2027, 1, 15⟩ = .nuevaDemandaDesde ⟨2027, 7, 17⟩ := by
  decide

/-- Art. 325: en lo contencioso tributario, "La declaración de abandono termina el proceso en favor
del sujeto activo del tributo y queda firme el acto o resolución impugnados". -/
def actoTributarioQuedaFirme (abandonoDeclarado : Bool) : Bool := abandonoDeclarado

end LeyesEcuador.COGEP
