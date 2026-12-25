import LeyesEcuador.FuncionLegislativa.LoflLeyes
import LeyesEcuador.Constitucion.FinanzasPublicas
import LeyesEcuador.LOGJCC.ControlAbstracto

/-!
# Trámite urgente, sanción y objeción (Ley Orgánica de la Función Legislativa, Arts. 59 y 62 a 65)

Autor: Daniel Sánchez

El calendario de los proyectos urgentes en materia económica, el envío a la
Presidencia de la República y lo que pasa si objeta el proyecto.

El Art. 64 quedó por detrás de la Constitución. Pide dos tercios para ratificar un
texto frente a una objeción parcial, como decía el Art. 138 de la Constitución
hasta 2024. La enmienda publicada en el R.O.-3S. 568, 30-V-2024, bajó esa mayoría a
la absoluta, y esta ley no se ajustó (I-2612).
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Arts. 59 y 62: proyectos urgentes en materia económica -/

/-- Art. 59: las comisiones informan "dentro del plazo de diez días, contado a partir de la fecha de
inicio del tratamiento del proyecto de ley", y "En ningún caso, la comisión especializada podrá
emitir su informe en un plazo menor a cinco días." -/
def informeUrgenteATiempo (dias : Nat) : Bool := decide (5 ≤ dias) && decide (dias ≤ 10)

/-- Art. 59: la ciudadanía es escuchada por "un plazo no menor a los cinco primeros días". -/
def diasCiudadaniaUrgente : Nat := 5

/-- El informe urgente más rápido sale justo cuando termina el tiempo de la ciudadanía. En el
trámite ordinario quedan cinco días entre lo uno y lo otro (`participacion_cabe_en_el_minimo`). -/
theorem urgente_sin_holgura : informeUrgenteATiempo diasCiudadaniaUrgente = true := by decide

/-- Ningún informe urgente a tiempo valdría en el trámite ordinario: el máximo de uno, diez días,
está por debajo del mínimo del otro, veinte. -/
theorem urgente_y_ordinario_no_se_cruzan (d : Nat) (p : Option Nat)
    (h : informeUrgenteATiempo d = true) : informePrimerDebateATiempo d p false = false := by
  simp only [informeUrgenteATiempo, Bool.and_eq_true, decide_eq_true_eq] at h
  have : ¬ 20 ≤ d := by omega
  simp [informePrimerDebateATiempo, this]

/-- Los pasos con plazo del trámite urgente, en horas: informe para primer debate (Art. 59, diez
días); informe para segundo debate (Art. 62: "Transcurrido el plazo de cuatro días, contado a partir
del cierre de la sesión del Pleno"); inclusión en el orden del día (Art. 62: "Concluido el plazo de
cuarenta y ocho horas, contado desde la distribución de los informes"); y texto final (Art. 62: "en
el plazo máximo de cuarenta y ocho horas desde el pedido de suspensión del punto del orden del
día"). -/
def horasDelTramiteUrgente : List Nat := [10 * 24, 4 * 24, 48, 48]

/-- Suman 18 de los 30 días. Para calificar el proyecto, convocar y hacer los dos debates quedan
doce. -/
theorem urgente_deja_doce_dias : horasDelTramiteUrgente.sum + 12 * 24 = 30 * 24 := by decide

/-- El CAL tiene sesenta días para calificar un proyecto (Art. 56), y el Art. 56 no trae una regla
distinta para los urgentes. Si usara ese plazo, el proyecto ya sería decreto ley: los treinta días
del Art. 140 de la Constitución corren desde la recepción. -/
theorem calificacion_no_cabe_en_la_urgencia :
    seVuelveDecretoLey diasParaCalificar false = true := by decide

/-- Art. 62: "Cuando en el plazo de treinta días, la Asamblea Nacional no apruebe, modifique o
niegue el proyecto calificado de urgente en materia económica, la Presidenta o el Presidente de la
República lo promulgará como decreto ley". Los días corren desde que la Asamblea recibe el proyecto,
como dice la Constitución (I-2613). -/
def urgenteEsDecretoLey (diasDesdeLaRecepcion : Nat) (aprobadoModificadoONegado : Bool) : Bool :=
  seVuelveDecretoLey diasDesdeLaRecepcion aprobadoModificadoONegado

/-- Una votación sin resultado no detiene el decreto ley: si nadie reúne 77 votos para aprobar ni
para archivar, el día 31 rige el texto de la Presidencia. -/
theorem sin_mayoria_gana_el_decreto (v : Nat) (hv : v ≤ 76) (hc : 151 - v ≤ 76) :
    urgenteEsDecretoLey 31 (apruebaLey .otra v 151 || archivaProyecto (151 - v) 151) = true := by
  have h1 : absolutaLofl v 151 = false := by
    rw [← Bool.not_eq_true, absolutaLofl_iff]; omega
  have h2 : absolutaLofl (151 - v) 151 = false := by
    rw [← Bool.not_eq_true, absolutaLofl_iff]; omega
  simp [urgenteEsDecretoLey, seVuelveDecretoLey, apruebaLey, archivaProyecto, h1, h2]

/-! ## Art. 63: envío y sanción -/

/-- Art. 63: "Como tiempo máximo, a los dos días hábiles siguientes luego de la aprobación del
proyecto de ley", la Presidencia de la Asamblea lo envía a la de la República. -/
def envioATiempo (cal : COGEP.Calendario) (aprobacion envio : Nat) : Bool :=
  COGEP.enTermino cal 2 aprobacion envio

/-- Aprobada un viernes (día 4), la ley puede enviarse hasta el martes (día 8). -/
example : envioATiempo (COGEP.semanaHabil []) 4 8 = true ∧
    envioATiempo (COGEP.semanaHabil []) 4 9 = false := by decide

/-- Art. 63: "Sancionado el proyecto de ley o de no haber objeciones dentro del plazo máximo de
treinta días posteriores a su recepción por parte de la Presidenta o Presidente de la República, se
promulgará la ley". -/
def sancionadaPorSilencio (dias : Nat) (objetado : Bool) : Bool := !objetado && decide (30 < dias)

/-- Es la regla del Art. 137 de la Constitución. -/
theorem silencio_como_art137 (d : Nat) (o : Bool) :
    sancionadaPorSilencio d o = promulgadaPorSilencio d o := rfl

/-! ## Art. 64: objeción total -/

/-- Art. 64: tras una objeción total, la Asamblea puede volver a considerar el proyecto "solamente
después de un año contado a partir de la fecha de la objeción" y "ratificarlo en un solo debate, con
el voto favorable de la mayoría calificada de sus miembros". -/
def ratificaObjecionTotal (dias debates votos miembros : Nat) : Bool :=
  decide (365 ≤ dias) && debates == 1 && calificada votos miembros

/-- Coincide con el Art. 138 de la Constitución. -/
theorem objecion_total_como_art138 (d v n : Nat) :
    ratificaObjecionTotal d 1 v n = ratificaTrasObjecionTotal d v n := by
  simp [ratificaObjecionTotal, ratificaTrasObjecionTotal, calificada]

/-! ## Art. 64: objeción parcial -/

/-- Art. 64: la objeción parcial trae "un texto alternativo por artículos y en ningún caso por
secciones, capítulos, títulos o libros. Tampoco podrá incluir materias no contempladas en el
proyecto". -/
def objecionParcialValida (textoPorArticulos materiasNuevas : Bool) : Bool :=
  textoPorArticulos && !materiasNuevas

/-- Art. 64: la Asamblea se allana "con el voto favorable de la mayoría de las y los asistentes a la
sesión", que se toma como la mayoría simple del Art. 8, la mitad más uno de los presentes
(I-2632). -/
def seAllana (dias votos presentes : Nat) : Bool :=
  decide (dias ≤ 30) && mayoriaSimple votos presentes

/-- El texto de un artículo objetado, con la regla de esta ley.

Art. 64: "También podrá ratificar el proyecto inicialmente aprobado, en todo o en parte, con el voto
favorable de la mayoría calificada de sus miembros." Y "Si la Asamblea Nacional no considera la
objeción, no se allana expresamente o no se ratifica en su texto en el plazo señalado, se entenderá
que se allanó, de manera tácita, a esta". -/
def textoTrasObjecionLofl : DecisionParcial → TextoPublicado
  | .ratificar dia votos miembros =>
      if dia ≤ 30 && calificada votos miembros then .original else .conObjecion
  | _ => .conObjecion

/-- Lo que se ratifica con esta ley se ratifica también con la Constitución. -/
theorem ratificar_lofl_alcanza_art138 (dia v n : Nat) (hn : 4 ≤ n)
    (h : textoTrasObjecionLofl (.ratificar dia v n) = .original) :
    textoTrasObjecionParcial (.ratificar dia v n) = .original := by
  simp only [textoTrasObjecionLofl] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have := dos_tercios_es_mayoria_de_la_asamblea v n hn hc.2
    simp [textoTrasObjecionParcial, plazoObjecion, hc.1, this]
  · cases h

/-- Al revés no, desde la enmienda de 2024: con 151 integrantes, entre 77 y 100 votos la
Constitución publica el texto de la Asamblea y esta ley, el de la Presidencia. El modelo escribe la
regla de la ley tal como está impresa; en ese choque la Constitución prevalece por su Art. 424
(I-2612). -/
theorem choque_con_art138 (v : Nat) (h1 : 77 ≤ v) (h2 : v ≤ 100) (dia : Nat) (hd : dia ≤ 30) :
    textoTrasObjecionParcial (.ratificar dia v 151) = .original ∧
      textoTrasObjecionLofl (.ratificar dia v 151) = .conObjecion := by
  have ha : mayoriaDeLaAsamblea v 151 = true := by
    simp only [mayoriaDeLaAsamblea, decide_eq_true_eq]; omega
  have hc : calificada v 151 = false := by
    simp only [calificada, alMenos, decide_eq_false_iff_not]; omega
  simp [textoTrasObjecionParcial, textoTrasObjecionLofl, plazoObjecion, hd, ha, hc]

/-- El texto de la Presidencia gana si nadie decide, y le bastan 40 votos con 77 presentes si la
Asamblea vota. Mantener el de la Asamblea pide 101 según esta ley. -/
theorem allanarse_cuesta_menos :
    seAllana 30 40 77 = true ∧ textoTrasObjecionLofl .nada = .conObjecion ∧
      textoTrasObjecionLofl (.ratificar 30 100 151) = .conObjecion ∧
      textoTrasObjecionLofl (.ratificar 30 101 151) = .original := by decide

/-- Art. 64: "Si la objeción es parcial y también por inconstitucionalidad, se resolverá primero la
objeción por inconstitucionalidad, en cuyo caso se suspenderá el plazo de treinta días", "el que
empezará a correr desde la fecha en que la Corte Constitucional notifica a la Asamblea Nacional su
dictamen". Último día para decidir sobre la objeción parcial. -/
def ultimoDiaObjecionParcial (entrega : Nat) (notificacionDelDictamen : Option Nat) : Nat :=
  match notificacionDelDictamen with
  | none => entrega + 30
  | some n => n + 30

/-- Los treinta días se cuentan enteros desde el dictamen: lo que corrió antes no se descuenta. -/
theorem dictamen_reinicia_el_plazo (entrega demora : Nat) :
    ultimoDiaObjecionParcial entrega (some (entrega + demora))
      = ultimoDiaObjecionParcial entrega none + demora := by
  simp only [ultimoDiaObjecionParcial]
  omega

/-! ## Art. 65: objeción por inconstitucionalidad -/

/-- Art. 65: el dictamen "lo emitirá dentro del plazo de treinta días desde la remisión de la
documentación". Es el plazo del Art. 131 de la LOGJCC, que cuenta igual, y el del Art. 139 de la
Constitución. -/
def diasDictamenLofl : Nat := 30

theorem dictamen_tres_normas :
    diasDictamenLofl = plazoDictamenCC ∧ diasDictamenLofl = LOGJCC.diasDictamenObjecion := ⟨rfl, rfl⟩

/-- Art. 65: si la inconstitucionalidad es parcial, el proyecto va a la comisión "dentro del plazo
máximo de tres días desde su notificación"; la comisión informa "En el plazo máximo de quince días,
desde la recepción del dictamen de inconstitucionalidad"; y el informe entra "dentro de los
siguientes cinco días en el orden del día". Los quince días se cuentan desde que la comisión recibe
el dictamen, al cabo de los tres (I-2631). -/
def diasParaIncorporarElDictamen : Nat := 3 + 15 + 5

/-- Con los treinta días de la Corte, una objeción por inconstitucionalidad parcial puede tomar 53
días antes de volver al Pleno, más los diez que da la LOGJCC para remitir la documentación. -/
theorem objecion_constitucional_en_63_dias :
    LOGJCC.diasRemisionObjecion + diasDictamenLofl + diasParaIncorporarElDictamen = 63 := by decide

/-- Quién dicta el último acto después del dictamen. Art. 65: con inconstitucionalidad total el
proyecto "será archivado"; con la parcial, el texto corregido "será enviado para la respectiva
sanción"; y si no la hay, "la Asamblea Nacional promulgará y ordenará la publicación del proyecto de
ley". La última regla vale "En los casos de exclusiva objeción parcial o total por razones de
inconstitucionalidad". Si además hubo otra objeción parcial, falta resolverla. -/
def destinoTrasDictamenLofl (d : DictamenCC) (soloPorInconstitucionalidad : Bool) :
    Option DestinoProyecto :=
  match d with
  | .sinInconstitucionalidad => if soloPorInconstitucionalidad then some .promulgado else none
  | .inconstitucionalidadTotal => some .archivado
  | .inconstitucionalidadParcial => some .enmendadoPasaASancion

/-- Cuando la única objeción es la de inconstitucionalidad, el destino es el del Art. 139 de la
Constitución. -/
theorem destino_como_art139 (d : DictamenCC) :
    destinoTrasDictamenLofl d true = some (destinoTrasDictamen d) := by
  cases d <;> rfl

end LeyesEcuador.FuncionLegislativa
