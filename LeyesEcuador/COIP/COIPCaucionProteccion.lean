import LeyesEcuador.COIP.COIPEvidenciasCooperacion
import LeyesEcuador.COGEP.Recusacion

/-!
# Testimonio, sustitución de medidas, caución, incautación y protección (COIP, Arts. 502 a 558.1)

Autor: Daniel Sánchez

Quién no puede ser llamado a declarar (Art. 502), cuándo se revoca o se sustituye una medida
cautelar (Arts. 521 y 536), cuándo cabe la caución y cómo se ejecuta (Arts. 544 y 547), el reparto
de los valores comisados (Art. 557) y los plazos en horas de la presentación periódica, de las
órdenes especiales y del parte policial (Arts. 524, 551 y 558).

El Art. 536 se modela como quedó tras las sentencias 8-20-CN/21 y 49-21-CN/25.
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 502, 503 y 514: testimonio y remisión de grabaciones -/

/-- Art. 502, numeral 4: "Nadie podrá ser llamado a declarar en juicio penal contra su cónyuge,
pareja o parientes hasta el cuarto grado de consanguinidad o segundo de afinidad, excepto en el caso
de violencia contra la mujer o miembros del núcleo familiar, sexual y de género."

Los grados son `none` cuando no hay parentesco. -/
def puedeSerLlamadoADeclarar (conyugeOPareja : Bool) (consanguinidad afinidad : Option Nat)
    (violenciaIntrafamiliarSexualODeGenero : Bool) : Bool :=
  violenciaIntrafamiliarSexualODeGenero ||
    !(conyugeOPareja || COGEP.parienteImpedido consanguinidad afinidad)

/-- Art. 502, numeral 4: "Serán admisibles las declaraciones voluntarias de las víctimas de una
infracción o de sus parientes con independencia del grado de parentesco." -/
def testimonioDeParienteAdmisible (voluntario llamable : Bool) : Bool := voluntario || llamable

/-- El primo hermano (cuarto grado) no puede ser obligado a declarar por un robo, pero sí por
violencia intrafamiliar; el hijo del primo (quinto grado) puede ser llamado siempre. -/
example : puedeSerLlamadoADeclarar false (some 4) none false = false ∧
    puedeSerLlamadoADeclarar false (some 4) none true = true ∧
    puedeSerLlamadoADeclarar false (some 5) none false = true := by decide

/-- Art. 503, numeral 4: "Cuando existan más de veinte testigos y peritos, la o el juzgador con los
sujetos procesales determinarán cuántos y quiénes comparecerán por día." -/
def requiereCalendarioDeTestigos (testigosYPeritos : Nat) : Bool := decide (20 < testigosYPeritos)

example : requiereCalendarioDeTestigos 20 = false ∧ requiereCalendarioDeTestigos 21 = true := by
  decide

/-- Art. 514: "La o el fiscal concederá el plazo de tres días para la remisión, previniéndole de su
responsabilidad en caso de incumplimiento." Si no se remiten, "el proceso se seguirá contra ellos."
Dice si el proceso se sigue contra el director o propietario de la estación. -/
def procesoContraElMedio (diaDeLaRemision : Option Nat) : Bool :=
  match diaDeLaRemision with
  | some d => decide (3 < d)
  | none => true

/-! ## Arts. 521, 524 y 536: cambio y control de las medidas cautelares -/

/-- Art. 521: "Si desaparecen las causas que dan origen a las medidas cautelares o de protección o
si se cumple el plazo previsto en la Constitución, la o el juzgador las revocará o suspenderá de
oficio o a petición de parte." El plazo de la prisión preventiva es el de la caducidad del
Art. 541. -/
def debeRevocarseLaPrision (desaparecieronLasCausas : Bool) (penaMaximaDias diasPreso : Nat)
    (t : TiempoExcluido) (sentenciaDictada : Bool) : Bool :=
  desaparecieronLasCausas || prisionCaducada penaMaximaDias diasPreso t sentenciaDictada

/-- Cumplido el plazo de la Constitución, la revocatoria no espera a que cambien las causas. -/
example : debeRevocarseLaPrision false (anios 5) 181 ⟨0, 0, 0⟩ false = true := by decide

/-- Art. 524: el funcionario que controla la presentación periódica informa a la autoridad judicial
"dentro de las cuarenta y ocho horas siguientes al día previsto para la presentación y de forma
inmediata, si ésta no se ha producido". Horas para informar. -/
def horasInformePresentacion (sePresento : Bool) : Nat := if sePresento then 48 else 0

/-- Lo que se examina ante un pedido de sustitución de la prisión preventiva. -/
structure PedidoSustitucion where
  penaMaximaDias : Nat
  reincidente : Bool
  /-- Art. 536: no cabe la sustitución "en los delitos de peculado, sobreprecios en contratación
  pública o actos de corrupción en el sector privado." -/
  delitoExcluido : Bool
  deriving Repr, DecidableEq

/-- Art. 536: "La prisión preventiva podrá ser sustituida por las medidas cautelares establecidas en
el presente Código."

La regla vigente: solo pesa la lista de delitos. Las prohibiciones por la pena mayor a cinco años y
por la reincidencia fueron declaradas inconstitucionales (sentencias 8-20-CN/21 y 49-21-CN/25). -/
def sustitucionProcede (p : PedidoSustitucion) : Bool := !p.delitoExcluido

/-- Art. 536, texto anterior a las dos sentencias: "No cabe la sustitución en las infracciones
sancionadas con pena privativa de libertad superior a cinco años, ni en los delitos de peculado,
sobreprecios en contratación pública o actos de corrupción en el sector privado."

Art. 536, inciso final anulado: "Tampoco se podrá sustituir la prisión preventiva por otra medida
cautelar cuando se trate de un caso de reincidencia." -/
def sustitucionAntesDeLasSentencias (p : PedidoSustitucion) : Bool :=
  !p.delitoExcluido && decide (p.penaMaximaDias ≤ anios 5) && !p.reincidente

/-- Las sentencias solo ampliaron la sustitución: lo que cabía antes sigue cabiendo. -/
theorem sentencias_amplian_sustitucion (p : PedidoSustitucion)
    (h : sustitucionAntesDeLasSentencias p = true) : sustitucionProcede p = true := by
  simp only [sustitucionAntesDeLasSentencias, Bool.and_eq_true] at h
  exact h.1.1

/-- En un homicidio, o con reincidencia, el juez ya puede sustituir la prisión preventiva; en un
peculado, no. -/
example : sustitucionProcede ⟨homicidio.max, true, false⟩ = true ∧
    sustitucionAntesDeLasSentencias ⟨homicidio.max, false, false⟩ = false ∧
    sustitucionProcede ⟨anios 5, false, true⟩ = false := by decide

/-! ## Arts. 544 y 547: caución -/

/-- Datos de los que depende la caución (Art. 544). -/
structure PedidoCaucion where
  /-- Art. 544, numeral 1: "En los delitos en los que las víctimas son niñas, niños o adolescentes,
  personas con discapacidad o adultas o adultos mayores." -/
  victimaDeAtencionPrioritaria : Bool
  penaMaximaDias : Nat
  /-- Art. 544, numeral 3: "Cuando la persona procesada por cualquier motivo ocasione la ejecución
  de la caución." -/
  ocasionoLaEjecucion : Bool
  /-- Art. 544, numeral 4: "En delitos contra la inviolabilidad de la vida, secuestro en sus
  diferentes tipos, de violencia contra la mujer o miembros del núcleo familiar y delitos contra la
  integridad sexual y reproductiva." -/
  delitoExcluido : Bool
  /-- Art. 544, numeral 5: "cuando el presunto infractor haya sido condenado con anterioridad por un
  delito que atente contra el mismo bien jurídico protegido." -/
  condenaPreviaMismoBien : Bool
  deriving Repr, DecidableEq

/-- Art. 544, numeral 2: no se admite caución "En los delitos cuya pena máxima privativa de libertad
sea superior a cinco años." Las cinco causas del artículo son independientes: basta una. -/
def caucionAdmisible (p : PedidoCaucion) : Bool :=
  !p.victimaDeAtencionPrioritaria && decide (p.penaMaximaDias ≤ anios 5) &&
    !p.ocasionoLaEjecucion && !p.delitoExcluido && !p.condenaPreviaMismoBien

/-- Solo hay caución en los delitos de prisión del Art. 541, numeral 4. -/
theorem caucion_solo_en_prision (p : PedidoCaucion) (h : caucionAdmisible p = true) :
    claseDelito p.penaMaximaDias = .prision := by
  simp only [caucionAdmisible, Bool.and_eq_true, decide_eq_true_eq] at h
  have h' : ¬anios 5 < p.penaMaximaDias := by have := h.1.1.1.2; omega
  simp [claseDelito, h']

example : caucionAdmisible ⟨false, anios 5, false, false, false⟩ = true ∧
    caucionAdmisible ⟨false, anios 7, false, false, false⟩ = false := by decide

/-- Art. 547, numeral 2: el plazo para que el garante presente a la persona procesada "no podrá ser
mayor a diez días bajo apercibimiento de ejecutarse la caución. Si en el plazo fijado el garante no
presenta a la persona procesada, se ejecutará la caución."

`plazoFijado` es el que concede el juez; más de diez días no valen. Sin garante, la caución se
ejecuta por la sola falta a la audiencia (numeral 1). -/
def caucionSeEjecuta (hayGarante : Bool) (plazoFijado : Nat) (diaDePresentacion : Option Nat) :
    Bool :=
  !hayGarante ||
    match diaDePresentacion with
    | some d => decide (min plazoFijado 10 < d)
    | none => true

example : caucionSeEjecuta true 15 (some 11) = true ∧ caucionSeEjecuta true 15 (some 10) = false :=
  by decide

/-- Art. 547, numeral 3: "Hecha efectiva la caución, su monto se destinará a garantizar la reparación
integral. De haber excedente, se devolverá al obligado." Devuelve lo que va a la reparación y el
excedente. -/
def destinoDeLaCaucion (caucion reparacion : Nat) : Nat × Nat :=
  (min caucion reparacion, caucion - reparacion)

theorem caucion_se_reparte_entera (c r : Nat) :
    (destinoDeLaCaucion c r).1 + (destinoDeLaCaucion c r).2 = c := by
  simp only [destinoDeLaCaucion]; omega

/-! ## Arts. 551 y 557: órdenes especiales e incautación -/

/-- Art. 551: las medidas para inmovilizar bienes "se resolverán en audiencia oral, pública y
contradictoria en el plazo perentorio de veinticuatro horas." -/
def horasInmovilizacionDeBienes : Nat := 24

/-- Reparto de la cuenta especial de bienes comisados, en centavos. -/
structure RepartoComiso where
  reparacionIntegral : Nat
  seguridad : Nat
  politicaCriminal : Nat
  deriving Repr, DecidableEq

/-- Art. 557, numeral 6: "De los valores de la cuenta especial, el sesenta por ciento se abonará a la
reparación integral ordenada en sentencia, un veinte por ciento se destinará para el fortalecimiento
de la Policía Nacional".

Art. 557, numeral 6: "un veinte por ciento se destinará a la entidad rectora de la política
criminal." Los centavos que no se dividen quedan en la reparación integral (I-530). -/
def repartoComiso (valor : Nat) : RepartoComiso :=
  let parte := porcentaje 20 valor
  ⟨valor - 2 * parte, parte, parte⟩

/-- El reparto entrega todo el valor y la reparación nunca recibe menos del 60 %. -/
theorem reparto_comiso_completo (v : Nat) :
    (repartoComiso v).reparacionIntegral + (repartoComiso v).seguridad +
        (repartoComiso v).politicaCriminal = v ∧
      60 * v ≤ 100 * (repartoComiso v).reparacionIntegral := by
  simp only [repartoComiso, porcentaje]; omega

example : repartoComiso 100003 = ⟨60003, 20000, 20000⟩ := by decide

/-- Art. 557, numeral 12: "En caso de que hubiera transcurrido un año desde la suspensión del proceso
por la falta de comparecencia del procesado al juicio, los bienes incautados podrán ser enajenados
anticipadamente." -/
def enajenacionPorAusencia (diasDesdeLaSuspension : Nat) : Bool :=
  decide (anios 1 ≤ diasDesdeLaSuspension)

/-! ## Arts. 558 y 558.1: medidas de protección -/

/-- Art. 558: el parte de la Policía "será remitido dentro de las veinticuatro horas siguientes a la
autoridad competente."

Art. 558, numeral 12: en violencia contra la mujer o miembros del núcleo familiar, "la o el juzgador
fijará simultáneamente una pensión que permita la subsistencia de las personas perjudicadas por la
agresión de conformidad con la normativa sobre la materia, salvo que ya tenga una pensión. En caso
de ratificarse la presunción de inocencia del procesado, la medida se revocará." -/
def horasParteDeViolencia : Nat := 24

/-- Si rige la pensión provisional del numeral 12. -/
def rigePensionProvisional (violenciaIntrafamiliar yaTienePension inocenciaRatificada : Bool) :
    Bool :=
  violenciaIntrafamiliar && !yaTienePension && !inocenciaRatificada

/-- Art. 558.1, numeral 4: "Pago provisional del apoyo de subsistencia para los hijos e hijas menores
de veintiún años; o, en situación de discapacidad sin límite de edad, personas adultas mayores y
demás dependientes que se encontraban a cargo de las víctimas de femicidio u otras muertes violentas
por razones de género." -/
def recibeApoyoDeSubsistencia (hijo : Bool) (edad : Nat) (discapacidad dependiente : Bool) : Bool :=
  (hijo && (decide (edad < 21) || discapacidad)) || dependiente

example : recibeApoyoDeSubsistencia true 20 false false = true ∧
    recibeApoyoDeSubsistencia true 21 false false = false ∧
    recibeApoyoDeSubsistencia true 40 true false = true := by decide

end LeyesEcuador.COIP
