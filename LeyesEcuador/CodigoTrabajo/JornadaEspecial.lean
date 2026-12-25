import LeyesEcuador.CodigoTrabajo.Descansos
import LeyesEcuador.CodigoTrabajo.Menores

/-!
# Jornadas especiales (Código del Trabajo, Arts. 47.1, 47.2, 48, 49 y 56 a 60)

Autor: Daniel Sánchez

Reducción y prolongación de la jornada, jornada de adolescentes y nocturna,
tope diario por contrato, división de la jornada, funciones de confianza,
horas no laboradas y recuperación de horas. Las horas son números naturales y
el dinero va en centavos.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 47.1: reducción excepcional de la jornada -/

/-- Una reducción excepcional de la jornada. -/
structure ReduccionJornada where
  /-- Horas semanales que quedan. -/
  horasSemanales : Nat
  /-- Meses del primer período. -/
  mesesIniciales : Nat
  /-- Meses de la renovación (0 si no se renovó). -/
  mesesRenovacion : Nat
  /-- "previo acuerdo entre empleador y trabajador o trabajadores" -/
  hayAcuerdo : Bool
  /-- "previa autorización del Ministerio rector del Trabajo" -/
  autorizada : Bool
  deriving Repr

/-- Art. 47.1: "En casos excepcionales, previo acuerdo entre empleador y
trabajador o trabajadores, y por un período no mayor a seis meses renovables
por seis meses más por una sola ocasión, la jornada de trabajo referida en el
artículo 47 podrá ser disminuida, previa autorización del Ministerio rector del
Trabajo, hasta un límite no menor a treinta horas semanales."

El límite superior es el de 40 horas del Art. 47 (con 40 no hay reducción). -/
def reduccionValida (r : ReduccionJornada) : Bool :=
  r.hayAcuerdo && r.autorizada && 30 ≤ r.horasSemanales && r.horasSemanales ≤ 40 &&
    r.mesesIniciales ≤ 6 && r.mesesRenovacion ≤ 6

/-- Una reducción válida dura a lo sumo doce meses. -/
theorem reduccion_dura_doce_meses (r : ReduccionJornada)
    (h : reduccionValida r = true) : r.mesesIniciales + r.mesesRenovacion ≤ 12 := by
  simp only [reduccionValida, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Una reducción válida deja al menos 30 horas semanales. -/
theorem reduccion_minimo_treinta (r : ReduccionJornada)
    (h : reduccionValida r = true) : 30 ≤ r.horasSemanales := by
  simp only [reduccionValida, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Art. 47.1: "Respecto de los ejercicios económicos en que acordó la
modificación de la jornada de trabajo, el empleador sólo podrá repartir
dividendos a sus accionistas si previamente cancela a los trabajadores las
horas que se redujeron mientras duró la medida."

Lo adeudado son las horas que se redujeron, a razón del valor hora, durante
`semanas` semanas. -/
def deudaPorHorasReducidas (horasSemanales semanas : Nat) (valorHora : Centavos) :
    Centavos :=
  (40 - horasSemanales) * semanas * valorHora

/-- Se pueden repartir dividendos solo si lo pagado cubre lo adeudado. -/
def puedeRepartirDividendos (adeudado pagado : Centavos) : Bool :=
  adeudado ≤ pagado

/-- Sin reducción no hay deuda. -/
theorem sin_reduccion_sin_deuda (semanas : Nat) (valorHora : Centavos) :
    deudaPorHorasReducidas 40 semanas valorHora = 0 := by
  simp [deudaPorHorasReducidas]

/-- Art. 47.1: "De producirse despidos las indemnizaciones y bonificaciones, se
calcularán sobre la última remuneración recibida por el trabajador antes del
ajuste de la jornada". -/
def baseDeIndemnizacion (remuneracionAntesDelAjuste : Centavos)
    (_remuneracionReducida : Centavos) : Centavos :=
  remuneracionAntesDelAjuste

/-- La base de la indemnización no es menor que la remuneración reducida. -/
theorem base_no_menor_que_reducida (antes reducida : Centavos)
    (h : reducida ≤ antes) : reducida ≤ baseDeIndemnizacion antes reducida := h

/-- Art. 47.1: "mientras dure la reducción, las aportaciones a la seguridad
social que le corresponden al empleador serán pagadas sobre ocho horas diarias
de trabajo." Cinco días de ocho horas son cuarenta horas semanales. -/
def horasSemanalesBaseDeAporte : Nat := 8 * 5

theorem base_de_aporte_cuarenta : horasSemanalesBaseDeAporte = 40 := by decide

example : reduccionValida
    { horasSemanales := 30, mesesIniciales := 6, mesesRenovacion := 6,
      hayAcuerdo := true, autorizada := true } = true := by decide
example : reduccionValida
    { horasSemanales := 29, mesesIniciales := 6, mesesRenovacion := 0,
      hayAcuerdo := true, autorizada := true } = false := by decide
example : reduccionValida
    { horasSemanales := 35, mesesIniciales := 6, mesesRenovacion := 0,
      hayAcuerdo := true, autorizada := false } = false := by decide
/-- Treinta horas durante 26 semanas con valor hora de US$ 3,00: se deben
US$ 780,00 antes de repartir dividendos. -/
example : deudaPorHorasReducidas 30 26 300 = usd 780 := by decide

/-! ## Art. 47.2: jornada prolongada -/

/-- Horas de un día que pasan de diez. -/
def excesoDiario (dia : Nat) : Nat := dia - 10

/-- Art. 47.2: "Se podrán pactar por escrito de manera excepcional, en razón de
la naturaleza del trabajo y de acuerdo a la normativa que dicte el Ministerio
rector del Trabajo, que se labore en jornadas que excedan las ocho horas
diarias, siempre que no supere el máximo de 40 horas semanales ni de diez al
día, en horarios que se podrán distribuir de manera irregular en los cinco días
laborables de la semana."

`semana` son las horas de cada día laborable. -/
def jornadaProlongadaValida (pactadaPorEscrito : Bool) (semana : List Nat) : Bool :=
  pactadaPorEscrito && semana.length ≤ 5 && semana.all (· ≤ 10) && semana.sum ≤ 40

/-- Art. 47.2: "Las horas que excedan el límite de las cuarenta horas semanales
o diez al día, se las pagará de acuerdo a lo establecido en el artículo 55 de
este Código."

Cuando se pasan los dos límites, las horas en exceso son las que hay que quitar
para cumplir ambos: el mayor entre el exceso diario y el semanal (I-89). -/
def horasEnExceso (semana : List Nat) : Nat :=
  max (semana.map excesoDiario).sum (semana.sum - 40)

/-- Pago de las horas en exceso de la jornada prolongada: se pagan como las
suplementarias del Art. 55. -/
def pagoExcesoProlongada (valorHora : Centavos) (horas : Nat) (f : Franja) :
    Centavos :=
  horas * pagoHoraSuplementaria valorHora f

/-- Una jornada prolongada válida no tiene horas en exceso. -/
theorem prolongada_valida_sin_exceso (p : Bool) (semana : List Nat)
    (h : jornadaProlongadaValida p semana = true) : horasEnExceso semana = 0 := by
  simp only [jornadaProlongadaValida, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  have hz : (semana.map excesoDiario).sum = 0 := by
    have : ∀ l : List Nat, (∀ x ∈ l, x ≤ 10) → (l.map excesoDiario).sum = 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        have h1 := hl a List.mem_cons_self
        have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons, excesoDiario]
        omega
    exact this semana h.1.2
  simp only [horasEnExceso, hz, Nat.max_def]
  split <;> omega

/-- Con ocho horas o menos cada día, la jornada ordinaria del Art. 47 también
es válida como jornada prolongada. -/
theorem ordinaria_es_prolongada (semana : List Nat)
    (h : jornadaOrdinariaValida semana = true) (hd : semana.length ≤ 5) :
    jornadaProlongadaValida true semana = true := by
  simp only [jornadaOrdinariaValida, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  simp only [jornadaProlongadaValida, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.true_and]
  exact ⟨⟨hd, fun x hx => Nat.le_trans (h.1 x hx) (by decide)⟩, h.2⟩

example : jornadaProlongadaValida true [10, 10, 10, 10, 0] = true := by decide
example : jornadaProlongadaValida true [10, 10, 10, 10, 1] = false := by decide
example : jornadaProlongadaValida false [8, 8, 8, 8, 8] = false := by decide
example : horasEnExceso [11, 8, 8, 8, 5] = 1 := by decide
example : horasEnExceso [10, 10, 10, 10, 10] = 10 := by decide

/-! ## Art. 48: jornada de los adolescentes -/

/-- Art. 48, inciso 2: "La jornada de trabajo para los adolescentes, no podrá
exceder de seis horas diarias durante un período máximo de cinco días a la
semana." `semana` son las horas de cada día. -/
def jornadaAdolescenteArt48 (semana : List Nat) : Bool :=
  semana.all (· ≤ 6) && (semana.filter (fun h => decide (0 < h))).length ≤ 5

theorem suma_le_seis_por_dias (l : List Nat) (h : ∀ x ∈ l, x ≤ 6) :
    l.sum ≤ 6 * (l.filter (fun x => decide (0 < x))).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases h0 : a = 0
    · simp [h0, hs]
    · have hp : 0 < a := Nat.pos_of_ne_zero h0
      simp only [List.sum_cons, List.filter_cons, hp, decide_true, ite_true,
        List.length_cons]
      omega

/-- Toda semana válida según el Art. 48 lo es también según el Art. 136 (seis horas
diarias y treinta semanales). Al revés no: el Art. 48 agrega el máximo de cinco días,
así que una semana de un adolescente debe cumplir las dos reglas. -/
theorem art48_conforme_art136 (semana : List Nat)
    (h : jornadaAdolescenteArt48 semana = true) :
    jornadaAdolescenteValida semana = true := by
  simp only [jornadaAdolescenteArt48, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  have := suma_le_seis_por_dias semana h.1
  simp only [jornadaAdolescenteValida, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq]
  exact ⟨h.1, by omega⟩

example : jornadaAdolescenteValida [5, 5, 5, 5, 5, 5] = true ∧
    jornadaAdolescenteArt48 [5, 5, 5, 5, 5, 5] = false := by decide

example : jornadaAdolescenteArt48 [6, 6, 6, 6, 6, 0, 0] = true := by decide
example : jornadaAdolescenteArt48 [6, 6, 6, 6, 6, 6, 0] = false := by decide
example : jornadaAdolescenteArt48 [7, 6, 6, 6, 5, 0, 0] = false := by decide

/-! ## Art. 49: jornada nocturna -/

/-- Art. 49: "La jornada nocturna, entendiéndose por tal la que se realiza
entre las 19H00 y las 06H00 del día siguiente". `hora` es la hora del día en
que empieza la hora de trabajo, de 0 a 23 (I-99). -/
def esHoraNocturna (hora : Nat) : Bool := 19 ≤ hora || hora < 6

/-- Art. 49: la jornada nocturna "podrá tener la misma duración y dará derecho
a igual remuneración que la diurna, aumentada en un veinticinco por ciento." -/
def recargoNocturno : Nat := 25

/-- Pago de una hora de la jornada nocturna ordinaria. -/
def pagoHoraNocturna (valorHora : Centavos) : Centavos :=
  valorHora + porcentaje recargoNocturno valorHora

/-- Hay once horas nocturnas en el día. -/
theorem once_horas_nocturnas :
    ((List.range 24).filter esHoraNocturna).length = 11 := by decide

/-- La hora nocturna nunca vale menos que la diurna ni más que la suplementaria
del Art. 55 hasta las 24H00. -/
theorem nocturna_entre_diurna_y_suplementaria (valorHora : Centavos) :
    valorHora ≤ pagoHoraNocturna valorHora ∧
      pagoHoraNocturna valorHora ≤ pagoHoraSuplementaria valorHora .hasta24 := by
  simp only [pagoHoraNocturna, pagoHoraSuplementaria, recargoNocturno,
    recargoSuplementaria, porcentaje, Centavos]
  omega

/-- Una hora de US$ 4,00 en jornada nocturna se paga US$ 5,00. -/
example : pagoHoraNocturna (usd 4) = usd 5 := by decide

/-! ## Art. 56: prohibición -/

/-- Art. 56, inciso 1: "Ni aún por contrato podrá estipularse mayor duración
de trabajo diario que la establecida en el artículo que antecede." El artículo
que antecede es el 55: ocho horas ordinarias y cuatro suplementarias (I-84). -/
def jornadaDiariaMaximaPorContrato : Nat := 8 + 4

/-- Un día contratado cumple el Art. 56 si no pasa del máximo. -/
def jornadaDiariaContratadaValida (horasDelDia : Nat) : Bool :=
  horasDelDia ≤ jornadaDiariaMaximaPorContrato

/-- Art. 56, inciso 2: "Cuando ocurriere alguno de los casos previstos en el
numeral primero del artículo 52 de este Código, se podrá aumentar la jornada,
debiendo el empleador dar parte del hecho al inspector del trabajo, dentro del
mismo plazo, bajo igual sanción y con las mismas restricciones que se indican
en el citado artículo." El aviso se da en las veinticuatro horas del Art. 52 y
el aumento se limita a lo estrictamente necesario. -/
def aumentoDeJornadaPorDanoValido (horasDesdeElPeligro horasExtra horasNecesarias : Nat) :
    Bool :=
  comunicacionOportuna horasDesdeElPeligro && trabajoLimitadoAlDano horasExtra horasNecesarias

/-- La jornada del contrato no pasa de lo que permiten el Art. 47 y las
suplementarias del Art. 55: ocho ordinarias más cuatro. -/
theorem jornada_contrato_doce : jornadaDiariaMaximaPorContrato = 12 := by decide

example : jornadaDiariaContratadaValida 12 = true := by decide
example : jornadaDiariaContratadaValida 13 = false := by decide

/-! ## Art. 57: división de la jornada -/

/-- Art. 57, inciso 1: "La jornada ordinaria de trabajo podrá ser dividida en
dos partes previo acuerdo entre los contratantes, con un reposo mínimo de
treinta (30) minutos y hasta de dos (2) horas después de las cuatro primeras
horas de labor."

`horasPrevias` son las horas trabajadas antes del reposo; el reposo empieza
cuando ya se cumplieron las cuatro primeras horas (I-85). -/
def divisionDeJornadaValida (hayAcuerdo : Bool) (horasPrevias minutosDeReposo : Nat) :
    Bool :=
  hayAcuerdo && 4 ≤ horasPrevias && 30 ≤ minutosDeReposo && minutosDeReposo ≤ 120

/-- Un reposo válido dura entre media hora y dos horas. -/
theorem reposo_entre_30_y_120 (a : Bool) (h m : Nat)
    (hv : divisionDeJornadaValida a h m = true) : 30 ≤ m ∧ m ≤ 120 := by
  simp only [divisionDeJornadaValida, Bool.and_eq_true, decide_eq_true_eq] at hv
  omega

example : divisionDeJornadaValida true 4 60 = true := by decide
example : divisionDeJornadaValida true 3 60 = false := by decide
example : divisionDeJornadaValida true 4 20 = false := by decide
example : divisionDeJornadaValida true 4 121 = false := by decide
example : divisionDeJornadaValida false 4 60 = false := by decide

/-! ## Art. 58: funciones de confianza -/

/-- Quién ejerce funciones de confianza y dirección según el Art. 58. -/
inductive Puesto where
  /-- Art. 58: "el trabajo de quienes, en cualquier forma, representen al empleador o
  hagan sus veces" -/
  | representanteDelEmpleador
  /-- Art. 58: "los agentes viajeros, de seguros, de comercio como vendedores y
  compradores, siempre que no estén sujetos a horario fijo" -/
  | agenteViajeroODeComercio (sujetoAHorarioFijo : Bool)
  /-- Art. 58: "los guardianes o porteros residentes, siempre que exista contrato
  escrito ante la autoridad competente" -/
  | guardianResidente (contratoEscritoAnteLaAutoridad : Bool)
  /-- Cualquier otro puesto. -/
  | otro
  deriving Repr, DecidableEq

/-- Art. 58, inciso 1: "Para los efectos de la remuneración, no se
considerará como trabajo suplementario el realizado en horas que excedan de la
jornada ordinaria, cuando los empleados tuvieren funciones de confianza y
dirección". -/
def tieneFuncionesDeConfianza : Puesto → Bool
  | .representanteDelEmpleador => true
  | .agenteViajeroODeComercio fijo => !fijo
  | .guardianResidente contrato => contrato
  | .otro => false

/-- Horas que se pagan como suplementarias. -/
def horasPagadasComoSuplementarias (p : Puesto) (excedentes : Nat) : Nat :=
  if tieneFuncionesDeConfianza p then 0 else excedentes

/-- Quien tiene funciones de confianza no cobra horas suplementarias por las
horas que exceden la jornada ordinaria. -/
theorem confianza_sin_suplementarias (p : Puesto) (n : Nat)
    (h : tieneFuncionesDeConfianza p = true) :
    horasPagadasComoSuplementarias p n = 0 := by
  simp [horasPagadasComoSuplementarias, h]

/-- Los demás cobran todas las horas excedentes. -/
theorem sin_confianza_cobra_todas (p : Puesto) (n : Nat)
    (h : tieneFuncionesDeConfianza p = false) :
    horasPagadasComoSuplementarias p n = n := by
  simp [horasPagadasComoSuplementarias, h]

/-- Art. 58, inciso 2: "La autoridad judicial establecerá la legalidad de las
funciones de confianza aún si estas no fueran impugnadas por la parte
trabajadora, si las mismas no cumplen las condiciones prescritas en este
artículo." Un guardián sin contrato escrito no tiene funciones de confianza,
aunque nadie lo impugne. -/
theorem guardian_sin_contrato_cobra_todas (n : Nat) :
    horasPagadasComoSuplementarias (.guardianResidente false) n = n := by
  simp [horasPagadasComoSuplementarias, tieneFuncionesDeConfianza]

example : tieneFuncionesDeConfianza (.agenteViajeroODeComercio true) = false := by decide
example : tieneFuncionesDeConfianza (.agenteViajeroODeComercio false) = true := by decide

/-! ## Art. 59: indemnización al empleador -/

/-- Art. 59, inciso 1: "Si el trabajador, sin justa causa, dejare de laborar
las ocho horas de la jornada ordinaria, perderá la parte proporcional de la
remuneración."

Con la remuneración de la jornada y las horas que no se laboraron (hasta
ocho), lo que se pierde, redondeado hacia abajo (I-01). -/
def remuneracionPerdida (sinJustaCausa : Bool) (remuneracionDeLaJornada : Centavos)
    (horasNoLaboradas : Nat) : Centavos :=
  if sinJustaCausa then remuneracionDeLaJornada * min horasNoLaboradas 8 / 8 else 0

/-- Nunca se pierde más que la remuneración de la jornada. -/
theorem perdida_le_jornada (c : Bool) (r : Centavos) (h : Nat) :
    remuneracionPerdida c r h ≤ r := by
  simp only [remuneracionPerdida, Centavos]
  split
  · apply Nat.div_le_of_le_mul
    have : min h 8 ≤ 8 := Nat.min_le_right _ _
    calc r * min h 8 ≤ r * 8 := Nat.mul_le_mul_left r this
      _ = 8 * r := Nat.mul_comm _ _
  · omega

/-- Con justa causa no se pierde nada. -/
theorem justa_causa_sin_perdida (r : Centavos) (h : Nat) :
    remuneracionPerdida false r h = 0 := rfl

example : remuneracionPerdida true 4000 4 = 2000 := by decide
example : remuneracionPerdida true 4000 8 = 4000 := by decide

/-! ## Art. 60: recuperación de horas de trabajo -/

/-- Art. 60, numerales 1 y 2: "El empleador tendrá derecho a recuperar el
tiempo perdido aumentando hasta por tres horas las jornadas de los días
subsiguientes, sin estar obligado al pago del recargo". Y: "Dicho aumento
durará hasta que las horas de exceso sean equivalentes por el número y el
monto de la remuneración, a las del período de interrupción".

`aumentos` son las horas que se agregan cada día subsiguiente. -/
def recuperacionValida (horasInterrumpidas : Nat) (aumentos : List Nat) : Bool :=
  aumentos.all (· ≤ 3) && aumentos.sum ≤ horasInterrumpidas

/-- Art. 60, numeral 3: el empleador que mantiene a los trabajadores en el
establecimiento "hasta que se renueven las labores, perderá el derecho a la
recuperación del tiempo perdido, a menos que pague el recargo sobre la
remuneración correspondiente a las horas suplementarias". -/
def puedeRecuperarSinRecargo (tuvoATrabajadoresEnElEstablecimiento : Bool) : Bool :=
  !tuvoATrabajadoresEnElEstablecimiento

/-- Art. 60, numeral 4: "El trabajador que no quisiere sujetarse al trabajo
suplementario devolverá al empleador lo que hubiere recibido por la
remuneración correspondiente al tiempo de la interrupción". -/
def devolucionPorNegarseARecuperar (acepta : Bool) (recibidoPorLaInterrupcion : Centavos) :
    Centavos :=
  if acepta then 0 else recibidoPorLaInterrupcion

/-- Art. 60, numeral 5: "La recuperación del tiempo perdido sólo podrá
exigirse a los trabajadores previa autorización del inspector del trabajo". -/
def puedeExigirRecuperacion (autorizacionDelInspector : Bool) : Bool :=
  autorizacionDelInspector

/-- Lo recuperado nunca supera lo perdido. -/
theorem recuperado_no_excede (h : Nat) (aumentos : List Nat)
    (v : recuperacionValida h aumentos = true) : aumentos.sum ≤ h := by
  simp only [recuperacionValida, Bool.and_eq_true, decide_eq_true_eq] at v
  exact v.2

/-- Ningún día se agregan más de tres horas. -/
theorem recuperacion_tres_horas (h : Nat) (aumentos : List Nat)
    (v : recuperacionValida h aumentos = true) : ∀ a ∈ aumentos, a ≤ 3 := by
  simp only [recuperacionValida, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at v
  exact v.1

example : recuperacionValida 6 [3, 3] = true := by decide
example : recuperacionValida 6 [4, 2] = false := by decide
example : recuperacionValida 6 [3, 3, 1] = false := by decide

end LeyesEcuador.CodigoTrabajo
