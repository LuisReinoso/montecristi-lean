import LeyesEcuador.CodigoTrabajo.Menores

/-!
# Protección de los adolescentes y exámenes médicos (Código del Trabajo, Arts. 134 a 156)

Autor: Daniel Sánchez

Completa `Menores.lean` con el resto del capítulo sobre el trabajo de mujeres y
menores: escuela, trabajo nocturno, trabajos prohibidos, exámenes médicos,
registros, días de descanso, accidentes y multas. Las edades son años
cumplidos. Mayor de N años se lee como haber cumplido N años y menor de N años
como no haberlos cumplido (I-101).

Los Arts. 140, 143, 145, 148 y 151 quedan sin regla que se pueda calcular: el
140 define el trabajo subterráneo, el 143 dice quién examina, el 145 da un
derecho de consulta, el 148 y el 151 remiten a multas de otras leyes y a
inspecciones. El Art. 146 está derogado.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 134: clausura en la reincidencia -/

/-- Art. 134: el empleador que contrata a un menor de quince años "será
sancionado con el máximo de la multa prevista en el artículo 95 del Código de
la Niñez y Adolescencia, y con la clausura del establecimiento en caso de
reincidencia." La clausura procede solo si hubo trabajo prohibido y
reincidencia. -/
def clausuraDelEstablecimiento (edad : Nat) (reincidente : Bool) : Bool :=
  trabajoProhibido edad && reincidente

/-- Sin reincidencia no hay clausura. -/
theorem sin_reincidencia_no_hay_clausura (edad : Nat) :
    clausuraDelEstablecimiento edad false = false := by
  simp [clausuraDelEstablecimiento]

/-! ## Art. 135: horas para la escuela -/

/-- Art. 135: los empleadores que contraten adolescentes "mayores de quince
años y menores de dieciocho años de edad que no hubieren terminado su
instrucción básica, están en la obligación de dejarles libres dos horas
diarias de las destinadas al trabajo, a fin de que concurran a una escuela."
El texto no dice si esas dos horas se pagan ni si cuentan dentro del límite
de seis horas del Art. 136 (I-102). -/
def horasLibresParaEscuela (edad : Nat) (terminoInstruccionBasica : Bool) : Nat :=
  if 15 ≤ edad ∧ edad < 18 ∧ terminoInstruccionBasica = false then 2 else 0

/-- Solo los adolescentes de quince a diecisiete años tienen esas horas. -/
theorem horasLibres_solo_adolescentes {edad : Nat} {termino : Bool}
    (h : horasLibresParaEscuela edad termino ≠ 0) : 15 ≤ edad ∧ edad < 18 := by
  simp only [horasLibresParaEscuela] at h
  split at h <;> simp_all

/-- Las dos horas caben en la jornada máxima del Art. 136: un adolescente
que las usa todavía puede trabajar hasta cuatro horas diarias. -/
theorem escuela_cabe_en_jornada (edad : Nat) (termino : Bool) :
    horasLibresParaEscuela edad termino ≤ 6 := by
  simp only [horasLibresParaEscuela]
  split <;> omega

/-! ## Art. 137: trabajo nocturno -/

/-- Art. 137: "Prohíbese el trabajo nocturno de menores de dieciocho años de
edad." Qué horas son nocturnas lo dice el Art. 49, que no se formaliza aquí:
`esNocturno` es dato. -/
def trabajoNocturnoProhibido (edad : Nat) (esNocturno : Bool) : Bool :=
  decide (edad < 18) && esNocturno

/-- Quien ha cumplido dieciocho años puede trabajar de noche. -/
theorem adulto_puede_trabajar_de_noche {edad : Nat} (h : 18 ≤ edad) :
    trabajoNocturnoProhibido edad true = false := by
  simp [trabajoNocturnoProhibido]
  omega

/-- El trabajo nocturno de los menores de quince años queda prohibido por
dos artículos: el 134 (todo trabajo) y el 137. -/
theorem nocturno_infantil_doblemente_prohibido {edad : Nat} (h : edad < 15) :
    trabajoProhibido edad = true ∧ trabajoNocturnoProhibido edad true = true := by
  simp [trabajoProhibido, trabajoNocturnoProhibido]
  omega

/-! ## Art. 138: trabajos prohibidos a menores de dieciocho años -/

/-- Los trabajos que el Art. 138 prohíbe a menores de dieciocho años. El
primer inciso prohíbe las industrias o tareas peligrosas e insalubres que
fije un reglamento; los numerales 1 a 3 y 4, letras a) a n), prohíben las
formas de trabajo que siguen. -/
inductive TrabajoPeligroso where
  /-- Art. 138, primer inciso: "industrias o tareas que sean consideradas como
  peligrosas e insalubres, las que serán puntualizadas en un reglamento
  especial". -/
  | peligrosoEInsalubreDeReglamento
  /-- Numeral 1: esclavitud, servidumbre por deudas, trabajo forzoso y
  reclutamiento forzoso para conflictos armados. -/
  | esclavitudOTrabajoForzoso
  /-- Numeral 2: prostitución, pornografía y trata de personas. -/
  | explotacionSexualOTrata
  /-- Numeral 3: actividades ilícitas, en particular el tráfico de
  estupefacientes. -/
  | actividadesIlicitas
  /-- Numeral 4, letra a): destilación de alcoholes y fabricación o mezcla
  de licores. -/
  | licores
  /-- Letra b): albayalde, minino y pinturas con sales de plomo o arsénico. -/
  | materiasColorantesToxicas
  /-- Letra c): explosivos, materias inflamables o cáusticas. -/
  | explosivosOCausticos
  /-- Letra d): talla y pulimento de vidrio y de metales con esmeril, y
  locales con polvo o vapores irritantes o tóxicos. -/
  | polvoOVaporesToxicos
  /-- Letra e): carga o descarga de navíos. -/
  | cargaDeNavios
  /-- Letra f): trabajos subterráneos o canteras (definidos en el Art. 140). -/
  | subterraneoOCantera
  /-- Letra g): maquinistas o fogoneros. -/
  | maquinistaOFogonero
  /-- Letra h): correas, sierras circulares y otros mecanismos peligrosos. -/
  | mecanismosPeligrosos
  /-- Letra i): fundición de vidrio o metales. -/
  | fundicion
  /-- Letra j): transporte de materiales incandescentes. -/
  | materialesIncandescentes
  /-- Letra k): expendio de bebidas alcohólicas. -/
  | expendioDeAlcohol
  /-- Letra l): pesca a bordo. -/
  | pescaABordo
  /-- Letra m): guardianía o seguridad. -/
  | guardianiaOSeguridad
  /-- Letra n): trabajos que constituyan un grave peligro para la moral o
  para el desarrollo físico. -/
  | graveDanoMoralOFisico
  deriving Repr, DecidableEq

/-- Art. 138: "Se prohíbe ocupar a mujeres y varones menores de dieciocho
años en industrias o tareas que sean consideradas como peligrosas e
insalubres". Una tarea se describe por los trabajos peligrosos que
incluye; es permitida a quien tiene dieciocho años o más, o si no incluye
ninguno.

`true` solo dice que la prohibición de ocupar a menores no alcanza el caso, no
que el trabajo sea lícito: la esclavitud, el trabajo forzoso y la trata están
prohibidos a cualquier edad. -/
def tareaPermitida (edad : Nat) (incluye : List TrabajoPeligroso) : Bool :=
  decide (18 ≤ edad) || incluye.isEmpty

/-- Un menor de dieciocho años no puede hacer ninguna tarea que incluya un
trabajo de la lista. -/
theorem menor_no_hace_trabajo_peligroso {edad : Nat} (h : edad < 18)
    (t : TrabajoPeligroso) (otros : List TrabajoPeligroso) :
    tareaPermitida edad (t :: otros) = false := by
  simp [tareaPermitida]
  omega

/-- Quien tiene dieciocho años o más no está alcanzado por la prohibición de ocupar
a menores del Art. 138. Eso no vuelve lícito el trabajo forzoso ni la trata. -/
theorem adulto_tarea_permitida {edad : Nat} (h : 18 ≤ edad)
    (incluye : List TrabajoPeligroso) : tareaPermitida edad incluye = true := by
  simp [tareaPermitida]
  omega

/-! ## Art. 139: carga manual -/

/-- Sexo de la persona que transporta la carga. -/
inductive Sexo where
  | varon
  | mujer
  deriving Repr, DecidableEq

/-- Art. 139: "En el transporte manual de carga en que se empleen mujeres y
menores, se observarán los límites máximos siguientes", en libras:

> Varones hasta 16 años 35
> Mujeres hasta 18 años 20
> Varones de 15 a 18 años 25
> Mujeres de 15 a 18 años 20
> Mujeres de 21 años o más 25

Cada fila que alcanza a la persona le pone un límite. Los extremos "hasta" y
"a" se leen incluidos (I-113). Un varón de 15 o 16 años está en dos filas
(35 y 25) y las cumple todas; una mujer de 19 o 20 años no está en ninguna. -/
def limitesDeCargaLibras (sexo : Sexo) (edad : Nat) : List Nat :=
  (if sexo = .varon ∧ edad ≤ 16 then [35] else []) ++
  (if sexo = .mujer ∧ edad ≤ 18 then [20] else []) ++
  (if sexo = .varon ∧ 15 ≤ edad ∧ edad ≤ 18 then [25] else []) ++
  (if sexo = .mujer ∧ 15 ≤ edad ∧ edad ≤ 18 then [20] else []) ++
  (if sexo = .mujer ∧ 21 ≤ edad then [25] else [])

/-- Una carga se puede transportar si respeta todos los límites que alcanzan a
la persona. -/
def cargaPermitida (sexo : Sexo) (edad libras : Nat) : Bool :=
  (limitesDeCargaLibras sexo edad).all (fun l => decide (libras ≤ l))

/-- Un varón de 16 años queda sujeto al límite menor, el de 25 libras: las dos
filas lo alcanzan. -/
theorem varon_de_16_limite_25 : cargaPermitida .varon 16 25 = true ∧
    cargaPermitida .varon 16 26 = false := by decide

/-- Una mujer de 19 o 20 años no está en ninguna fila: el texto no le pone
límite (I-113). -/
theorem mujer_de_19_sin_fila : limitesDeCargaLibras .mujer 19 = [] ∧
    limitesDeCargaLibras .mujer 20 = [] := by decide

/-- Una mujer de 21 años o más carga hasta 25 libras; una menor de 18, hasta
20. -/
example : cargaPermitida .mujer 25 25 = true := by decide

example : cargaPermitida .mujer 17 21 = false := by decide

example : cargaPermitida .varon 17 25 = true := by decide

/-- Una persona permitida para cargar con una fila lo es para cada fila que la
alcanza: ninguna fila queda sin efecto. -/
theorem carga_permitida_respeta_cada_limite {sexo : Sexo} {edad libras l : Nat}
    (h : cargaPermitida sexo edad libras = true)
    (hl : l ∈ limitesDeCargaLibras sexo edad) : libras ≤ l := by
  simp only [cargaPermitida, List.all_eq_true, decide_eq_true_eq] at h
  exact h l hl

/-! ## Arts. 140 y 141: trabajo subterráneo -/

/-- Art. 141: "Todas las empresas que empleen trabajadores mayores de
dieciocho años y menores de veintiún años en trabajos subterráneos, en minas
o canteras, estarán obligadas a exigir con respecto a dichos trabajos un
reconocimiento médico previo que pruebe su aptitud para dichos trabajos, así
como reconocimientos médicos periódicos." "Mayor de dieciocho" se lee como
dieciocho años cumplidos, porque el Art. 138 prohíbe el trabajo subterráneo
hasta ese momento (I-101). -/
def examenSubterraneoObligatorio (edad : Nat) (subterraneo : Bool) : Bool :=
  subterraneo && decide (18 ≤ edad) && decide (edad < 21)

/-- Toda persona menor de veintiún años en trabajo subterráneo está
cubierta por el Art. 138 (si no ha cumplido dieciocho) o por el Art. 141 (si
los cumplió): nadie queda sin protección. -/
theorem subterraneo_bajo_21_protegido {edad : Nat} (h : edad < 21) :
    tareaPermitida edad [.subterraneoOCantera] = false ∨
      examenSubterraneoObligatorio edad true = true := by
  by_cases h18 : edad < 18
  · left
    exact menor_no_hace_trabajo_peligroso h18 _ []
  · right
    simp [examenSubterraneoObligatorio]
    omega

/-! ## Art. 142: periodicidad -/

/-- Art. 142: "La periodicidad de los reconocimientos a que se refiere el
artículo anterior será anual, salvo en los casos en que, reglamentariamente,
se prevea para los mismos un plazo de menor duración." Meses entre un examen
y el siguiente. -/
def periodicidadExamenMeses (plazoReglamentario : Option Nat) : Nat :=
  match plazoReglamentario with
  | none => 12
  | some p => min 12 p

/-- El examen está vencido cuando pasó el plazo. -/
def examenVencido (mesesDesdeElUltimo : Nat) (plazoReglamentario : Option Nat) : Bool :=
  decide (periodicidadExamenMeses plazoReglamentario ≤ mesesDesdeElUltimo)

/-- Un reglamento solo puede acortar el plazo, nunca alargarlo. -/
theorem periodicidad_a_lo_mas_anual (p : Option Nat) :
    periodicidadExamenMeses p ≤ 12 := by
  cases p with
  | none => simp [periodicidadExamenMeses]
  | some q => exact Nat.min_le_left 12 q

/-- Pasado un año, el examen siempre está vencido. -/
theorem vencido_tras_un_anio (p : Option Nat) {m : Nat} (h : 12 ≤ m) :
    examenVencido m p = true := by
  have := periodicidad_a_lo_mas_anual p
  simp [examenVencido]
  omega

/-! ## Art. 144: registro del personal subterráneo -/

/-- Art. 144: "Los empleadores tendrán a disposición de la Inspección del
Trabajo un registro de las personas mayores de dieciocho años y menores de
veintiún años, que estén empleadas o trabajen en la parte subterránea de las
minas o canteras." Es el mismo grupo del Art. 141. -/
def registroSubterraneoObligatorio (edad : Nat) (subterraneo : Bool) : Bool :=
  examenSubterraneoObligatorio edad subterraneo

/-! ## Art. 147: registro especial de adolescentes -/

/-- Art. 147: "Todo establecimiento que ocupe a adolescentes que han
cumplido quince años y menores de dieciocho años, deberá llevar un registro
especial". -/
def registroEspecialObligatorio (edad : Nat) : Bool :=
  decide (15 ≤ edad) && decide (edad < 18)

/-- Lo que debe constar en el registro especial, según el Art. 147:

> el nombre del empleador y del trabajador adolescente, la edad que deberá
> justificarse con la partida de nacimiento o cédula de identidad, la clase
> de trabajo a los que se destina, duración del contrato de trabajo, el
> número de horas que trabajan, la remuneración que perciben y la
> certificación de que el adolescente ha cumplido o cumple su educación
> básica. -/
structure RegistroEspecial where
  nombres : Bool
  edadJustificada : Bool
  claseDeTrabajo : Bool
  duracionDelContrato : Bool
  horasDeTrabajo : Bool
  remuneracion : Bool
  certificacionEducacionBasica : Bool
  deriving Repr, DecidableEq

/-- El registro está completo si consta todo lo que pide el artículo. -/
def RegistroEspecial.completo (r : RegistroEspecial) : Bool :=
  r.nombres && r.edadJustificada && r.claseDeTrabajo && r.duracionDelContrato &&
    r.horasDeTrabajo && r.remuneracion && r.certificacionEducacionBasica

/-- El registro de un empleador que registra todo está completo. -/
example : RegistroEspecial.completo
    ⟨true, true, true, true, true, true, true⟩ = true := rfl

/-- Falta la certificación de educación básica: el registro no está
completo. -/
example : RegistroEspecial.completo
    ⟨true, true, true, true, true, true, false⟩ = false := rfl

/-! ## Art. 149: accidentes de menores -/

/-- Art. 149: "se presumirá de derecho que el accidente o enfermedad se debe
a culpa del empleador" si el accidente o enfermedad de una mujer o de un
varón menor de edad "han sido ocasionados por un trabajo de los prohibidos
para ellos" o "se han producido en condiciones que signifiquen infracción
de las disposiciones de este capítulo o del reglamento aprobado o lo prescrito en
el TÍTULO V del LIBRO I del Código de la Niñez y Adolescencia". Se aplica solo a
menores de dieciocho años, también a las mujeres (I-266). -/
def culpaPresumida (edad : Nat) (trabajoProhibidoParaMenores infraccion : Bool) : Bool :=
  decide (edad < 18) && (trabajoProhibidoParaMenores || infraccion)

/-- Art. 149: "la indemnización por riesgos del trabajo, con relación a tales
personas, no podrá ser menor del doble de la que corresponde a la
ordinaria." Piso de la indemnización. -/
def indemnizacionMinimaRiesgoMenor (edad : Nat)
    (trabajoProhibidoParaMenores infraccion : Bool) (ordinaria : Centavos) : Centavos :=
  if culpaPresumida edad trabajoProhibidoParaMenores infraccion then 2 * ordinaria
  else ordinaria

/-- Nunca se paga menos que la indemnización ordinaria. -/
theorem riesgo_menor_ge_ordinaria (edad : Nat) (a b : Bool) (ordinaria : Centavos) :
    ordinaria ≤ indemnizacionMinimaRiesgoMenor edad a b ordinaria := by
  simp only [indemnizacionMinimaRiesgoMenor, Centavos]
  split <;> omega

/-- Con culpa presumida, el piso es el doble. -/
theorem riesgo_menor_doble {edad : Nat} (h : edad < 18) (ordinaria : Centavos) :
    indemnizacionMinimaRiesgoMenor edad true false ordinaria = 2 * ordinaria := by
  simp [indemnizacionMinimaRiesgoMenor, culpaPresumida, h]

/-! ## Art. 150: días de descanso -/

/-- Una semana de trabajo de un adolescente: las horas de cada día. -/
structure SemanaDeAdolescente where
  lunes : Nat
  martes : Nat
  miercoles : Nat
  jueves : Nat
  viernes : Nat
  sabado : Nat
  domingo : Nat
  /-- Horas trabajadas en días de descanso obligatorio que caen de lunes a viernes, ya
  incluidas en su día. -/
  horasEnDescansoObligatorio : Nat := 0
  deriving Repr, DecidableEq

/-- Horas de la semana. -/
def SemanaDeAdolescente.total (s : SemanaDeAdolescente) : Nat :=
  s.lunes + s.martes + s.miercoles + s.jueves + s.viernes + s.sabado + s.domingo

/-- Art. 150: "Prohíbese a los adolescentes el trabajo en los días sábados,
domingos y en los de descanso obligatorio." Solo los días de lunes a viernes
pueden tener horas, cada uno hasta seis (Art. 136), y no se trabaja en los
feriados que caen entre semana. -/
def SemanaDeAdolescente.valida (s : SemanaDeAdolescente) : Bool :=
  decide (s.sabado = 0) && decide (s.domingo = 0) &&
    decide (s.lunes ≤ 6) && decide (s.martes ≤ 6) && decide (s.miercoles ≤ 6) &&
    decide (s.jueves ≤ 6) && decide (s.viernes ≤ 6) &&
    decide (s.horasEnDescansoObligatorio = 0)

/-- Sin sábado ni domingo, el límite diario de seis horas ya impone el
límite semanal de treinta del Art. 136: cinco días por seis horas. -/
theorem semana_valida_cabe_en_treinta (s : SemanaDeAdolescente)
    (h : s.valida = true) : s.total ≤ 30 := by
  simp only [SemanaDeAdolescente.valida, SemanaDeAdolescente.total,
    Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

/-- Una semana válida del Art. 150 también cumple el Art. 136. -/
theorem semana_valida_es_jornada_adolescente (s : SemanaDeAdolescente)
    (h : s.valida = true) :
    jornadaAdolescenteValida
      [s.lunes, s.martes, s.miercoles, s.jueves, s.viernes, s.sabado, s.domingo] =
        true := by
  have h30 := semana_valida_cabe_en_treinta s h
  simp only [SemanaDeAdolescente.valida, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [SemanaDeAdolescente.total] at h30
  simp only [jornadaAdolescenteValida, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_cons, List.sum_cons, List.sum_nil]
  refine ⟨?_, decide_eq_true (by omega)⟩
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx <;> first | omega | simp at hx

/-! ## Art. 156: sanciones -/

/-- Art. 156: las violaciones sobre el trabajo de niños, niñas y adolescentes
serán sancionadas "pena que se doblará en caso de reincidencia." -/
def multaMenoresConReincidencia (multa : Centavos) (reincidente : Bool) : Centavos :=
  if reincidente then 2 * multa else multa

/-- La reincidencia nunca baja la multa. -/
theorem reincidencia_no_baja_multa (multa : Centavos) (r : Bool) :
    multa ≤ multaMenoresConReincidencia multa r := by
  simp only [multaMenoresConReincidencia, Centavos]
  split <;> omega

/-! ## Artículos innumerados después del Art. 156: exámenes médicos -/

/-- `innumerado-tras-156-2` Art. 156, innumerado segundo: "Tales exámenes médicos se practicarán al
menos una vez al año, o cuando el menor o sus padres lo solicitaren, serán
gratuitos y se realizarán hasta que los trabajadores cumplan veintiún años
de edad." El artículo dice "menores", pero fija veintiún años como tope: el
modelo exige el examen a todo trabajador menor de veintiún años (I-103). -/
def examenMedicoDebido (edad mesesDesdeElUltimo : Nat) (solicitado : Bool) : Bool :=
  decide (edad < 21) && (decide (12 ≤ mesesDesdeElUltimo) || solicitado)

/-- A los veintiún años termina la obligación. -/
theorem sin_examen_desde_los_21 {edad : Nat} (h : 21 ≤ edad) (m : Nat) (s : Bool) :
    examenMedicoDebido edad m s = false := by
  simp [examenMedicoDebido]
  omega

/-- `innumerado-tras-156-3` Art. 156, innumerado tercero: "Previo a la incorporación de adolescentes
mayores de quince años a las actividades permitidas por la legislación
ecuatoriana, deberán practicarse los exámenes médicos de aptitud para el
empleo". Se puede incorporar a quien tiene quince años cumplidos, y si no
tiene dieciocho, solo con el examen de preempleo. -/
def incorporacionPermitida (edad : Nat) (examenDePreempleo : Bool) : Bool :=
  decide (15 ≤ edad) && (decide (18 ≤ edad) || examenDePreempleo)

/-- Un menor de quince años no se incorpora aunque tenga el examen. -/
theorem menor_de_quince_no_se_incorpora {edad : Nat} (h : edad < 15) (e : Bool) :
    incorporacionPermitida edad e = false := by
  simp [incorporacionPermitida]
  omega

/-- Un adolescente de quince a diecisiete años sin examen de preempleo no se
incorpora. -/
theorem adolescente_sin_examen_no_se_incorpora {edad : Nat} (h1 : 15 ≤ edad)
    (h2 : edad < 18) : incorporacionPermitida edad false = false := by
  simp [incorporacionPermitida]
  omega

/-- Una adolescente de dieciséis años con examen de preempleo se incorpora;
sin él, no. -/
example : incorporacionPermitida 16 true = true := by decide

example : incorporacionPermitida 16 false = false := by decide

/-- Un trabajador de veinte años en una mina que no se examinó en trece meses
tiene el examen vencido; con reglamento de seis meses, a los seis. -/
example : examenVencido 13 none = true := by decide

example : examenVencido 6 (some 6) = true := by decide

example : examenVencido 5 (some 6) = false := by decide

end LeyesEcuador.CodigoTrabajo
