import LeyesEcuador.Basico

/-!
# Plazos y términos (Código Tributario, Arts. 12, 19, 78 a 80, 86, el innumerado tras el 86 y 111)

Autor: Daniel Sánchez

Cómo se cuentan los plazos tributarios. Los de días son de días hábiles y
corren desde el día hábil siguiente a la notificación (Arts. 12 y 86). Los de
meses y años terminan el día equivalente y, si ese día es inhábil, se
prorrogan al siguiente hábil (Art. 12). El Art. 19 fija desde cuándo es
exigible la obligación, que es el día desde el que corren el interés por mora
(Art. 21) y la prescripción (Art. 55).

El Código no define qué días son hábiles: el modelo toma como inhábiles los
sábados, los domingos y una lista de feriados que recibe como dato (I-401). Si
el mes de vencimiento no tiene el día equivalente (31 de enero más un mes), el
plazo vence el último día de ese mes (I-402).

Fuente: Código Tributario, Codificación 2005-009, R.O.-S. 38, 14-VI-2005,
texto consolidado de Lexis con última reforma del 3-X-2025 (ver
`docs/fuentes.md`). La reforma del R.O.-9S. 392 (19-X-2026) no cambió estos
artículos.
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Calendario -/

/-- Una fecha del calendario gregoriano. -/
structure Fecha where
  anio : Nat
  mes : Nat
  dia : Nat
  deriving DecidableEq, Repr

/-- Número que ordena las fechas: año, mes y día. -/
def Fecha.clave (f : Fecha) : Nat := f.anio * 10000 + f.mes * 100 + f.dia

/-- `a` no es posterior a `b`. -/
def Fecha.noDespues (a b : Fecha) : Bool := decide (a.clave ≤ b.clave)

/-- Año bisiesto del calendario gregoriano. -/
def esBisiesto (a : Nat) : Bool := (a % 4 == 0 && a % 100 != 0) || a % 400 == 0

/-- Días que tiene el mes `m` del año `a`. -/
def diasDelMes (a m : Nat) : Nat :=
  match m with
  | 2 => if esBisiesto a then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- El día siguiente. -/
def diaSiguiente (f : Fecha) : Fecha :=
  if f.dia < diasDelMes f.anio f.mes then { f with dia := f.dia + 1 }
  else if f.mes < 12 then { anio := f.anio, mes := f.mes + 1, dia := 1 }
  else { anio := f.anio + 1, mes := 1, dia := 1 }

/-- Día de la semana con el método de Sakamoto: 0 es domingo, 6 es sábado. -/
def diaDeLaSemana (f : Fecha) : Nat :=
  let t := [0, 3, 2, 5, 0, 3, 5, 1, 4, 6, 2, 4]
  let y := if f.mes < 3 then f.anio - 1 else f.anio
  (y + y / 4 - y / 100 + y / 400 + t.getD (f.mes - 1) 0 + f.dia) % 7

/-- Día hábil: ni sábado, ni domingo, ni feriado de la lista (I-401). -/
def esHabil (feriados : List Fecha) (f : Fecha) : Bool :=
  let d := diaDeLaSemana f
  d != 0 && d != 6 && !(feriados.contains f)

/-! ## Art. 12: plazos de meses, años y días -/

/-- Art. 12, numeral 1: "Los plazos o términos en años y meses serán continuos
y fenecerán el día equivalente al año o mes respectivo". Si el mes de
vencimiento no tiene ese día, vence el último día del mes (I-402). -/
def sumarMeses (f : Fecha) (n : Nat) : Fecha :=
  let total := f.anio * 12 + (f.mes - 1) + n
  let anio := total / 12
  let mes := total % 12 + 1
  { anio := anio, mes := mes, dia := min f.dia (diasDelMes anio mes) }

/-- Un año son doce meses. -/
def sumarAnios (f : Fecha) (n : Nat) : Fecha := sumarMeses f (12 * n)

/-- Art. 12: "En todos los casos en que los plazos o términos vencieren en día
inhábil, se entenderán prorrogados hasta el primer día hábil siguiente." La
búsqueda avanza a lo sumo `limite` días. -/
def prorrogar (feriados : List Fecha) : Nat → Fecha → Fecha
  | 0, f => f
  | limite + 1, f => if esHabil feriados f then f else prorrogar feriados limite (diaSiguiente f)

/-- Un mes de búsqueda basta: ningún calendario tiene treinta días inhábiles
seguidos. -/
def limiteDeProrroga : Nat := 31

/-- Si el día ya es hábil, no hay prórroga. -/
theorem prorrogar_habil (feriados : List Fecha) (n : Nat) {f : Fecha}
    (h : esHabil feriados f = true) : prorrogar feriados n f = f := by
  cases n with
  | zero => rfl
  | succ n => simp [prorrogar, h]

/-- Vencimiento de un plazo de `n` meses contado desde el día `inicio`. -/
def vencimientoEnMeses (feriados : List Fecha) (inicio : Fecha) (n : Nat) : Fecha :=
  prorrogar feriados limiteDeProrroga (sumarMeses inicio n)

/-- Vencimiento de un plazo de `n` años contado desde el día `inicio`. -/
def vencimientoEnAnios (feriados : List Fecha) (inicio : Fecha) (n : Nat) : Fecha :=
  vencimientoEnMeses feriados inicio (12 * n)

/-- Art. 12, numeral 2: "Los plazos o términos establecidos por días se
entenderán siempre referidos a días hábiles."

Art. 86: "se contarán a partir del día hábil siguiente al de la notificación,
legalmente efectuada, del correspondiente acto administrativo, y correrán hasta
la última hora hábil del día de su vencimiento."

El `n`-ésimo día hábil después del día `inicio`. -/
def vencimientoEnDias (feriados : List Fecha) : Fecha → Nat → Fecha
  | f, 0 => f
  | f, n + 1 =>
    vencimientoEnDias feriados (prorrogar feriados limiteDeProrroga (diaSiguiente f)) n

/-- Sin días inhábiles, un plazo de días hábiles es un plazo de días corridos. -/
theorem sin_inhabiles_dias_corridos (feriados : List Fecha)
    (h : ∀ f, esHabil feriados f = true) (f : Fecha) (n : Nat) :
    vencimientoEnDias feriados f n = Nat.repeat diaSiguiente n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [vencimientoEnDias, prorrogar_habil feriados _ (h _), ih, Nat.repeat]
    clear ih
    induction n generalizing f with
    | zero => rfl
    | succ n ih => simp only [Nat.repeat, ih]

/-- Dos plazos seguidos de días suman sus días: `m` días y después `n` días
vencen el mismo día que `m + n` días. -/
theorem plazos_seguidos (feriados : List Fecha) (f : Fecha) (m n : Nat) :
    vencimientoEnDias feriados (vencimientoEnDias feriados f m) n =
      vencimientoEnDias feriados f (m + n) := by
  induction m generalizing f with
  | zero => simp [vencimientoEnDias]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [vencimientoEnDias]
    exact ih _

/-- El viernes 11 de diciembre de 2026 es día 5 de la semana. -/
example : diaDeLaSemana ⟨2026, 12, 11⟩ = 5 := by decide

/-- Un plazo de tres días notificado el viernes 11 de diciembre de 2026 vence el
miércoles 16: el sábado y el domingo no cuentan. -/
example : vencimientoEnDias [] ⟨2026, 12, 11⟩ 3 = ⟨2026, 12, 16⟩ := by decide

/-- Con el feriado de Navidad (viernes 25 de diciembre de 2026), tres días
contados desde el martes 22 vencen el lunes 28. -/
example : vencimientoEnDias [⟨2026, 12, 25⟩] ⟨2026, 12, 22⟩ 3 = ⟨2026, 12, 28⟩ := by
  decide

/-- Un mes desde el 31 de enero de 2026 vence el 28 de febrero, que es sábado:
se prorroga al lunes 2 de marzo. -/
example : vencimientoEnMeses [] ⟨2026, 1, 31⟩ 1 = ⟨2026, 3, 2⟩ := by decide

/-- Cinco años desde el 29 de febrero de 2024 vencen el 28 de febrero de 2029,
miércoles. -/
example : vencimientoEnAnios [] ⟨2024, 2, 29⟩ 5 = ⟨2029, 2, 28⟩ := by decide

/-! ## Art. 19: exigibilidad -/

/-- Quién liquida la obligación, a falta de fecha legal (Art. 19). -/
inductive QuienLiquida where
  /-- La liquida el contribuyente o el responsable, con su declaración. -/
  | sujetoPasivo
  /-- La liquida y determina la administración tributaria. -/
  | administracion
  deriving Repr, DecidableEq

/-- Art. 19: "La obligación tributaria es exigible a partir de la fecha que la
ley señale para el efecto." A falta de ella: "Cuando la liquidación deba
efectuarla el contribuyente o el responsable, desde el vencimiento del plazo
fijado para la presentación de la declaración respectiva" y "Cuando por mandato
legal corresponda a la administración tributaria efectuar la liquidación y
determinar la obligación, desde el día siguiente al de su notificación."

`ultimoDiaParaDeclarar` es el último día del plazo para declarar; la obligación
es exigible desde el día siguiente (I-403). -/
def fechaDeExigibilidad (fechaLegal : Option Fecha) (quien : QuienLiquida)
    (ultimoDiaParaDeclarar notificacion : Fecha) : Fecha :=
  match fechaLegal with
  | some f => f
  | none =>
    match quien with
    | .sujetoPasivo => diaSiguiente ultimoDiaParaDeclarar
    | .administracion => diaSiguiente notificacion

/-- La fecha que fija la ley prevalece sobre las reglas supletorias. -/
theorem fecha_legal_prevalece (f : Fecha) (q : QuienLiquida) (d n : Fecha) :
    fechaDeExigibilidad (some f) q d n = f := rfl

/-- Una declaración que vence el 28 de febrero de 2027 hace exigible la
obligación desde el 1 de marzo. -/
example : fechaDeExigibilidad none .sujetoPasivo ⟨2027, 2, 28⟩ ⟨2027, 1, 1⟩ = ⟨2027, 3, 1⟩ := by
  decide

/-! ## Arts. 78 a 80: competencia -/

/-- Art. 78: "se considere incompetente para resolverlo, así lo declarará
dentro de tres días y, en un plazo igual lo enviará ante la autoridad que lo
fuere". -/
def diasParaDeclararseIncompetente : Nat := 3

/-- Art. 79: "la autoridad receptora, dentro de tres días, avocará conocimiento
de los asuntos que le competan". -/
def diasParaAvocarConocimiento : Nat := 3

/-- Art. 80: "lo resolverá el superior jerárquico común en el plazo de ocho
días de producido." -/
def diasParaResolverConflicto : Nat := 8

/-- Art. 78: día límite para enviar el trámite a la autoridad competente: tres
días para declararse incompetente y otros tres para enviarlo, desde el día de
la presentación. -/
def limiteParaEnviar (feriados : List Fecha) (presentacion : Fecha) : Fecha :=
  vencimientoEnDias feriados
    (vencimientoEnDias feriados presentacion diasParaDeclararseIncompetente)
    diasParaDeclararseIncompetente

/-- El trámite llega a la autoridad competente, a más tardar, seis días hábiles
después de presentado. -/
theorem envio_en_seis_dias (feriados : List Fecha) (p : Fecha) :
    limiteParaEnviar feriados p = vencimientoEnDias feriados p 6 :=
  plazos_seguidos feriados p 3 3

/-! ## Art. 111: notificación por la prensa -/

/-- Art. 111: "la notificación de los actos administrativos iniciales se hará
por la prensa, por tres veces en días distintos, en uno de los periódicos de
mayor circulación del lugar".

Art. 111: "Las notificaciones por la prensa surtirán efecto desde el día hábil
siguiente al de la última publicación."

Las publicaciones van en orden de fecha. Si no hay tres en días distintos, la
notificación no surte efecto. -/
def efectoDeLaNotificacionPorPrensa (feriados : List Fecha) (publicaciones : List Fecha) :
    Option Fecha :=
  if publicaciones.eraseDups.length < 3 then none
  else (publicaciones.getLast?).map fun ultima => vencimientoEnDias feriados ultima 1

/-- Dos publicaciones no bastan. -/
example : efectoDeLaNotificacionPorPrensa [] [⟨2026, 12, 1⟩, ⟨2026, 12, 3⟩] = none := by decide

/-- Publicada el martes 1, el jueves 3 y el viernes 4 de diciembre de 2026, la
notificación surte efecto el lunes 7. -/
example : efectoDeLaNotificacionPorPrensa [] [⟨2026, 12, 1⟩, ⟨2026, 12, 3⟩, ⟨2026, 12, 4⟩] =
    some ⟨2026, 12, 7⟩ := by
  decide

/-! ## Innumerado tras el Art. 86: fuerza mayor -/

/-- Innumerado tras el Art. 86 (`innumerado-tras-86-1`): "que se encuentren
decurriendo al momento de producirse un hecho de fuerza mayor o caso fortuito,
que impida su despacho, se suspenderán hasta que se superen las causas que lo
provocaron, momento desde el cual se continuará su cómputo."

Días que cuentan para un plazo: los transcurridos menos los de suspensión. -/
def diasComputables (transcurridos suspendidos : Nat) : Nat := transcurridos - suspendidos

/-- Un plazo de `plazo` días ya venció. -/
def plazoVencido (plazo transcurridos suspendidos : Nat) : Bool :=
  decide (plazo ≤ diasComputables transcurridos suspendidos)

/-- La suspensión nunca adelanta el vencimiento: si el plazo venció con
suspensión, también habría vencido sin ella. -/
theorem suspension_no_adelanta (p t s : Nat) (h : plazoVencido p t s = true) :
    plazoVencido p t 0 = true := by
  unfold plazoVencido diasComputables at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  omega

/-- Veinte días de un plazo con cinco de suspensión: a los veinte días
transcurridos aún no vence; a los veinticinco, sí. -/
example : plazoVencido 20 20 5 = false := by decide

example : plazoVencido 20 25 5 = true := by decide

end LeyesEcuador.CodigoTributario
