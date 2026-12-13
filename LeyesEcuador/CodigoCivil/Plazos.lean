import LeyesEcuador.Basico

/-!
# Cómputo de plazos (Código Civil, Arts. 33, 34 y 35)

Autor: Daniel Sánchez

> Todos los plazos de días, meses o años de que se haga mención en las leyes,
> o en los decretos del Presidente de la República o de los tribunales o
> juzgados, se entenderá que han de ser completos; y correrán, además, hasta
> la media noche del último día del plazo.
> El primero y el último día de un plazo de meses o años deberán tener una
> misma fecha en los respectivos meses. El plazo de un mes podrá ser, por
> consiguiente, de veintiocho, veintinueve, treinta o treinta y un días, y el
> plazo de un año de trescientos sesenta y cinco o trescientos sesenta y seis
> días, según los casos.

Las fechas son del calendario gregoriano. Un plazo de meses termina el día con
la misma fecha del mes de llegada; si ese mes no tiene esa fecha, el último
día del mes (Art. 33, inciso tercero). Un plazo de años es uno de doce meses
por cada año (I-1504). En un plazo de días no cuenta el día en que empieza
(I-1503).

Lean prueba que el plazo de un mes dura de 28 a 31 días y el de un año 365 o
366, como dice el Art. 33, y que sumar un mes dos veces no siempre equivale a
sumar dos meses.
-/

namespace LeyesEcuador.CodigoCivil

/-! ## Calendario -/

/-- Una fecha del calendario gregoriano. `mes` va de 1 a 12. -/
structure Fecha where
  anio : Nat
  mes : Nat
  dia : Nat
  deriving Repr, DecidableEq

/-- Año bisiesto del calendario gregoriano. -/
def esBisiesto (a : Nat) : Bool := a % 4 == 0 && (a % 100 != 0 || a % 400 == 0)

/-- Días del mes `m` del año `a`. -/
def diasDelMes (a m : Nat) : Nat :=
  match m with
  | 2 => if esBisiesto a then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

theorem diasDelMes_ge (a m : Nat) : 28 ≤ diasDelMes a m := by
  unfold diasDelMes
  split <;> (try split) <;> omega

theorem diasDelMes_le (a m : Nat) : diasDelMes a m ≤ 31 := by
  unfold diasDelMes
  split <;> (try split) <;> omega

/-- Una fecha que existe en el calendario. -/
def Fecha.valida (f : Fecha) : Bool :=
  1 ≤ f.mes && f.mes ≤ 12 && 1 ≤ f.dia && f.dia ≤ diasDelMes f.anio f.mes

/-- Días de los años anteriores a `a`, contando el año 0 como bisiesto. -/
def diasAntesDelAnio (a : Nat) : Nat :=
  365 * a + (a + 3) / 4 - (a + 99) / 100 + (a + 399) / 400

/-- Días de los meses anteriores al mes `m` del año `a`. -/
def diasAntesDelMes (a : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | m + 2 => diasAntesDelMes a (m + 1) + diasDelMes a (m + 1)

/-- Número de día de una fecha: sirve para restar fechas. -/
def Fecha.ordinal (f : Fecha) : Nat :=
  diasAntesDelAnio f.anio + diasAntesDelMes f.anio f.mes + f.dia

/-- Días que van de `f` a `g`. -/
def diasEntre (f g : Fecha) : Nat := g.ordinal - f.ordinal

/-! ## Art. 33: plazos de meses y años -/

/-- Art. 33, incisos segundo y tercero: "Si el mes en que ha de principiar un
plazo de meses o años constare de más días que el mes en que ha de terminar el
plazo, y si el plazo corriere desde alguno de los días en que el primero de
dichos meses excede al segundo, el último día del plazo será el último día de
este segundo mes." Último día de un plazo de `n` meses que empieza en `f`. -/
def finPlazoMeses (f : Fecha) (n : Nat) : Fecha :=
  let total := f.anio * 12 + (f.mes - 1) + n
  let anio := total / 12
  let mes := total % 12 + 1
  { anio, mes, dia := min f.dia (diasDelMes anio mes) }

/-- Art. 33: un plazo de años es de doce meses por año (I-1504). -/
def finPlazoAnios (f : Fecha) (n : Nat) : Fecha := finPlazoMeses f (12 * n)

/-- El último día de un plazo de meses es siempre una fecha del calendario. -/
theorem finPlazoMeses_valida (f : Fecha) (n : Nat) (h : f.valida = true) :
    (finPlazoMeses f n).valida = true := by
  simp only [Fecha.valida, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have h28 := diasDelMes_ge ((f.anio * 12 + (f.mes - 1) + n) / 12)
    ((f.anio * 12 + (f.mes - 1) + n) % 12 + 1)
  simp only [finPlazoMeses]
  refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, Nat.min_le_right _ _⟩

/-- Art. 33: "El primero y el último día de un plazo de meses o años deberán
tener una misma fecha en los respectivos meses." Mientras el día exista en el
mes de llegada, se conserva. -/
theorem finPlazoMeses_misma_fecha (f : Fecha) (n : Nat) (h : f.dia ≤ 28) :
    (finPlazoMeses f n).dia = f.dia := by
  simp only [finPlazoMeses]
  have := diasDelMes_ge ((f.anio * 12 + (f.mes - 1) + n) / 12)
    ((f.anio * 12 + (f.mes - 1) + n) % 12 + 1)
  omega

/-- Un mes desde el 15 de enero de 2026 vence el 15 de febrero. -/
example : finPlazoMeses ⟨2026, 1, 15⟩ 1 = ⟨2026, 2, 15⟩ := by decide

/-- Desde el 31 de enero, el mes vence el último día de febrero: el 28 en
2025 y el 29 en 2024. -/
example : finPlazoMeses ⟨2025, 1, 31⟩ 1 = ⟨2025, 2, 28⟩ := by decide

example : finPlazoMeses ⟨2024, 1, 31⟩ 1 = ⟨2024, 2, 29⟩ := by decide

/-- Un año desde el 29 de febrero de 2024 vence el 28 de febrero de 2025. -/
example : finPlazoAnios ⟨2024, 2, 29⟩ 1 = ⟨2025, 2, 28⟩ := by decide

/-- Un plazo que cruza el fin de año. -/
example : finPlazoMeses ⟨2025, 11, 30⟩ 3 = ⟨2026, 2, 28⟩ := by decide

/-- Sumar un mes dos veces no es sumar dos meses: desde el 31 de enero, un mes
y luego otro llevan al 28 de marzo; dos meses llevan al 31 de marzo. -/
theorem dos_plazos_de_un_mes_no_son_uno_de_dos :
    finPlazoMeses (finPlazoMeses ⟨2025, 1, 31⟩ 1) 1 ≠ finPlazoMeses ⟨2025, 1, 31⟩ 2 := by
  decide

/-! ## Art. 33: largo de los plazos de un mes y de un año -/

/-- Pasar del día `d` de un mes válido al mismo día (o al último) del mes
siguiente. Lema de cálculo para los teoremas del Art. 33. -/
theorem diasAntesDelMes_succ (a m : Nat) (h : 1 ≤ m) :
    diasAntesDelMes a (m + 1) = diasAntesDelMes a m + diasDelMes a m := by
  match m, h with
  | k + 1, _ => rfl

theorem esBisiesto_iff (a : Nat) :
    esBisiesto a = true ↔ a % 4 = 0 ∧ (a % 100 ≠ 0 ∨ a % 400 = 0) := by
  simp [esBisiesto]

theorem diasAntesDelAnio_succ (a : Nat) :
    diasAntesDelAnio (a + 1) = diasAntesDelAnio a + (if esBisiesto a then 366 else 365) := by
  have h := esBisiesto_iff a
  simp only [diasAntesDelAnio]
  by_cases h4 : a % 4 = 0
  · by_cases h100 : a % 100 = 0
    · by_cases h400 : a % 400 = 0
      · rw [h.mpr ⟨h4, Or.inr h400⟩]
        simp only [↓reduceIte]
        omega
      · have hb : esBisiesto a = false := Bool.eq_false_iff.mpr (fun hb => by
          have := h.mp hb
          omega)
        rw [hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
    · rw [h.mpr ⟨h4, Or.inl h100⟩]
      simp only [↓reduceIte]
      omega
  · have hb : esBisiesto a = false := Bool.eq_false_iff.mpr (fun hb => by
      have := h.mp hb
      omega)
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- Dos años seguidos no son bisiestos los dos. -/
theorem no_dos_bisiestos_seguidos (a : Nat) :
    ¬ (esBisiesto a = true ∧ esBisiesto (a + 1) = true) := by
  simp only [esBisiesto, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  omega

/-- Fuera de febrero, los días del mes no dependen del año. -/
theorem diasDelMes_fuera_de_febrero (a b m : Nat) (h : m ≠ 2) :
    diasDelMes a m = diasDelMes b m := by
  unfold diasDelMes
  split <;> simp_all

theorem diasDelMes_febrero (a : Nat) :
    diasDelMes a 2 = if esBisiesto a then 29 else 28 := rfl

/-- Días antes de cada mes: los de un año común, más uno desde marzo si el año
es bisiesto. -/
def diasAntesDelMesComun : Nat → Nat
  | 2 => 31
  | 3 => 59
  | 4 => 90
  | 5 => 120
  | 6 => 151
  | 7 => 181
  | 8 => 212
  | 9 => 243
  | 10 => 273
  | 11 => 304
  | 12 => 334
  | _ => 0

theorem diasAntesDelMes_eq (a m : Nat) (h : m ≤ 12) :
    diasAntesDelMes a m =
      diasAntesDelMesComun m + (if esBisiesto a && decide (3 ≤ m) then 1 else 0) := by
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
      m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hb : esBisiesto a <;>
    simp [diasAntesDelMes, diasAntesDelMesComun, diasDelMes, hb]

/-- Art. 33: "El plazo de un mes podrá ser, por consiguiente, de veintiocho,
veintinueve, treinta o treinta y un días". -/
theorem plazo_de_un_mes (f : Fecha) (h : f.valida = true) :
    28 ≤ diasEntre f (finPlazoMeses f 1) ∧ diasEntre f (finPlazoMeses f 1) ≤ 31 := by
  simp only [Fecha.valida, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h12⟩, hd1⟩, hd⟩ := h
  simp only [diasEntre, Fecha.ordinal, finPlazoMeses]
  by_cases hm : f.mes = 12
  · have ha : (f.anio * 12 + (f.mes - 1) + 1) / 12 = f.anio + 1 := by omega
    have hmes : (f.anio * 12 + (f.mes - 1) + 1) % 12 + 1 = 1 := by omega
    rw [ha, hmes, diasAntesDelAnio_succ, diasAntesDelMes_eq _ _ (by omega),
      diasAntesDelMes_eq _ _ (by omega)]
    rw [hm] at hd ⊢
    have h31 : diasDelMes f.anio 12 = 31 := rfl
    have h31' : diasDelMes (f.anio + 1) 1 = 31 := rfl
    rw [h31'] at *
    cases hb : esBisiesto f.anio <;> simp [diasAntesDelMesComun] <;> omega
  · have ha : (f.anio * 12 + (f.mes - 1) + 1) / 12 = f.anio := by omega
    have hmes : (f.anio * 12 + (f.mes - 1) + 1) % 12 + 1 = f.mes + 1 := by omega
    rw [ha, hmes, diasAntesDelMes_succ _ _ h1]
    have := diasDelMes_ge f.anio (f.mes + 1)
    have := diasDelMes_le f.anio f.mes
    have := diasDelMes_ge f.anio f.mes
    omega

/-- Art. 33: "el plazo de un año de trescientos sesenta y cinco o trescientos
sesenta y seis días, según los casos." -/
theorem plazo_de_un_anio (f : Fecha) (h : f.valida = true) :
    365 ≤ diasEntre f (finPlazoAnios f 1) ∧ diasEntre f (finPlazoAnios f 1) ≤ 366 := by
  simp only [Fecha.valida, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h12⟩, hd1⟩, hd⟩ := h
  simp only [diasEntre, Fecha.ordinal, finPlazoAnios, finPlazoMeses]
  have ha : (f.anio * 12 + (f.mes - 1) + 12 * 1) / 12 = f.anio + 1 := by omega
  have hmes : (f.anio * 12 + (f.mes - 1) + 12 * 1) % 12 + 1 = f.mes := by omega
  rw [ha, hmes, diasAntesDelAnio_succ, diasAntesDelMes_eq _ _ h12,
    diasAntesDelMes_eq _ _ h12]
  have hno := no_dos_bisiestos_seguidos f.anio
  by_cases hm : f.mes = 2
  · rw [hm] at hd ⊢
    rw [diasDelMes_febrero] at hd
    rw [diasDelMes_febrero]
    cases hb : esBisiesto f.anio <;> cases hb' : esBisiesto (f.anio + 1) <;>
      simp_all [diasAntesDelMesComun] <;> omega
  · rw [← diasDelMes_fuera_de_febrero f.anio (f.anio + 1) f.mes hm]
    cases hb : esBisiesto f.anio <;> cases hb' : esBisiesto (f.anio + 1) <;>
      simp_all <;> (try split) <;> omega

/-! ## Art. 34: hasta la media noche del último día -/

/-- Art. 34: "Cuando se dice que un acto debe ejecutarse en o dentro de cierto
plazo, se entenderá que vale si se ejecuta antes de la media noche en que
termina el último día del plazo". -/
def actoEnPlazo (ultimoDia diaDelActo : Fecha) : Bool :=
  decide (diaDelActo.ordinal ≤ ultimoDia.ordinal)

/-- Art. 34: "se entenderá que estos derechos no nacen o expiran sino después
de la media noche en que termina el último día de dicho espacio de tiempo." -/
def derechoNacidoOExpirado (ultimoDia hoy : Fecha) : Bool :=
  decide (ultimoDia.ordinal < hoy.ordinal)

/-- Las dos reglas del Art. 34 son complementarias: mientras se puede actuar
dentro del plazo, el derecho que depende del plazo todavía no nace ni expira, y
al revés. -/
theorem acto_en_plazo_iff (u d : Fecha) :
    actoEnPlazo u d = !derechoNacidoOExpirado u d := by
  simp only [actoEnPlazo, derechoNacidoOExpirado]
  by_cases h : d.ordinal ≤ u.ordinal
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

/-- El último día del plazo todavía sirve para actuar. -/
example : actoEnPlazo ⟨2026, 2, 15⟩ ⟨2026, 2, 15⟩ = true := by decide

/-- Al día siguiente el derecho ya nació o expiró. -/
example : derechoNacidoOExpirado ⟨2026, 2, 15⟩ ⟨2026, 2, 16⟩ = true := by decide

/-! ## Art. 35: días feriados y días útiles -/

/-- Art. 35: "se comprenderán aún los días feriados; a menos que el plazo
señalado sea de días útiles, expresándose así, pues, en tal caso, no se
contarán los feriados." `feriados` marca cada día transcurrido desde que
empieza el plazo, sin contar el día inicial (I-1503). -/
def diasQueCuentan (utiles : Bool) (feriados : List Bool) : Nat :=
  if utiles then (feriados.filter (fun f => !f)).length else feriados.length

/-- Un plazo de `n` días se cumplió. -/
def plazoDeDiasCumplido (n : Nat) (utiles : Bool) (feriados : List Bool) : Bool :=
  decide (n ≤ diasQueCuentan utiles feriados)

/-- Un plazo de días útiles nunca se cumple antes que uno de días corridos del
mismo largo. -/
theorem utiles_no_antes_que_corridos (n : Nat) (feriados : List Bool)
    (h : plazoDeDiasCumplido n true feriados = true) :
    plazoDeDiasCumplido n false feriados = true := by
  simp only [plazoDeDiasCumplido, diasQueCuentan, decide_eq_true_eq, ↓reduceIte,
    Bool.false_eq_true] at h ⊢
  exact Nat.le_trans h (List.length_filter_le _ _)

/-- Sin feriados, las dos cuentas coinciden. -/
theorem sin_feriados_iguales (k : Nat) :
    diasQueCuentan true (List.replicate k false) = diasQueCuentan false (List.replicate k false) := by
  simp [diasQueCuentan]

/-- Tres días con un sábado y un domingo de por medio: el plazo de tres días
corridos se cumplió, el de tres días útiles todavía no. -/
example : plazoDeDiasCumplido 3 false [false, true, true] = true := by decide

example : plazoDeDiasCumplido 3 true [false, true, true] = false := by decide

end LeyesEcuador.CodigoCivil
