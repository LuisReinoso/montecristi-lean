import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Asociaciones, multas y procedimiento (Ley Orgánica de Defensa del Consumidor, Arts. 62, 70 a 72, 74 a 77, 79, 80, 85 y 86)

Autor: Daniel Sánchez

El número mínimo de miembros de una asociación de consumidores, los rangos de
las multas del Capítulo XIII, la reincidencia, el plazo de los peritos y el
término para apelar.

Las multas se dan como rangos en centavos. Cuál cifra del rango se impone lo
decide la autoridad con los criterios del Art. 80 (gravedad, cuantía y
condiciones económicas); el modelo solo comprueba que la multa cabe en el
rango. Los porcentajes se redondean hacia abajo al centavo (I-01). En la
reincidencia sube el máximo y no el mínimo (I-1313); el Art. 76 tiene su
propia regla de reincidencia (I-1314). El segundo inciso del Art. 70 cambia el
rango solo de la multa general de ese artículo (I-1315).

Fuente: Ley Orgánica de Defensa del Consumidor, texto consolidado de Lexis con
última reforma del 11-II-2022. El Art. 70 lo sustituyó la Disposición
Reformatoria Primera, numeral 9, de la ley publicada en el R.O.-S. 1,
11-II-2022 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.DefensaConsumidor

/-! ## Art. 62: requisitos de las asociaciones de consumidores -/

/-- Lo que se comprueba de una asociación de consumidores. -/
structure AsociacionDeConsumidores where
  tienePersoneriaJuridica : Bool
  miembros : Nat
  incluyePersonasJuridicasComerciales : Bool
  realizaActividadesComercialesReligiosasOPoliticas : Bool
  persigueLucro : Bool
  aceptaAnunciosComerciales : Bool
  explotaComercialmenteLaInformacion : Bool
  deriving DecidableEq, Repr

/-- Art. 62: para actuar "válida y legítimamente en la promoción y defensa de
los derechos que esta Ley consagra", la asociación debe, entre otros
requisitos, "Conformarse con un número no menor a cincuenta miembros" y "No
perseguir fines de lucro". Se comprueban los siete numerales. -/
def asociacionHabilitada (a : AsociacionDeConsumidores) : Bool :=
  a.tienePersoneriaJuridica && decide (50 ≤ a.miembros) &&
    !a.incluyePersonasJuridicasComerciales &&
    !a.realizaActividadesComercialesReligiosasOPoliticas && !a.persigueLucro &&
    !a.aceptaAnunciosComerciales && !a.explotaComercialmenteLaInformacion

/-- Con menos de cincuenta miembros ninguna asociación está habilitada. -/
theorem menos_de_cincuenta_no_habilita (a : AsociacionDeConsumidores) (h : a.miembros < 50) :
    asociacionHabilitada a = false := by
  have : decide (50 ≤ a.miembros) = false := by simp; omega
  simp [asociacionHabilitada, this]

/-- Una asociación de cincuenta miembros que cumple lo demás está habilitada;
con cuarenta y nueve, no. -/
example : asociacionHabilitada ⟨true, 50, false, false, false, false, false⟩ = true ∧
    asociacionHabilitada ⟨true, 49, false, false, false, false, false⟩ = false := by decide

/-! ## Rangos de multa -/

/-- Una multa entre un mínimo y un máximo, en centavos. -/
structure RangoDeMulta where
  minimo : Nat
  maximo : Nat
  deriving DecidableEq, Repr

/-- La multa cabe en el rango. -/
def RangoDeMulta.admite (r : RangoDeMulta) (multa : Nat) : Bool :=
  decide (r.minimo ≤ multa ∧ multa ≤ r.maximo)

/-! ## Art. 70: multa general -/

/-- Art. 70: las infracciones sin sanción específica "serán sancionadas con una
multa de cien a mil dólares de los Estados Unidos de América". -/
def multaGeneral : RangoDeMulta := ⟨usd 100, usd 1000⟩

/-- Art. 70: "En el caso de ser una persona obligada a llevar contabilidad la
sanción será de uno (1) hasta diez (10) salarios básicos unificados del
trabajador en general a la fecha de la infracción." -/
def multaGeneralConContabilidad (salarioBasico : Centavos) : RangoDeMulta :=
  ⟨salarioBasico, 10 * salarioBasico⟩

/-- Art. 70: "Estas sanciones no serán aplicables a infracciones tipificadas en
el Código Orgánico Monetario y Financiero ni la Ley Orgánica de
Telecomunicaciones". El rango que corresponde a una infracción sin sanción
específica, con el salario básico del año de la infracción. `none` si la
infracción está tipificada en esas leyes o si el modelo no tiene el salario de
ese año. -/
def rangoArt70 (tipificadaEnCOMFoLOT obligadoAContabilidad : Bool) (anio : Nat) :
    Option RangoDeMulta :=
  if tipificadaEnCOMFoLOT then none
  else if obligadoAContabilidad then (Acuerdos.salarioBasico anio).map multaGeneralConContabilidad
  else some multaGeneral

/-- En 2026, quien lleva contabilidad paga entre US$ 482 y US$ 4.820; quien no,
entre US$ 100 y US$ 1.000. -/
example : rangoArt70 false true 2026 = some ⟨usd 482, usd 4820⟩ ∧
    rangoArt70 false false 2026 = some ⟨usd 100, usd 1000⟩ ∧
    rangoArt70 true true 2026 = none := by decide

/-- Con el salario básico de cualquier año del modelo, el rango para quien
lleva contabilidad empieza por encima del rango general. -/
theorem contabilidad_mas_severa (anio : Nat) (r : RangoDeMulta)
    (h : rangoArt70 false true anio = some r) : multaGeneral.minimo < r.minimo := by
  have hs : ∀ s, Acuerdos.salarioBasico anio = some s → usd 100 < s := by
    intro s hs
    unfold Acuerdos.salarioBasico at hs
    split at hs <;> first | (cases hs; decide) | cases hs
  simp only [rangoArt70, Bool.false_eq_true, ↓reduceIte] at h
  cases hsb : Acuerdos.salarioBasico anio with
  | none => simp [hsb] at h
  | some s =>
    simp only [hsb, Option.map_some, Option.some.injEq] at h
    subst h
    exact hs s hsb

/-! ## Art. 71: reparación, reposición o devolución -/

/-- Art. 71: la reparación, la reposición o la devolución se cumplen "en un
plazo no superior a treinta días". -/
def reparacionATiempo (dias : Nat) : Bool := decide (dias ≤ 30)

/-- Art. 71: el proveedor que incumple "será sancionado con una multa
equivalente al valor del bien o servicio, que en ningún caso será inferior a
ciento veinte dólares de los Estados Unidos de América". -/
def multaArt71 (valorDelBien : Centavos) : Centavos := max valorDelBien (usd 120)

/-- La multa nunca baja de US$ 120. -/
theorem multaArt71_minima (v : Centavos) : usd 120 ≤ multaArt71 v := Nat.le_max_right _ _

/-- Y nunca baja del valor del bien. -/
theorem multaArt71_valor (v : Centavos) : v ≤ multaArt71 v := Nat.le_max_left _ _

/-- Un bien de US$ 80 lleva una multa de US$ 120; uno de US$ 300, de US$ 300. -/
example : multaArt71 (usd 80) = usd 120 ∧ multaArt71 (usd 300) = usd 300 := by decide

/-! ## Art. 72: publicidad engañosa o abusiva -/

/-- Art. 72: el proveedor cuya publicidad sea engañosa o abusiva "será
sancionado con una multa de mil a cuatro mil dólares de los Estados Unidos de
América". -/
def multaPublicidadEnganosa : RangoDeMulta := ⟨usd 1000, usd 4000⟩

/-- Art. 72: "La difusión de la rectificación no será menor al treinta por
ciento (30%) de la difusión del mensaje sancionado." Las dos difusiones se
miden en la misma unidad (pautas, segundos, ejemplares) y se comparan sin
redondear (I-1316). -/
def rectificacionSuficiente (difusionDelMensaje difusionDeLaRectificacion : Nat) : Bool :=
  decide (30 * difusionDelMensaje ≤ 100 * difusionDeLaRectificacion)

/-- Un mensaje pautado diez veces exige al menos tres pautas de
rectificación. -/
example : rectificacionSuficiente 10 3 = true ∧ rectificacionSuficiente 10 2 = false := by
  decide

/-- Un mensaje de once pautas exige cuatro: con tres no llega al 30 %. -/
example : rectificacionSuficiente 11 3 = false ∧ rectificacionSuficiente 11 4 = true := by
  decide

/-! ## Arts. 74, 75, 77 y 79: otras multas -/

/-- Art. 74: quien incumple el Art. 58 "será sancionado con multa de mil a
cinco mil dólares de los Estados Unidos de América". -/
def multaArt74 : RangoDeMulta := ⟨usd 1000, usd 5000⟩

/-- Art. 75: el proveedor de servicios defectuosos "será sancionado con una
multa de cincuenta a quinientos dólares de los Estados Unidos de América". -/
def multaServiciosDefectuosos : RangoDeMulta := ⟨usd 50, usd 500⟩

/-- Art. 75: además, el consumidor tiene derecho "a que le sea restituido el
valor cancelado". La restitución es todo lo pagado. -/
def restitucionServicioDefectuoso (valorCancelado : Centavos) : Centavos := valorCancelado

/-- Art. 77: quien suspende sin justificación un servicio pagado "será
sancionado con una multa de mil a cinco mil dólares de los Estados Unidos de
América". -/
def multaSuspensionInjustificada : RangoDeMulta := ⟨usd 1000, usd 5000⟩

/-- Art. 79: "será sancionado con multa de quinientos a cinco mil dólares de
los Estados Unidos de América" el proveedor que niega o falsea la información
requerida por la autoridad, o impide la inspección. -/
def multaRequerimientoDeInformacion : RangoDeMulta := ⟨usd 500, usd 5000⟩

/-- Los Arts. 74 y 77 fijan el mismo rango. -/
theorem art74_igual_art77 : multaArt74 = multaSuspensionInjustificada := rfl

/-- Una multa de US$ 600 cabe en el Art. 79 y no en el Art. 77. -/
example : multaRequerimientoDeInformacion.admite (usd 600) = true ∧
    multaSuspensionInjustificada.admite (usd 600) = false := by decide

/-! ## Art. 76: sobreventa de localidades -/

/-- Art. 76: se sanciona a los organizadores que "pongan en venta una cantidad
de localidades que supere la capacidad de los respectivos recintos". -/
def sobreventa (localidadesEnVenta capacidad : Nat) : Bool := decide (capacidad < localidadesEnVenta)

/-- Art. 76: "Serán sancionados con multa equivalente al diez por ciento (10%)
del valor recaudado en taquilla". "En caso de reincidencia a lo dispuesto en el
presente artículo, la multa será equivalente al veinte por ciento (20%) del
valor de la taquilla". Es una cifra fija, no un rango (I-1314). -/
def multaSobreventa (taquilla : Centavos) (reincidente : Bool) : Centavos :=
  if reincidente then porcentaje 20 taquilla else porcentaje 10 taquilla

/-- La multa de la reincidencia es al menos el doble de la primera. -/
theorem reincidencia_sobreventa_al_menos_doble (t : Centavos) :
    2 * multaSobreventa t false ≤ multaSobreventa t true := by
  have h : ∀ x : Nat, 2 * (x * 10 / 100) ≤ x * 20 / 100 := by intro x; omega
  exact h t

/-- Vender 5.200 entradas para un recinto de 5.000 es sobreventa. Con una
taquilla de US$ 100.000, la multa es US$ 10.000, y US$ 20.000 si reincide. -/
example : sobreventa 5200 5000 = true ∧ sobreventa 5000 5000 = false ∧
    multaSobreventa (usd 100000) false = usd 10000 ∧
    multaSobreventa (usd 100000) true = usd 20000 := by decide

/-! ## Art. 80: reincidencia -/

/-- Art. 80: "se considerará reincidente al proveedor que sea sancionado por
una misma infracción a esta Ley, dos veces o más dentro del mismo año
calendario." Se cuentan las sanciones por esa infracción en el año, incluida
la que se impone (I-1313). -/
def reincidente (sancionesEnElAnio : Nat) : Bool := decide (2 ≤ sancionesEnElAnio)

/-- Art. 80: "En caso de reincidencia en las infracciones que establece la
presente ley, la multa señalada podrá ser elevada al doble". Sube el máximo; el
mínimo no cambia (I-1313). -/
def RangoDeMulta.conReincidencia (r : RangoDeMulta) : RangoDeMulta := ⟨r.minimo, 2 * r.maximo⟩

/-- El rango aplicable según las sanciones del año. -/
def rangoConReincidencia (r : RangoDeMulta) (sancionesEnElAnio : Nat) : RangoDeMulta :=
  if reincidente sancionesEnElAnio then r.conReincidencia else r

/-- Toda multa que cabía sin reincidencia sigue cabiendo con ella. -/
theorem reincidencia_amplia (r : RangoDeMulta) (n m : Nat) (h : r.admite m = true) :
    (rangoConReincidencia r n).admite m = true := by
  simp only [RangoDeMulta.admite, decide_eq_true_eq] at h
  unfold rangoConReincidencia
  split
  · show decide (r.minimo ≤ m ∧ m ≤ 2 * r.maximo) = true
    simp only [decide_eq_true_eq]
    omega
  · simp only [RangoDeMulta.admite, decide_eq_true_eq]
    exact h

/-- La primera sanción del año no es reincidencia; la segunda sí. -/
example : reincidente 1 = false ∧ reincidente 2 = true := by decide

/-- Reincidente en publicidad engañosa: hasta US$ 8.000. -/
example : rangoConReincidencia multaPublicidadEnganosa 2 = ⟨usd 1000, usd 8000⟩ ∧
    (rangoConReincidencia multaPublicidadEnganosa 2).admite (usd 6000) = true ∧
    (rangoConReincidencia multaPublicidadEnganosa 1).admite (usd 6000) = false := by decide

/-! ## Arts. 85 y 86: peritos y apelación -/

/-- Art. 85: para los peritajes "se concederá el plazo de hasta quince días";
si se practican en el exterior, "el plazo antes señalado podrá extenderse
hasta por treinta días". Son treinta en total (I-1317), en días calendario
(I-1305). -/
def plazoPericialMaximo (enElExterior : Bool) : Nat := if enElExterior then 30 else 15

/-- El informe pericial llega a tiempo. -/
def peritajeATiempo (dias : Nat) (enElExterior : Bool) : Bool :=
  decide (dias ≤ plazoPericialMaximo enElExterior)

/-- Un informe a los veinte días solo llega a tiempo si se hizo en el
exterior. -/
example : peritajeATiempo 20 false = false ∧ peritajeATiempo 20 true = true := by decide

/-- Art. 86: "se podrá interponer el recurso de apelación dentro del término de
tres días, contados a partir de la notificación con el fallo." Días hábiles,
que llegan ya contados (I-1305). -/
def apelacionATiempo (diasHabilesDesdeLaNotificacion : Nat) : Bool :=
  decide (diasHabilesDesdeLaNotificacion ≤ 3)

example : apelacionATiempo 3 = true ∧ apelacionATiempo 4 = false := by decide

end LeyesEcuador.DefensaConsumidor
