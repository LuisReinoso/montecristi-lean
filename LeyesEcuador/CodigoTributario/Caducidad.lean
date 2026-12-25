import LeyesEcuador.CodigoTributario.PlazosTributarios

/-!
# Caducidad de la facultad determinadora (Código Tributario, Arts. 94 y 95)

Autor: Daniel Sánchez

La administración pierde la facultad de determinar la obligación a los cuatro
años de presentada la declaración, a los seis si no se presentó, y al año si se
trata de verificar un acto suyo o mixto (Art. 94). La notificación de la orden
de determinación interrumpe la caducidad, pero la orden no surte efecto si la
fiscalización no empieza en 20 días hábiles o se suspende más de 15 días
seguidos; y si al notificarla faltaba menos de un año, la interrupción dura a lo
sumo un año (Art. 95).

Los seis años sin declaración se cuentan desde el día en que debió presentarse
(I-406). Los quince días de suspensión se cuentan como días seguidos del
calendario (I-407).
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Art. 94: plazos -/

/-- Qué determina la administración (Art. 94). -/
inductive ObjetoDeDeterminacion where
  /-- Un tributo declarado por el sujeto pasivo, con la fecha de la
  declaración. -/
  | declarado (presentacion : Fecha)
  /-- Un tributo que debía declararse y no se declaró, con la fecha en que
  debió presentarse la declaración (I-406). -/
  | noDeclarado (debioPresentarse : Fecha)
  /-- La verificación de un acto de determinación del sujeto activo o mixto,
  con la fecha de su notificación. -/
  | actoDeLaAdministracion (notificacion : Fecha)
  deriving Repr, DecidableEq

/-- Art. 94: "caduca la facultad de la administración para determinar la
obligación tributaria, sin que se requiera de pronunciamiento previo, en cuatro
años contados desde la fecha en que se presentó la declaración".

Art. 94: "para el caso del sujeto pasivo que no haya presentado su
declaración, el plazo de caducidad será de seis años."

Art. 94: "la facultad determinadora caducará en un año contado desde la fecha
de la notificación de tales actos." -/
def aniosDeCaducidad : ObjetoDeDeterminacion → Nat
  | .declarado _ => 4
  | .noDeclarado _ => 6
  | .actoDeLaAdministracion _ => 1

/-- Desde cuándo corre la caducidad. -/
def inicioDeCaducidad : ObjetoDeDeterminacion → Fecha
  | .declarado f | .noDeclarado f | .actoDeLaAdministracion f => f

/-- Último día para notificar la determinación, sin interrupción. -/
def finDeCaducidad (feriados : List Fecha) (o : ObjetoDeDeterminacion) : Fecha :=
  vencimientoEnAnios feriados (inicioDeCaducidad o) (aniosDeCaducidad o)

/-- No declarar nunca da menos tiempo a la administración que declarar. -/
theorem no_declarar_da_mas_tiempo (f g : Fecha) :
    aniosDeCaducidad (.declarado f) < aniosDeCaducidad (.noDeclarado g) := by
  simp [aniosDeCaducidad]

/-- La declaración del impuesto a la renta de 2021, presentada el 11 de abril
de 2022 (lunes), puede determinarse hasta el 11 de abril de 2026, que es
sábado: el plazo se prorroga al lunes 13. -/
example : finDeCaducidad [] (.declarado ⟨2022, 4, 11⟩) = ⟨2026, 4, 13⟩ := by decide

/-! ## Art. 95: interrupción -/

/-- Art. 95: "Se entenderá que la orden de determinación no produce efecto
legal alguno cuando los actos de fiscalización no se iniciaren dentro de 20
días hábiles, contados desde la fecha de notificación con la orden de
determinación o si, iniciados, se suspendieren por más de 15 días
consecutivos."

`inicioFiscalizacion` es el día en que empezó la fiscalización y
`suspensionMasLarga` la suspensión más larga, en días seguidos (I-407). -/
def ordenSurteEfecto (feriados : List Fecha) (notificacionOrden inicioFiscalizacion : Fecha)
    (suspensionMasLarga : Nat) : Bool :=
  inicioFiscalizacion.noDespues (vencimientoEnDias feriados notificacionOrden 20) &&
    decide (suspensionMasLarga ≤ 15)

/-- Art. 95: "Si al momento de notificarse con la orden de determinación
faltare menos de un año para que opere la caducidad, según lo dispuesto en el
artículo precedente, la interrupción de la caducidad producida por esta orden
de determinación no podrá extenderse por más de un año contado desde la fecha
en que se produjo la interrupción".

Art. 95: "Si la orden de determinación fuere notificada al sujeto pasivo cuando
se encuentra pendiente de discurrir un lapso mayor a un año para que opere la
caducidad, el acto de determinación deberá ser notificado al contribuyente
dentro de los pertinentes plazos previstos por el artículo precedente."

Último día para notificar el acto de determinación, dada una orden que surte
efecto y que se notificó antes de que la facultad caducara. -/
def finConOrden (feriados : List Fecha) (o : ObjetoDeDeterminacion) (notificacionOrden : Fecha) :
    Fecha :=
  let fin := finDeCaducidad feriados o
  let tope := vencimientoEnAnios feriados notificacionOrden 1
  if fin.noDespues tope then tope else fin

/-- Último día para notificar la determinación, haya orden o no. Una orden
notificada cuando la facultad ya caducó no la revive. -/
def finEfectivo (feriados : List Fecha) (o : ObjetoDeDeterminacion)
    (orden : Option (Fecha × Fecha × Nat)) : Fecha :=
  match orden with
  | some (notificacion, inicio, suspension) =>
    if notificacion.noDespues (finDeCaducidad feriados o)
        && ordenSurteEfecto feriados notificacion inicio suspension then
      finConOrden feriados o notificacion
    else finDeCaducidad feriados o
  | none => finDeCaducidad feriados o

/-- La facultad de determinar ya caducó el día `hoy`. -/
def facultadCaducada (feriados : List Fecha) (o : ObjetoDeDeterminacion)
    (orden : Option (Fecha × Fecha × Nat)) (hoy : Fecha) : Bool :=
  !(hoy.noDespues (finEfectivo feriados o orden))

/-- La orden nunca acorta el plazo de caducidad. -/
theorem orden_no_acorta (fer : List Fecha) (o : ObjetoDeDeterminacion) (n : Fecha) :
    (finDeCaducidad fer o).clave ≤ (finConOrden fer o n).clave := by
  simp only [finConOrden, Fecha.noDespues]
  by_cases h : (finDeCaducidad fer o).clave ≤ (vencimientoEnAnios fer n 1).clave
  · simp [h]
  · simp [h]

/-- Si al notificarse la orden la facultad seguía viva y faltaba menos de un año,
el plazo termina un año después de la orden. -/
theorem orden_en_el_ultimo_anio (fer : List Fecha) (o : ObjetoDeDeterminacion) (n i : Fecha) (s : Nat)
    (hn : n.noDespues (finDeCaducidad fer o) = true) (hs : ordenSurteEfecto fer n i s = true)
    (h : (finDeCaducidad fer o).clave ≤ (vencimientoEnAnios fer n 1).clave) :
    finEfectivo fer o (some (n, i, s)) = vencimientoEnAnios fer n 1 := by
  simp only [finEfectivo, hn, hs, Bool.and_self, if_true]
  simp [finConOrden, Fecha.noDespues, h]

/-- Una orden notificada después de la caducidad no cambia nada. -/
theorem orden_posterior_no_revive (fer : List Fecha) (o : ObjetoDeDeterminacion) (n i : Fecha)
    (s : Nat) (h : n.noDespues (finDeCaducidad fer o) = false) :
    finEfectivo fer o (some (n, i, s)) = finDeCaducidad fer o := by
  simp [finEfectivo, h]

/-- Una orden que no surte efecto no interrumpe la caducidad. -/
theorem orden_tardia_no_interrumpe (fer : List Fecha) (o : ObjetoDeDeterminacion)
    (n i : Fecha) (s : Nat) (h : ordenSurteEfecto fer n i s = false) :
    finEfectivo fer o (some (n, i, s)) = finDeCaducidad fer o := by
  simp [finEfectivo, h]

set_option maxRecDepth 4000

/-- La declaración presentada el 11 de abril de 2022 caduca el 13 de abril de
2026. Con una orden notificada el 2 de marzo de 2026 y la fiscalización
iniciada el 9 de marzo, la administración tiene hasta el 2 de marzo de 2027. -/
example : finEfectivo [] (.declarado ⟨2022, 4, 11⟩) (some (⟨2026, 3, 2⟩, ⟨2026, 3, 9⟩, 0)) =
    ⟨2027, 3, 2⟩ := by
  decide

/-- Si la fiscalización empieza el 6 de abril, más de 20 días hábiles después de
la orden, la orden no surte efecto y la facultad caduca el 13 de abril de
2026. -/
example : facultadCaducada [] (.declarado ⟨2022, 4, 11⟩) (some (⟨2026, 3, 2⟩, ⟨2026, 4, 6⟩, 0))
    ⟨2026, 4, 14⟩ = true := by
  decide

/-- Una orden notificada con más de un año por delante no extiende el plazo. -/
example : finEfectivo [] (.declarado ⟨2022, 4, 11⟩) (some (⟨2024, 3, 4⟩, ⟨2024, 3, 5⟩, 0)) =
    ⟨2026, 4, 13⟩ := by
  decide

end LeyesEcuador.CodigoTributario
