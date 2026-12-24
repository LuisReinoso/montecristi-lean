import LeyesEcuador.CodigoTributario.Reclamos

/-!
# Artículos sustituidos en 2026: vigencia, plazo para resolver reclamos y excepciones a la coactiva (Código Tributario, Arts. 11, 132 y 214)

Autor: Daniel Sánchez

La Ley Orgánica Reformatoria al Código Tributario (R.O.-9S. 392, 19-X-2026) sustituyó los Arts.
11, 132 y 214. El consolidado de Lexis es anterior; el texto nuevo se cita de
`data/reformas/codigo-tributario.txt` (ver `docs/fuentes.md`).

- Art. 11: la ley rige desde el día siguiente a su publicación; si el tributo se liquida por
  períodos anuales, desde el primer día del año siguiente, y si se liquida por períodos menores,
  desde el primer día del mes siguiente.
- Art. 132: la resolución del reclamo se emite y notifica en un plazo máximo de 120 días hábiles.
  El plazo se suspende si la administración pide aclaraciones o documentos (el pedido va dentro de
  sesenta días, la suspensión no pasa de noventa días y cabe una sola vez) o mientras dura una
  determinación complementaria. Las reclamaciones aduaneras se resuelven en 30 días hábiles.
- Art. 214: las excepciones a la coactiva se proponen, a elección del coactivado, ante el
  juzgador o ante el ejecutor, dentro de veinte días.
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Art. 11: vigencia -/

/-- Períodos de liquidación de un tributo. -/
inductive PeriodoDeLiquidacion where
  | anual
  | menor
  deriving DecidableEq, Repr

/-- Art. 11: "las normas que se refieran a tributos cuya determinación o liquidación deban
realizarse por períodos anuales" "se aplicarán desde el primer día del siguiente año calendario, y,
desde el primer día del mes siguiente, cuando se trate de períodos menores."

Primer día en que se aplica una norma publicada el día `publicacion`. -/
def inicioDeAplicacion (publicacion : Fecha) : PeriodoDeLiquidacion → Fecha
  | .anual => ⟨publicacion.anio + 1, 1, 1⟩
  | .menor =>
    if publicacion.mes = 12 then ⟨publicacion.anio + 1, 1, 1⟩
    else ⟨publicacion.anio, publicacion.mes + 1, 1⟩

/-- Una norma de un tributo anual nunca se aplica antes que la de un tributo de período menor
publicada el mismo día. -/
theorem anual_no_antes_que_menor (f : Fecha) (h : f.mes ≤ 12) :
    (inicioDeAplicacion f .menor).noDespues (inicioDeAplicacion f .anual) = true := by
  simp only [inicioDeAplicacion, Fecha.noDespues, Fecha.clave]
  split <;> simp <;> omega

/-- La reforma se publicó el 19 de octubre de 2026: para el impuesto a la renta, que es anual, se
aplica desde el 1 de enero de 2027; para el IVA mensual, desde el 1 de noviembre de 2026. -/
example : inicioDeAplicacion ⟨2026, 10, 19⟩ .anual = ⟨2027, 1, 1⟩ ∧
    inicioDeAplicacion ⟨2026, 10, 19⟩ .menor = ⟨2026, 11, 1⟩ := by decide

/-- Una norma publicada en diciembre para un tributo mensual se aplica desde enero. -/
example : inicioDeAplicacion ⟨2026, 12, 5⟩ .menor = ⟨2027, 1, 1⟩ := by decide

/-! ## Art. 132: plazo para resolver reclamos -/

/-- Art. 132: "La Administración Tributaria deberá emitir y notificar la resolución correspondiente en
un plazo máximo de ciento veinte (120) días hábiles, contados desde el día hábil siguiente al de la
presentación del reclamo." Es el plazo del Art. 104 para la aceptación tácita. -/
def diasParaResolverReclamo : Nat := 120

/-- Art. 132, numeral 3: "Las reclamaciones aduaneras, en las que la resolución se expedirá en
treinta (30) días hábiles por el Gerente Distrital de Aduana respectivo." -/
def diasParaResolverReclamoAduanero : Nat := 30

/-- Art. 132, numeral 1: la administración "deberá formular el requerimiento en un plazo máximo de
sesenta (60) días contados desde la presentación del reclamo." "En ningún caso el plazo podrá
suspenderse por más de noventa (90) días contados desde la presentación del reclamo. Tampoco será
admisible la suspensión del plazo por esta causa más de una vez". `pedido` y `finDeLaSuspension` son los días contados
desde la presentación. -/
def suspensionPorPedidoValida (suspensionesPrevias pedido finDeLaSuspension : Nat) : Bool :=
  decide (suspensionesPrevias = 0) && decide (pedido ≤ 60) && decide (pedido ≤ finDeLaSuspension) &&
    decide (finDeLaSuspension ≤ 90)

/-- Días suspendidos por un pedido válido: nunca más de noventa. -/
theorem suspension_hasta_noventa {s p f : Nat} (h : suspensionPorPedidoValida s p f = true) :
    f - p ≤ 90 := by
  simp only [suspensionPorPedidoValida, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

example : suspensionPorPedidoValida 0 45 90 = true ∧ suspensionPorPedidoValida 0 61 80 = false ∧
    suspensionPorPedidoValida 1 10 20 = false := by decide

set_option maxRecDepth 8000 in
/-- Reclamo presentado el lunes 2 de noviembre de 2026, sin feriados: sin resolución, el 1 de junio
de 2027 ya hay aceptación tácita (Art. 104) y el 1 de abril de 2027 todavía no. -/
example : aceptacionTacita [] ⟨2026, 11, 2⟩ diasParaResolverReclamo none ⟨2027, 6, 1⟩ = true ∧
    aceptacionTacita [] ⟨2026, 11, 2⟩ diasParaResolverReclamo none ⟨2027, 4, 1⟩ = false := by
  decide

/-- La aduana tiene menos tiempo que la administración tributaria interna. -/
theorem aduana_resuelve_antes : diasParaResolverReclamoAduanero < diasParaResolverReclamo := by
  decide

/-! ## Art. 214: excepciones a la coactiva -/

/-- Art. 214: la demanda de excepciones "se interpondrá, a elección del coactivado, ante la o el
juzgador competente, o ante el ejecutor, dentro de veinte (20) días, contados desde el día hábil
siguiente al de la notificación del auto de pago." -/
def diasParaExcepcionar : Nat := 20

/-- Las excepciones presentadas el día `presentacion` son oportunas. -/
def excepcionesOportunas (feriados : List Fecha) (notificacion presentacion : Fecha) : Bool :=
  presentacion.noDespues (vencimientoEnDias feriados notificacion diasParaExcepcionar)

set_option maxRecDepth 4000 in
/-- Auto de pago notificado el lunes 2 de noviembre de 2026, sin feriados: el lunes 30 de
noviembre es el vigésimo día hábil y el martes 1 de diciembre ya no está a tiempo. -/
example : excepcionesOportunas [] ⟨2026, 11, 2⟩ ⟨2026, 11, 30⟩ = true ∧
    excepcionesOportunas [] ⟨2026, 11, 2⟩ ⟨2026, 12, 1⟩ = false := by decide

/-- Excepcionar a la coactiva toma el mismo número de días que reclamar en vía administrativa
(Art. 115). -/
theorem excepcionar_como_reclamar : diasParaExcepcionar = diasParaReclamar := rfl

end LeyesEcuador.CodigoTributario
