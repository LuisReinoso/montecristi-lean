import LeyesEcuador.CodigoCivil.Plazos

/-!
# Propiedad fiduciaria (Código Civil, Arts. 749 a 776)

Autor: Daniel Sánchez

> Art. 748: "Se llama propiedad fiduciaria la que está sujeta al gravamen de pasar a otra
> persona, por el hecho de verificarse una condición."

Los montos están en centavos y se redondean hacia abajo (I-01). Los quince años del Art. 754 se
cuentan de fecha a fecha (Art. 33).

Lean prueba que la condición que se cumple más de quince años después de la delación se tiene por
fallida (Art. 754), que en los fideicomisos sucesivos solo el primero que lo adquiere tiene derecho
(Art. 759) y que el reembolso de un gasto inmaterial baja cada año hasta desaparecer a los diez
(Art. 769).
-/

namespace LeyesEcuador.CodigoCivil.Fideicomiso

open LeyesEcuador.CodigoCivil

/-! ## Arts. 749 y 750: constitución -/

/-- Sobre qué se quiere constituir. -/
inductive ObjetoDelFideicomiso where
  | totalidadDeUnaHerencia
  | cuotaDeterminadaDeUnaHerencia
  | cuerposCiertos
  | cosaIndeterminada
  deriving DecidableEq, Repr

/-- Cómo se constituye. -/
inductive Acto where
  /-- Dice si consta en instrumento público. -/
  | entreVivos (instrumentoPublico : Bool)
  | testamento
  | otro
  deriving DecidableEq, Repr

/-- Art. 749: solo "sobre la totalidad de una herencia, o sobre una cuota determinada de ella, o sobre uno o
más cuerpos ciertos." Art. 750: solo "por acto entre vivos, otorgado en instrumento público, o por acto
testamentario." Si comprende un inmueble, "deberá inscribirse en el competente registro." -/
def constitucionValida (o : ObjetoDelFideicomiso) (a : Acto) (comprendeInmueble inscrito : Bool) : Bool :=
  o != .cosaIndeterminada &&
    (match a with | .entreVivos p => p | .testamento => true | .otro => false) &&
    (!comprendeInmueble || inscrito)

example : constitucionValida .cuerposCiertos (.entreVivos true) true false = false ∧
    constitucionValida .cuotaDeterminadaDeUnaHerencia .testamento false false = true := by decide

/-! ## Arts. 753, 754, 757, 759, 760 y 761: quién adquiere y cuándo -/

/-- Art. 754: la condición "que tarde más de quince años en cumplirse, se tendrá por fallida, a menos que la
muerte del fiduciario sea el evento de que penda la restitución. Estos quince años se contarán desde la delación
de la propiedad fiduciaria." -/
def condicionFallida (delacion cumplimiento : Fecha) (pendeDeLaMuerteDelFiduciario : Bool) : Bool :=
  !pendeDeLaMuerteDelFiduciario && !actoEnPlazo (finPlazoAnios delacion 15) cumplimiento

example : condicionFallida ⟨2010, 3, 1⟩ ⟨2025, 3, 1⟩ false = false ∧
    condicionFallida ⟨2010, 3, 1⟩ ⟨2025, 3, 2⟩ false = true ∧
    condicionFallida ⟨2010, 3, 1⟩ ⟨2050, 3, 2⟩ true = false := by decide

/-- Un llamado al fideicomiso: quién es y si existe a la época de la restitución. -/
structure Llamado where
  persona : Nat
  existe : Bool
  deriving DecidableEq, Repr

/-- Art. 753: el fideicomiso supone "la condición expresa o tácita de existir el fideicomisario o su sustituto, a
la época de la restitución." Art. 757: los sustitutos pueden ser de varios grados, "sustituyéndose una persona al
fideicomisario nombrado en primer lugar, otra al primer sustituto". Art. 758: "No se reconocerán otros sustitutos
que los designados expresamente". Art. 775: el fideicomisario que muere antes no transmite "ni aún la simple
expectativa, que pasa ipso jure al sustituto o sustitutos designados". La lista va del nombrado al último
sustituto. -/
def quienRecibe (llamados : List Llamado) : Option Nat :=
  (llamados.find? (·.existe)).map (·.persona)

/-- Art. 759: constituidos de hecho fideicomisos sucesivos, "adquirido el fideicomiso por uno de los
fideicomisarios nombrados, se extinguirá para siempre la expectativa de los otros." Lo que viene después del primero
que existe no cambia nada. -/
theorem los_siguientes_no_cuentan (p : Nat) (antes despues : List Llamado)
    (h : ∀ l ∈ antes, l.existe = false) :
    quienRecibe (antes ++ ⟨p, true⟩ :: despues) = some p := by
  have : antes.find? (·.existe) = none := by
    simp only [List.find?_eq_none]
    intro l hl
    simp [h l hl]
  simp [quienRecibe, List.find?_append, this]

example : quienRecibe [⟨1, false⟩, ⟨2, true⟩, ⟨3, true⟩] = some 2 ∧ quienRecibe [⟨1, false⟩] = none := by
  decide

/-- Art. 760: los fideicomisarios que se esperan entran al goce a medida que se cumple su condición. "Pero, expirado
el plazo prefijado en el Art. 754, no se dará lugar a ningún otro fideicomisario." Nacido o cumplida la condición en
esa fecha, ¿entra? -/
def entraAlGoce (delacion cumplimiento : Fecha) : Bool :=
  actoEnPlazo (finPlazoAnios delacion 15) cumplimiento

/-- Quién goza mientras pende la condición. -/
inductive Fiduciario where
  | designado
  | constituyente
  | herederosDelConstituyente
  deriving DecidableEq, Repr

/-- Art. 761: si no se designa fiduciario o falta, "gozará fiduciariamente de la propiedad el mismo constituyente, si
viviere, o sus herederos." -/
def quienGoza (hayDesignado viveElConstituyente : Bool) : Fiduciario :=
  if hayDesignado then .designado
  else if viveElConstituyente then .constituyente else .herederosDelConstituyente

/-! ## Arts. 764, 768, 770, 771 y 773: facultades del fiduciario -/

/-- Art. 764: la propiedad fiduciaria se enajena con su gravamen; "No será, sin embargo, enajenable entre vivos, cuando
el constituyente haya prohibido la enajenación; ni transmisible por testamento o abintestato, cuando el día prefijado
para la restitución es el de la muerte del fiduciario". -/
def puedeEnajenar (prohibidaPorElConstituyente : Bool) : Bool := !prohibidaPorElConstituyente

def seTransmitePorMuerte (seRestituyeALaMuerteDelFiduciario : Bool) : Bool :=
  !seRestituyeALaMuerteDelFiduciario

/-- Art. 768: el fiduciario "No está obligado a prestar caución de conservación y restitución, sino en virtud de sentencia
de juez". Al revés que el usufructuario (Art. 789). -/
def fiduciarioDebeCaucion (sentenciaQueLaOrdena : Bool) : Bool := sentenciaQueLaOrdena

/-- Art. 770: impuestos gravámenes "sin previa autorización judicial con conocimiento de causa, y con audiencia de los que
según el Art. 774 tengan derecho para solicitar providencias conservatorias, no estará obligado el fideicomisario a
reconocerlos." -/
def fideicomisarioReconoceElGravamen (autorizacionJudicial audiencia : Bool) : Bool :=
  autorizacionJudicial && audiencia

/-- Art. 771: el fiduciario responde de los deterioros "que provengan de su hecho o culpa." Art. 773: si se le concedió
gozar "a su arbitrio, no será responsable de ningún deterioro." Lo que debe por deterioros. -/
def debePorDeterioros (deterioroCulpable : Nat) (gozaASuArbitrio : Bool) : Nat :=
  if gozaASuArbitrio then 0 else deterioroCulpable

/-- Art. 773: "Si se le concede además la libre disposición de la propiedad, el fideicomisario tendrá sólo el derecho de
reclamar lo que exista al tiempo de la restitución." -/
def reclamaElFideicomisario (valorRecibido existente : Nat) (libreDisposicion : Bool) : Nat :=
  if libreDisposicion then min valorRecibido existente else valorRecibido

/-! ## Arts. 769 y 772: expensas y mejoras -/

/-- Gasto extraordinario de conservación. -/
inductive Expensa where
  /-- Diques, puentes, paredes: costo y lo que vale la obra al tiempo de la restitución. -/
  | obraMaterial (costoPrudente valorAlRestituir : Nat)
  /-- Pago de una hipoteca o costas de un pleito: costo y años completos transcurridos. -/
  | inmaterial (costoPrudente anios : Nat)
  deriving DecidableEq, Repr

/-- Art. 769: las expensas se reembolsan "reducidas a lo que con mediana inteligencia y cuidado debieron costar". Por las
obras materiales, "sino lo que valgan al tiempo de la restitución"; por las inmateriales se rebaja "una décima parte por
cada año de los que desde entonces hubieren transcurrido hasta el día de la restitución; y si hubieren transcurrido más
de diez, nada se deberá por esta causa." La obra que ganó valor se reembolsa hasta su costo (I-1532). -/
def reembolso : Expensa → Nat
  | .obraMaterial c v => min c v
  | .inmaterial c a => c * (10 - a) / 10

theorem a_los_diez_anios_nada (c a : Nat) (h : 10 ≤ a) : reembolso (.inmaterial c a) = 0 := by
  have : 10 - a = 0 := by omega
  simp [reembolso, this]

theorem cada_anio_baja (c a : Nat) :
    reembolso (.inmaterial c (a + 1)) ≤ reembolso (.inmaterial c a) := by
  simp only [reembolso]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

/-- Pagó US$ 20.000 de hipoteca y restituye tres años después: se le deben US$ 14.000. -/
example : reembolso (.inmaterial (usd 20000) 3) = usd 14000 := by decide

/-- Art. 772: el fiduciario no reclama las mejoras no necesarias, "pero podrá oponer en compensación el aumento de valor que
las mejoras hayan producido en las especies, hasta concurrencia de la indemnización que debiere." Lo que sigue debiendo. -/
def debeTrasCompensar (indemnizacion aumentoDeValor : Nat) : Nat := indemnizacion - aumentoDeValor

/-- El aumento de valor puede borrar su deuda, nunca darle un crédito. -/
example : debeTrasCompensar (usd 100) (usd 60) = usd 40 ∧ debeTrasCompensar (usd 100) (usd 300) = 0 := by
  decide

/-! ## Arts. 774 y 776: providencias conservatorias y extinción -/

/-- Quien pide providencias conservatorias. -/
inductive Solicitante where
  | fideicomisario
  /-- Del fideicomisario que todavía no existe y se espera. -/
  | ascendienteDelQueSeEspera
  | personeroDeLaEntidadInteresada
  | tercero
  deriving DecidableEq, Repr

/-- Art. 774: el fideicomisario puede "solicitar las providencias conservatorias que le convengan, si la propiedad pareciere
peligrar o deteriorarse en manos del fiduciario. Tendrán el mismo derecho los ascendientes del fideicomisario que todavía no
existe" y los personeros de las corporaciones, fundaciones y establecimientos de caridad. -/
def puedePedirProvidencias (s : Solicitante) (pareceEnPeligro : Bool) : Bool :=
  s != .tercero && pareceEnPeligro

/-- Art. 776: causas de extinción del fideicomiso. -/
inductive Extincion where
  | restitucion
  | resolucionDelDerechoDelAutor
  /-- Dice si la destrucción fue completa (Art. 821). -/
  | destruccionDeLaCosa (completa : Bool)
  /-- Dice si hay sustitutos, cuyos derechos quedan a salvo. -/
  | renunciaDelFideicomisario (haySustituto : Bool)
  | faltaDeLaCondicion
  /-- Dice si era el único fideicomisario y el único fiduciario. -/
  | confusion (unicos : Bool)
  deriving DecidableEq, Repr

/-- Art. 776: se extingue "Por la renuncia del fideicomisario antes del día de la restitución; sin perjuicio de los derechos
de los sustitutos", "Por faltar la condición, o no haberse cumplido en tiempo hábil", "Por confundirse la calidad de único
fideicomisario con la de único fiduciario" y por las otras causas. -/
def seExtingue : Extincion → Bool
  | .restitucion | .resolucionDelDerechoDelAutor | .faltaDeLaCondicion => true
  | .destruccionDeLaCosa c => c
  | .renunciaDelFideicomisario haySustituto => !haySustituto
  | .confusion u => u

end LeyesEcuador.CodigoCivil.Fideicomiso
