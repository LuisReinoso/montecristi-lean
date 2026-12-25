import LeyesEcuador.Acuerdos.SalarioBasico
import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.RecursosHidricos.AguaAutorizaciones
import LeyesEcuador.RecursosHidricos.AguaAprovechamientos

/-!
# Infracciones y multas (Ley Orgánica de Recursos Hídricos, Arts. 149 a 152 y 160 a 163)

Autor: Daniel Sánchez

Las dieciocho infracciones y su clase, los rangos de las multas en salarios básicos, la reincidencia, la
concurrencia y el recargo cuando la Autoridad remedia por cuenta del infractor.

Las multas se dan como rangos en centavos: la cifra dentro del rango la decide la autoridad. El
porcentaje se redondea hacia abajo al centavo (I-01).

Fuente: Ley Orgánica de Recursos Hídricos, Usos y Aprovechamiento del Agua, R.O.-2S. 305,
6-VIII-2014, copia de Ediciones Legales (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.RecursosHidricos

open COGEP (Fecha ultimoDiaDelPlazo)

/-! ## Arts. 150 y 151: clases de infracciones -/

/-- Art. 150: las infracciones "se clasifican en leves, graves y muy graves". -/
inductive Clase where
  | leve
  | grave
  | muyGrave
  deriving DecidableEq, Repr

/-- Las infracciones del Art. 151, en su orden. -/
inductive Infraccion where
  | anegarTerrenos
  | obstaculosEnCanales
  | modificarEntornoDeFuentes
  | impedirDerechoPropio
  | noPagarLaTarifaAnual
  | obrasSinAutorizacion
  | alterarElDominioHidrico
  | modificarSueloProtegido
  | captarSinAutorizacion
  | incumplirNormasDeUso
  | modificarRiberas
  | obstruirElFlujo
  | incumplirSeguridadHidrica
  | verterSinTratamiento
  | acumularResiduos
  | romperConducciones
  | venderLaAutorizacion
  | encubrirPrivatizacion
  deriving DecidableEq, Repr

/-- Art. 151. Leves: "Provocar el anegamiento de terrenos de terceros y caminos públicos" y "Poner
obstáculos en el fondo de los canales". Graves: "Modificar sin autorización, el entorno de las fuentes de
agua", impedir desde fuera de la comunidad "la aplicación de derecho propio en materia de acceso y
distribución de agua" y "No pagar anualmente la tarifa volumétrica que establezca la autoridad". Las
otras trece son muy graves, entre ellas "Acceder y captar individual o colectivamente, sin autorización
legal, agua para cualquier uso o aprovechamiento", "Verter aguas contaminadas sin tratamiento" y "Vender
o transferir la titularidad de las autorizaciones para el uso y aprovechamiento del agua". -/
def clase : Infraccion → Clase
  | .anegarTerrenos | .obstaculosEnCanales => .leve
  | .modificarEntornoDeFuentes | .impedirDerechoPropio | .noPagarLaTarifaAnual => .grave
  | _ => .muyGrave

/-- Infracción que comete quien traspasa por un medio que la ley no admite. -/
def infraccionPorTraspaso : Traspaso → Option Infraccion
  | .cesionDeLaAutorizacion => some .venderLaAutorizacion
  | _ => none

/-- Los Arts. 96 y 151 encajan: ceder la autorización no la transfiere y además es una infracción muy
grave. -/
theorem vender_no_transfiere_y_es_muy_grave (mantiene : Bool) :
    conservaLaAutorizacion mantiene .cesionDeLaAutorizacion = false ∧
      (infraccionPorTraspaso .cesionDeLaAutorizacion).map clase = some .muyGrave := ⟨rfl, rfl⟩

/-! ## Art. 162: multas -/

/-- Mínimo y máximo de la multa, en salarios básicos unificados. Art. 162: leves, "una multa de entre uno
a diez salarios básicos unificados"; graves, "una multa de entre once a cincuenta salarios básicos
unificados"; muy graves, "una multa de entre cincuenta y uno a ciento cincuenta salarios básicos
unificados del trabajador en general". -/
def rangoEnSalarios : Clase → Nat × Nat
  | .leve => (1, 10)
  | .grave => (11, 50)
  | .muyGrave => (51, 150)

/-- La multa cabe en el rango de su clase. `salario` es el básico unificado vigente. -/
def multaValida (salario : Nat) (c : Clase) (multa : Nat) : Bool :=
  decide ((rangoEnSalarios c).1 * salario ≤ multa) && decide (multa ≤ (rangoEnSalarios c).2 * salario)

/-- Ninguna multa sirve para dos clases: el rango dice de qué clase es. -/
theorem la_multa_dice_la_clase (salario multa : Nat) (hs : 0 < salario) (c d : Clase)
    (hc : multaValida salario c multa = true) (hd : multaValida salario d multa = true) : c = d := by
  simp only [multaValida, Bool.and_eq_true, decide_eq_true_eq] at hc hd
  cases c <;> cases d <;> simp only [rangoEnSalarios] at hc hd <;> first | rfl | omega

/-- Los rangos dejan huecos: entre diez y once salarios, y entre cincuenta y cincuenta y uno, no hay multa
válida de ninguna clase (I-2922). -/
theorem huecos_entre_rangos (salario multa : Nat)
    (h : (10 * salario < multa ∧ multa < 11 * salario) ∨
      (50 * salario < multa ∧ multa < 51 * salario)) (c : Clase) :
    multaValida salario c multa = false := by
  cases h' : multaValida salario c multa with
  | false => rfl
  | true =>
    simp only [multaValida, Bool.and_eq_true, decide_eq_true_eq] at h'
    cases c <;> simp only [rangoEnSalarios] at h' <;> omega

/-- Rango en centavos con el salario básico de un año. -/
def rangoEnCentavos (anio : Nat) (c : Clase) : Option (Nat × Nat) :=
  (Acuerdos.salarioBasico anio).map fun s =>
    ((rangoEnSalarios c).1 * s, (rangoEnSalarios c).2 * s)

/-- En 2026, con un salario de 482 dólares, no pagar la tarifa cuesta entre 5 302 y 24 100 dólares, y
captar agua sin autorización, entre 24 582 y 72 300. -/
example : rangoEnCentavos 2026 (clase .noPagarLaTarifaAnual) = some (usd 5302, usd 24100) ∧
    rangoEnCentavos 2026 (clase .captarSinAutorizacion) = some (usd 24582, usd 72300) ∧
    rangoEnCentavos 2026 .leve = some (usd 482, usd 4820) := by decide

/-! ## Art. 160: tipos de sanción y concurrencia -/

/-- Art. 160: multa, "Suspensión de la autorización de uso y aprovechamiento productivo del agua" y
"Cancelación de la autorización de uso y aprovechamiento productivo del agua". La ley no dice qué clase
de infracción lleva suspensión o cancelación: solo la multa tiene escala (I-2923). -/
inductive Sancion where
  | multa (centavos : Nat)
  | suspension
  | cancelacion
  deriving DecidableEq, Repr

/-- Gravedad de cada clase. -/
def gravedad : Clase → Nat
  | .leve => 1
  | .grave => 2
  | .muyGrave => 3

/-- La más grave de dos clases. -/
def masGrave (a b : Clase) : Clase := if gravedad a ≤ gravedad b then b else a

/-- Art. 160: "En caso de concurrencia de infracciones, se aplicará la sanción correspondiente a la más
grave de las cometidas". Clase con la que se sanciona a quien cometió `primera` y las `demas`. -/
def claseAplicable (primera : Infraccion) (demas : List Infraccion) : Clase :=
  demas.foldl (fun c i => masGrave c (clase i)) (clase primera)

theorem gravedad_masGrave (a b : Clase) : gravedad (masGrave a b) = max (gravedad a) (gravedad b) := by
  cases a <;> cases b <;> decide

/-- Agregar infracciones nunca baja la clase con la que se sanciona. -/
theorem concurrir_no_rebaja (primera : Infraccion) (demas : List Infraccion) :
    gravedad (clase primera) ≤ gravedad (claseAplicable primera demas) := by
  unfold claseAplicable
  generalize clase primera = c
  induction demas generalizing c with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    have h := ih (masGrave c (clase i))
    rw [gravedad_masGrave] at h
    simp only [List.foldl_cons]
    omega

/-- Las multas no se suman: anegar un terreno y no pagar la tarifa se sanciona una vez, como infracción
grave, con un máximo de cincuenta salarios y no de sesenta. -/
example : claseAplicable .anegarTerrenos [.noPagarLaTarifaAnual] = .grave ∧
    (rangoEnSalarios (claseAplicable .anegarTerrenos [.noPagarLaTarifaAnual])).2 = 50 := by decide

/-! ## Art. 149: quién sanciona y cuándo -/

/-- Art. 149: la Autoridad y la Agencia sancionan "siempre que el acto no constituya delito o
contravención". Si la infracción la determina la autoridad ambiental o la de salud, "se requerirá su
resolución en firme, en el procedimiento administrativo común, antes de dictar la sanción". -/
def puedeSancionar (esDelitoOContravencion laDeterminaOtraAutoridad resolucionEnFirme : Bool) : Bool :=
  !esDelitoOContravencion && (!laDeterminaOtraAutoridad || resolucionEnFirme)

/-! ## Art. 152: reincidencia -/

/-- Una infracción cometida en una fecha. -/
structure Falta where
  infractor : Nat
  infraccion : Infraccion
  fecha : Fecha
  deriving DecidableEq, Repr

/-- Art. 152: "la reiteración en la comisión de una infracción de la misma clase, por una misma persona en
un periodo de un año contado a partir del cometimiento de la primera". La clase es la del Art. 150: no
hace falta repetir el mismo numeral (I-2924). Agrava la sanción, pero la ley no dice cuánto. -/
def hayReincidencia (primera segunda : Falta) : Bool :=
  primera.infractor == segunda.infractor && clase primera.infraccion == clase segunda.infraccion &&
    primera.fecha.noDespuesDe segunda.fecha &&
    segunda.fecha.noDespuesDe (ultimoDiaDelPlazo primera.fecha 12)

/-- El año se cuenta desde que se cometió la primera, no desde que se sancionó. Dos infracciones muy graves
distintas cuentan; una leve y una muy grave, no. -/
example :
    hayReincidencia ⟨1, .captarSinAutorizacion, ⟨2026, 1, 10⟩⟩ ⟨1, .obstruirElFlujo, ⟨2027, 1, 10⟩⟩
      = true ∧
    hayReincidencia ⟨1, .captarSinAutorizacion, ⟨2026, 1, 10⟩⟩ ⟨1, .obstruirElFlujo, ⟨2027, 1, 11⟩⟩
      = false ∧
    hayReincidencia ⟨1, .anegarTerrenos, ⟨2026, 1, 10⟩⟩ ⟨1, .obstruirElFlujo, ⟨2026, 2, 10⟩⟩
      = false := by decide

/-! ## Arts. 161 y 163: remediación y responsabilidad -/

/-- Art. 161: si el infractor no remedia, la Autoridad lo hace y le cobra "el valor total asumido con un
recargo de hasta el 20% sin perjuicio de las acciones que por daños y perjuicios haya lugar". -/
def cobroPorRemediacionValido (costo cobro : Nat) : Bool :=
  decide (costo ≤ cobro) && decide (cobro ≤ costo + porcentaje 20 costo)

/-- Remediar cuesta 10 000 dólares: la Autoridad cobra hasta 12 000. -/
example : cobroPorRemediacionValido (usd 10000) (usd 12000) = true ∧
    cobroPorRemediacionValido (usd 10000) (usd 12000 + 1) = false := by decide

/-- Art. 163: "La inactividad o caducidad de una autorización de uso y aprovechamiento productivo del agua,
no exime al titular de las responsabilidades que se deriven de la afectación del dominio hídrico
público". El estado de la autorización no entra en el resultado. -/
def responde (afectoElDominioHidrico _autorizacionActiva : Bool) : Bool := afectoElDominioHidrico

end LeyesEcuador.RecursosHidricos
