import LeyesEcuador.Basico

/-!
# Contratos de adhesión (Ley Orgánica de Defensa del Consumidor, Arts. 41 a 44)

Autor: Daniel Sánchez

El tamaño mínimo de la letra, los términos para entregar el texto del
contrato, el aviso de la renovación automática y el canal para terminarlo
(Art. 41, sustituido en 2022), el idioma y las cláusulas agregadas (Art. 42),
las cláusulas nulas (Art. 43) y la terminación anticipada sin multas
(Art. 44).

Los términos se cuentan en días hábiles y llegan ya contados (I-1305). Que el
texto sea "claro y comprensible" o que una letra sea "significativamente más
pequeña" no se calcula.
-/

namespace LeyesEcuador.DefensaConsumidor

/-! ## Art. 41: forma, entrega del texto y renovación -/

/-- Art. 41: "El contrato de adhesión deberá estar redactado con caracteres
legibles, no menores a un tamaño de fuente de diez puntos". -/
def fuenteLegible (puntos : Nat) : Bool := decide (10 ≤ puntos)

/-- Art. 41: "Los proveedores o prestadores del bien o servicio, en el término
de tres (3) días, deberán remitir al usuario o cliente por escrito o a través
de cualquier sistema de transmisión o registro digital o electrónico
reconocido por la legislación, un texto fidedigno de lo pactado". -/
def textoFidedignoATiempo (diasHabilesDesdeElContrato : Nat) : Bool :=
  decide (diasHabilesDesdeElContrato ≤ 3)

/-- Art. 41: si no se remite el texto, "caso contrario se podrá dar por
terminado unilateralmente por parte del consumidor o usuario". `diasHabiles` son los
transcurridos desde el contrato hasta que se remitió el texto o, si no se ha remitido, hasta
hoy: dentro de los tres días todavía no hay incumplimiento. -/
def consumidorPuedeTerminarPorFaltaDeTexto (diasHabiles : Nat) : Bool :=
  !textoFidedignoATiempo diasHabiles

/-- Art. 41: el proveedor que ofrece un servicio a distancia tiene "la
obligación de entregar mediante correo electrónico a quienes lo tengan o
personalmente al consumidor o usuario el contrato para su firma dentro del
término de cinco (5) días siguientes a la comunicación comercial a
distancia." -/
def contratoADistanciaATiempo (diasHabilesDesdeLaComunicacion : Nat) : Bool :=
  decide (diasHabilesDesdeLaComunicacion ≤ 5)

/-- Art. 41: "Cuando un contrato tenga renovación automática, será notificada
con quince (15) días de anticipación a los medios de contacto registrados por
el consumidor." -/
def avisoDeRenovacionATiempo (diasAntesDeLaRenovacion : Nat) : Bool :=
  decide (15 ≤ diasAntesDeLaRenovacion)

/-- Una letra de nueve puntos no cumple. -/
example : fuenteLegible 9 = false := by decide

/-- Un texto remitido el cuarto día hábil permite al consumidor terminar el
contrato; remitido el tercero, no. -/
example : consumidorPuedeTerminarPorFaltaDeTexto 4 = true := by decide

example : consumidorPuedeTerminarPorFaltaDeTexto 3 = false := by decide

example : consumidorPuedeTerminarPorFaltaDeTexto 0 = false := by decide

/-- Un aviso de renovación con catorce días no basta. -/
example : avisoDeRenovacionATiempo 14 = false := by decide

/-! ## Art. 41: canal para terminar el contrato -/

/-- Por dónde se adquiere o se termina un contrato. -/
inductive Canal where
  | presencial
  | telefonico
  | web
  | correoElectronico
  | aplicacionMovil
  | intermediario
  deriving DecidableEq, Repr

/-- Art. 41: "No se podrá obligar al consumidor a dar por terminado un
contrato de manera presencial, o por un canal, proveedor o intermediario,
modalidad y requisitos distintos a los utilizados al momento de adquirir el
bien o servicio." Lectura que se aplica: nunca se puede exigir la terminación
presencial, y el canal exigido debe ser el de la adquisición (I-1306). -/
def canalExigibleParaTerminar (exigido deAdquisicion : Canal) : Bool :=
  exigido != .presencial && exigido == deAdquisicion

/-- Otra lectura del mismo inciso: lo presencial solo se prohíbe cuando es
distinto del canal de adquisición. -/
def canalExigiblePorIgualdad (exigido deAdquisicion : Canal) : Bool :=
  exigido == deAdquisicion

/-- Las dos lecturas coinciden siempre que el contrato no se haya adquirido de
manera presencial. Solo difieren para lo comprado en persona (I-1306). -/
theorem lecturas_coinciden (e a : Canal) (h : a ≠ .presencial) :
    canalExigibleParaTerminar e a = canalExigiblePorIgualdad e a := by
  cases e <;> cases a <;> simp_all [canalExigibleParaTerminar, canalExigiblePorIgualdad]

/-- Lo contratado por la web no puede exigir que se termine por teléfono. -/
example : canalExigibleParaTerminar .telefonico .web = false := by decide

/-! ## Art. 42: idioma y cláusulas agregadas -/

/-- Art. 42: los contratos de adhesión "deberán estar escritos en idioma
castellano, salvo aquellas palabras de otro idioma que el uso haya
incorporado al léxico." Y: "Las cláusulas que no cumplan con dichos
requisitos, no producirán efecto alguno respecto del consumidor." -/
def clausulaSurteEfectoPorIdioma (enCastellano soloPalabrasIncorporadasAlLexico : Bool) : Bool :=
  enCastellano || soloPalabrasIncorporadasAlLexico

/-- La cláusula que rige cuando una agregada contradice la del formulario. -/
inductive ClausulaQueRige where
  | agregada
  | delFormulario
  deriving DecidableEq, Repr

/-- Art. 42: "en los contratos impresos o formularios prevalecerán las
cláusulas que se agreguen, por sobre las del formulario, siempre que el
consumidor lo apruebe por escrito." -/
def clausulaQueRige (aprobadaPorEscritoPorElConsumidor : Bool) : ClausulaQueRige :=
  if aprobadaPorEscritoPorElConsumidor then .agregada else .delFormulario

/-! ## Art. 43: cláusulas prohibidas -/

/-- Las estipulaciones de un contrato de adhesión, según los numerales del
Art. 43. Los numerales 4, 6 y 8 tienen excepción. -/
inductive Clausula where
  /-- Numeral 1: eximir o limitar la responsabilidad por vicios. -/
  | limitaResponsabilidadPorVicios
  /-- Numeral 2: renuncia a derechos de esta ley. -/
  | renunciaADerechos
  /-- Numeral 3: invertir la carga de la prueba. -/
  | invierteCargaDeLaPrueba
  /-- Numeral 4: arbitraje o mediación obligatorios. -/
  | arbitrajeOMediacionObligatorios (consentimientoExpresoDelConsumidor : Bool)
  /-- Numeral 5: variación unilateral del precio o de una condición. -/
  | variacionUnilateral
  /-- Numeral 6: resolución, suspensión o revocación unilateral. -/
  | resolucionUnilateral (condicionadaAIncumplimientoDelConsumidor : Bool)
  /-- Numeral 7: espacios en blanco o texto ilegible. -/
  | espaciosEnBlancoOIlegible
  /-- Numeral 8: renuncia a derechos procesales. -/
  | renunciaADerechosProcesales (casoEspecialDeOtraLey : Bool)
  /-- Numeral 9: otra que cause indefensión o sea contraria al orden público. -/
  | causaIndefension
  /-- Cualquier otra estipulación. -/
  | otra
  deriving DecidableEq, Repr

/-- Art. 43: "Son nulas de pleno derecho y no producirán efecto alguno las
cláusulas o estipulaciones contractuales que:" Numeral 4: "Impongan la
utilización obligatoria de un arbitraje o mediación, salvo que el consumidor
manifieste de manera expresa su consentimiento;" Numeral 6: "Autoricen
exclusivamente al proveedor a resolver unilateralmente el contrato, suspender
su ejecución o revocar cualquier derecho del consumidor nacido del contrato,
excepto cuando tal resolución o modificación esté condicionada al
incumplimiento imputable al consumidor;" Numeral 8: la renuncia a los derechos
procesales, "sin perjuicio de los casos especiales previstos en el Código de
Procedimiento Civil, Código de Comercio, Ley de Arbitraje y Mediación y demás leyes
conexas". -/
def clausulaNula : Clausula → Bool
  | .arbitrajeOMediacionObligatorios consiente => !consiente
  | .resolucionUnilateral condicionada => !condicionada
  | .renunciaADerechosProcesales especial => !especial
  | .otra => false
  | _ => true

/-- El arbitraje que el consumidor acepta expresamente es válido. -/
example : clausulaNula (.arbitrajeOMediacionObligatorios true) = false := by decide

/-- Numeral 5: "Permitan al proveedor la variación unilateral del precio o de
cualquier condición del contrato;" Esta cláusula es nula siempre. -/
example : clausulaNula .variacionUnilateral = true := by decide

/-- Lo que rige de un contrato: las cláusulas que no son nulas. -/
def clausulasVigentes (contrato : List Clausula) : List Clausula :=
  contrato.filter (fun c => !clausulaNula c)

/-- Ninguna cláusula nula queda en el contrato vigente. -/
theorem vigentes_no_nulas (contrato : List Clausula) {c : Clausula}
    (h : c ∈ clausulasVigentes contrato) : clausulaNula c = false := by
  simp [clausulasVigentes] at h
  simpa using h.2

/-! ## Art. 44: terminación anticipada -/

/-- Art. 44: en servicios como telefonía celular, medicina prepagada o
televisión pagada, "el consumidor podrá dar por terminado unilateralmente el
contrato en cualquier tiempo, previa notificación por escrito con al menos
quince días de anticipación a la finalización del período en curso." -/
def terminacionAnticipadaValida (notificadaPorEscrito : Bool) (diasAntesDelFinDelPeriodo : Nat) :
    Bool :=
  notificadaPorEscrito && decide (15 ≤ diasAntesDelFinDelPeriodo)

/-- Art. 44: "el consumidor mantendrá la obligación de cancelar los saldos
pendientes únicamente por servicios efectivamente prestados hasta la fecha de
terminación unilateral del contrato, así como los valores adeudados por la
adquisición de los bienes necesarios para la prestación del servicio, de ser
el caso." La multa pactada por terminar antes no cuenta: el contrato "no se
podrá incluir cláusulas ni disposición alguna que impongan al consumidor
multas, sanciones o recargos de ninguna naturaleza, atribuida a la
terminación anticipada de dicho contrato". -/
def montoExigibleAlTerminar (serviciosPrestadosImpagos bienesAdeudados
    _multaPactadaPorTerminar : Centavos) : Centavos :=
  serviciosPrestadosImpagos + bienesAdeudados

/-- La multa por terminación anticipada no cambia lo que se debe. -/
theorem multa_por_terminar_sin_efecto (s b m : Centavos) :
    montoExigibleAlTerminar s b m = montoExigibleAlTerminar s b 0 := rfl

/-- Con US$ 20 de servicio prestado, US$ 150 del equipo y una multa pactada de
US$ 100, el consumidor debe US$ 170. -/
example : montoExigibleAlTerminar (usd 20) (usd 150) (usd 100) = usd 170 := by decide

/-- Catorce días de anticipación no bastan. -/
example : terminacionAnticipadaValida true 14 = false := by decide

end LeyesEcuador.DefensaConsumidor
