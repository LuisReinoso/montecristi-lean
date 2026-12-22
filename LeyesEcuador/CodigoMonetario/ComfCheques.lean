import LeyesEcuador.Basico
import LeyesEcuador.CodigoTributario.PlazosTributarios
import LeyesEcuador.CodigoMonetario.ComfSanciones

/-!
# Cheques: forma, endoso, presentación y pago (Código Orgánico Monetario y Financiero, Arts. 479 a 503, 515, 517 y 520)

Autor: Daniel Sánchez

Los seis requisitos del cheque, quién responde por su pago, los tres endosos,
los plazos de presentación de veinte y noventa días con su prórroga al primer
día hábil, los trece meses en que el girado todavía puede pagar, la obligación
de pagar o protestar, la revocatoria, el pago parcial y las multas.

Las fechas y los días hábiles usan las funciones de
`CodigoTributario/PlazosTributarios.lean`: `diaSiguiente`, `sumarMeses` (la
regla del Art. 33 del Código Civil) y `prorrogar`. Los feriados llegan como
dato. Las acciones por falta de pago están en `ComfChequesAcciones.lean`.
-/

namespace LeyesEcuador.CodigoMonetario

open CodigoTributario (Fecha diaSiguiente sumarMeses prorrogar limiteDeProrroga)

/-! ## Arts. 479 y 480: contenido del cheque -/

/-- Art. 479: "El cheque deberá contener" seis menciones, numerales 1 a 6. -/
structure MencionesCheque where
  /-- Numeral 1: la denominación de cheque en el texto. -/
  denominacion : Bool
  /-- Numeral 2: el mandato puro y simple de pagar una suma determinada. -/
  mandatoPuroYSimple : Bool
  /-- Numeral 3: el nombre del girado. -/
  girado : Bool
  /-- Numeral 4: la fecha de pago. -/
  fechaDePago : Bool
  /-- Numeral 5: el lugar de la emisión. -/
  lugarDeEmision : Bool
  /-- Numeral 6: la firma del girador. -/
  firmaDelGirador : Bool
  deriving Repr, DecidableEq

/-- Art. 479: "El cheque en el que falte alguno de los requisitos indicados no
tendrá validez como cheque." -/
def chequeValido (m : MencionesCheque) : Bool :=
  m.denominacion && m.mandatoPuroYSimple && m.girado && m.fechaDePago && m.lugarDeEmision &&
    m.firmaDelGirador

/-- Solo hay una combinación válida: las seis menciones. -/
theorem cheque_valido_iff (m : MencionesCheque) :
    chequeValido m = true ↔ m = ⟨true, true, true, true, true, true⟩ := by
  rcases m with ⟨a, b, c, d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [chequeValido]

/-- Art. 480: "El importe del cheque no genera intereses, por tanto toda
estipulación sobre intereses se reputa inexistente." Lo que el girado paga,
cualquiera que sea la tasa escrita en el cheque. -/
def importeAPagar (importe _tasaEstipuladaPb : Nat) : Nat := importe

theorem estipulacion_de_intereses_inexistente (importe t t' : Nat) :
    importeAPagar importe t = importeAPagar importe t' := rfl

/-! ## Arts. 481 a 483, 488 y 503: quién responde por el pago -/

/-- Art. 481: si un cheque lleva firmas que no obligan a quien firma, "las
obligaciones de cualesquiera otros firmantes no dejarán, por eso, de ser
válidas". Cada firma se juzga sola: quedan obligados los de firma válida. -/
def firmantesObligados (firmas : List (String × Bool)) : List String :=
  (firmas.filter (·.2)).map (·.1)

/-- Agregar una firma inválida no cambia quiénes están obligados. -/
theorem firma_invalida_no_libera (n : String) (fs gs : List (String × Bool)) :
    firmantesObligados (fs ++ (n, false) :: gs) = firmantesObligados (fs ++ gs) := by
  simp [firmantesObligados]

/-- A quién obliga la firma de un representante. -/
inductive ObligadoPorRepresentacion where
  | representado
  | representante
  deriving Repr, DecidableEq

/-- Art. 482: "Quien firme un cheque como representante de una persona de la que
no tenga poder para actuar, se obliga por sí mismo en virtud del cheque". "La
misma regla se aplica al representante que se ha excedido en sus poderes." -/
def obligadoPorFirmaAjena (tienePoder dentroDelPoder : Bool) : ObligadoPorRepresentacion :=
  if tienePoder && dentroDelPoder then .representado else .representante

example : obligadoPorFirmaAjena true false = .representante := by decide

/-- Papel de cada persona en el cheque. -/
inductive ParteDelCheque where
  | girador
  | endosante
  | girado
  deriving Repr, DecidableEq

/-- Responsabilidad por el pago. Art. 483: "El girador responde por el pago.
Toda cláusula por la cual el girador se exima de esta responsabilidad no tiene
valor." Art. 488: "El endosante, salvo cláusulas en contrario, garantiza el
pago." Art. 503: el cheque certificado por el girado "obliga a este a pagar el
cheque a su presentación y libera al girador de la responsabilidad del
pago". -/
def respondeDelPago (p : ParteDelCheque) (clausulaExoneratoria certificado : Bool) : Bool :=
  match p with
  | .girador => !certificado
  | .endosante => !clausulaExoneratoria
  | .girado => certificado

/-- La cláusula que exime al girador no cambia nada; la del endosante sí. -/
theorem clausula_solo_sirve_al_endosante (c : Bool) :
    respondeDelPago .girador true c = respondeDelPago .girador false c ∧
      respondeDelPago .endosante true c ≠ respondeDelPago .endosante false c := by
  cases c <;> decide

/-- Certificar el cheque traslada la responsabilidad del girador al girado:
siempre responde exactamente uno de los dos. -/
theorem certificar_traslada (x c : Bool) :
    respondeDelPago .girador x c = !respondeDelPago .girado x c := rfl

/-! ## Arts. 485 a 487 y 491: endoso -/

/-- Un endoso, con lo que el código mira de él. -/
structure Endoso where
  /-- Art. 486: "El endoso debe escribirse en el cheque y debe estar firmado por
  el endosante." -/
  escritoYFirmado : Bool
  /-- Art. 487: "Prohíbase los endosos en blanco o al portador." Lleva el nombre
  del nuevo beneficiario. -/
  nominativo : Bool
  /-- Art. 485: "El endoso parcial es nulo." Importe que transmite. -/
  importe : Nat
  /-- Art. 485: "Se considerará no escrita toda condición a la que se subordine
  la transmisión del cheque." La condición no afecta la validez. -/
  condicionado : Bool
  deriving Repr, DecidableEq

/-- Un endoso vale si está escrito y firmado, nombra al beneficiario y
transmite todo el importe (Arts. 485, 486 y 487). -/
def endosoValido (importeDelCheque : Nat) (e : Endoso) : Bool :=
  e.escritoYFirmado && e.nominativo && e.importe == importeDelCheque

/-- La condición se tiene por no escrita: no quita ni da validez. -/
theorem condicion_no_escrita (i : Nat) (e : Endoso) (c : Bool) :
    endosoValido i { e with condicionado := c } = endosoValido i e := rfl

/-- Art. 485: "Se podrán endosar cheques hasta por tres ocasiones y por los
montos establecidos por la Junta de Política y Regulación Monetaria y
Financiera." El monto máximo es un dato. La firma del beneficiario para cobrar
"no se considerará como un endoso propiamente dicho" y no entra en la lista. -/
def cadenaDeEndososValida (montoMaximoJunta importe : Nat) (endosos : List Endoso) : Bool :=
  endosos.isEmpty ||
    (decide (endosos.length ≤ 3) && decide (importe ≤ montoMaximoJunta) &&
      endosos.all (endosoValido importe))

/-- Con tres endosos correctos la cadena vale; con un cuarto no. -/
example :
    cadenaDeEndososValida 500000 100000 (List.replicate 3 ⟨true, true, 100000, false⟩) = true ∧
      cadenaDeEndososValida 500000 100000 (List.replicate 4 ⟨true, true, 100000, false⟩) = false := by
  decide

/-- Un endoso por la mitad del importe es parcial y anula la cadena. -/
example : cadenaDeEndososValida 500000 100000 [⟨true, true, 50000, false⟩] = false := by decide

/-- Efecto de un endoso. -/
inductive EfectoDelEndoso where
  /-- Transmite los derechos del cheque (Art. 487). -/
  | endosoPleno
  /-- Solo los efectos de una cesión ordinaria. -/
  | cesionOrdinaria
  deriving Repr, DecidableEq

/-- Art. 491: "El endoso posterior al protesto o efectuado después de la
terminación del plazo de presentación, no produce otros efectos que los de una
cesión ordinaria." "El endoso sin fecha se presume hecho, salvo, prueba en
contrario, antes del protesto". `fecha` es `none` si el endoso no la tiene ni
se probó otra. -/
def efectoDelEndoso (fecha protesto : Option Fecha) (finPresentacion : Fecha) : EfectoDelEndoso :=
  match fecha with
  | none => .endosoPleno
  | some f =>
    let trasProtesto := match protesto with
      | none => false
      | some p => !f.noDespues p
    if trasProtesto || !f.noDespues finPresentacion then .cesionOrdinaria else .endosoPleno

example : efectoDelEndoso (some ⟨2026, 3, 10⟩) (some ⟨2026, 3, 9⟩) ⟨2026, 3, 20⟩ = .cesionOrdinaria := by
  decide

/-- El endoso sin fecha tiene efectos plenos aunque haya protesto. -/
theorem sin_fecha_endoso_pleno (p : Option Fecha) (f : Fecha) :
    efectoDelEndoso none p f = .endosoPleno := rfl

/-! ## Arts. 493 y 515: plazo de presentación -/

/-- Lugar donde se gira un cheque pagadero en el Ecuador. -/
inductive LugarDeGiro where
  | ecuador
  | exterior
  deriving Repr, DecidableEq

/-- Art. 493: "Los cheques girados y pagaderos en el Ecuador deberán presentarse
para el pago dentro del plazo de veinte días, contados desde la fecha de su
emisión." "Los cheques girados en el exterior y pagaderos en el Ecuador deberán
presentarse para el pago dentro del plazo de noventa días, contados desde la
fecha de su emisión." Los pagaderos en el exterior siguen la ley del banco
girado y no entran aquí. -/
def diasParaPresentar : LugarDeGiro → Nat
  | .ecuador => 20
  | .exterior => 90

/-- Art. 515: "Cuando el último día del plazo no sea día laborable, quedará
prorrogado hasta el primer día hábil siguiente. Los días feriados intermedios
se incluirán en el cómputo del plazo." Último día para presentar o protestar.
El día de la emisión no cuenta (I-1416). -/
def ultimoDiaDePresentacion (feriados : List Fecha) (l : LugarDeGiro) (emision : Fecha) : Fecha :=
  prorrogar feriados limiteDeProrroga (Nat.repeat diaSiguiente (diasParaPresentar l) emision)

/-- Art. 515: "La presentación y el protesto de un cheque deben realizarse
dentro de los plazos previstos en el artículo 493 y en un día hábil para la
diligencia respectiva." -/
def presentacionATiempo (feriados : List Fecha) (l : LugarDeGiro) (emision dia : Fecha) : Bool :=
  CodigoTributario.esHabil feriados dia && emision.noDespues dia &&
    dia.noDespues (ultimoDiaDePresentacion feriados l emision)

set_option maxRecDepth 8000 in
/-- Emitido el miércoles 1 de julio de 2026, el día 20 es el martes 21. -/
example : ultimoDiaDePresentacion [] .ecuador ⟨2026, 7, 1⟩ = ⟨2026, 7, 21⟩ := by decide

set_option maxRecDepth 8000 in
/-- Emitido el domingo 5 de julio, el día 20 cae sábado 25 y el plazo pasa al
lunes 27. -/
example : ultimoDiaDePresentacion [] .ecuador ⟨2026, 7, 5⟩ = ⟨2026, 7, 27⟩ := by decide

set_option maxRecDepth 8000 in
/-- Girado en el exterior el mismo 1 de julio: noventa días, hasta el martes 29
de septiembre. -/
example : ultimoDiaDePresentacion [] .exterior ⟨2026, 7, 1⟩ = ⟨2026, 9, 29⟩ := by decide

set_option maxRecDepth 8000 in
/-- Un sábado dentro del plazo no sirve para presentar. -/
example : presentacionATiempo [] .ecuador ⟨2026, 7, 1⟩ ⟨2026, 7, 11⟩ = false := by decide

/-! ## Art. 517: trece meses -/

/-- Art. 517: "El girado puede pagar un cheque aun después de expirados los
plazos establecidos en el artículo 493 y dentro de los trece meses posteriores a
la fecha de su emisión." Último día, sin la prórroga del Art. 515 (I-1418). -/
def ultimoDiaDePago (emision : Fecha) : Fecha := sumarMeses emision 13

/-- El girado todavía puede pagar el cheque. -/
def giradoPuedePagar (emision hoy : Fecha) : Bool :=
  emision.noDespues hoy && hoy.noDespues (ultimoDiaDePago emision)

example : giradoPuedePagar ⟨2026, 1, 31⟩ ⟨2027, 2, 28⟩ = true := by decide
example : giradoPuedePagar ⟨2026, 1, 31⟩ ⟨2027, 3, 1⟩ = false := by decide

/-! ## Arts. 492, 495, 496 y 497: qué hace el girado -/

/-- Respuesta del girado a la presentación de un cheque. -/
inductive RespuestaDelGirado where
  | pagar
  | protestar
  /-- Retener el importe por una revocatoria (Art. 495). -/
  | retener
  /-- Devolver sin protesto: defecto de forma o presentado tras trece meses
  (Art. 492). -/
  | rechazarSinProtesto
  deriving Repr, DecidableEq

/-- Situación de un cheque presentado. -/
structure ChequePresentado where
  importe : Nat
  fondos : Nat
  defectoDeForma : Bool
  dentroDeTreceMeses : Bool
  revocado : Bool
  quiebraConocida : Bool
  deriving Repr

/-- Art. 492: "A la presentación del cheque, el girado está obligado a pagarlo o
a protestarlo." "Se exceptúan de esta disposición los cheques rechazados por
defectos de forma y los presentados después del plazo máximo para pago del
cheque señalado en el artículo 517". Art. 495: "No surtirá efecto la
revocatoria del cheque cuando no exista suficiente provisión de fondos y, en
este caso, el banco estará obligado a protestar el cheque." Art. 496: "El
girado que tuviere conocimiento de la quiebra del girador, debe negar el
pago."; como la quiebra no está entre las excepciones del Art. 492, el cheque se
protesta. El pago parcial del Art. 497 deja el resto protestado y se calcula
aparte. -/
def respuestaDelGirado (c : ChequePresentado) : RespuestaDelGirado :=
  if c.defectoDeForma || !c.dentroDeTreceMeses then .rechazarSinProtesto
  else if c.quiebraConocida || decide (c.fondos < c.importe) then .protestar
  else if c.revocado then .retener
  else .pagar

/-- La revocatoria sin fondos no evita el protesto. -/
theorem revocar_sin_fondos_no_evita_protesto (c : ChequePresentado)
    (h : c.defectoDeForma = false) (h13 : c.dentroDeTreceMeses = true)
    (hf : c.fondos < c.importe) : respuestaDelGirado c = .protestar := by
  simp [respuestaDelGirado, h, h13, hf]

/-- Quien sabe de la quiebra nunca paga. -/
theorem quiebra_conocida_no_paga (c : ChequePresentado) (h : c.quiebraConocida = true) :
    respuestaDelGirado c ≠ .pagar := by
  unfold respuestaDelGirado
  split <;> simp [h]

/-- Un cheque regular, con fondos y sin revocar, se paga. -/
example : respuestaDelGirado ⟨10000, 10000, false, true, false, false⟩ = .pagar := by decide

/-- Art. 496: "Ni la muerte ni la incapacidad superviniente del girador afectan
la validez del cheque." Los hechos posteriores del girador no entran en la
validez. -/
def validezTrasHechosDelGirador (m : MencionesCheque) (_muerte _incapacidad : Bool) : Bool :=
  chequeValido m

theorem muerte_no_afecta_validez (m : MencionesCheque) (a b : Bool) :
    validezTrasHechosDelGirador m a b = chequeValido m := rfl

/-- Art. 492: la entidad que pone una leyenda en lugar del protesto "será
sancionada por los organismos de control con una multa por el valor del
correspondiente cheque". Las excepciones son las del Art. 492, incluidas "las
imágenes digitalizadas de los cheques ingresados a cámara de compensación". -/
def multaPorLeyenda (importe : Nat) (defectoDeForma dentroDeTreceMeses imagenDigital : Bool) : Nat :=
  if defectoDeForma || !dentroDeTreceMeses || imagenDigital then 0 else importe

example : multaPorLeyenda 45000 false true false = 45000 := by decide
example : multaPorLeyenda 45000 false false false = 0 := by decide

/-- Art. 495: hechos que terminan la retención del importe de un cheque
revocado: "hasta que un juez resuelva lo conveniente, o hasta que el girador
deje sin efecto la revocatoria, o hasta el vencimiento del plazo de
prescripción de seis meses, contados desde la expiración del plazo de
presentación, o hasta cuando se declare sin efecto el cheque". -/
def sigueRetenido (juezResolvio sinRevocatoria chequeSinEfecto : Bool)
    (finPresentacion hoy : Fecha) : Bool :=
  !juezResolvio && !sinRevocatoria && !chequeSinEfecto && hoy.noDespues (sumarMeses finPresentacion 6)

/-- Sin otro hecho, la retención dura seis meses desde que expira el plazo. -/
example : sigueRetenido false false false ⟨2026, 7, 21⟩ ⟨2027, 1, 21⟩ = true := by decide
example : sigueRetenido false false false ⟨2026, 7, 21⟩ ⟨2027, 1, 22⟩ = false := by decide

/-- Art. 497: "El portador o tenedor puede admitir o rehusar, a voluntad, un
pago parcial, pero el girado está obligado a pagar el importe del cheque hasta
el total de los fondos que tenga a disposición del girador." Pago y saldo no
cubierto, que queda como cheque protestado. -/
def pagoDelCheque (importe fondos : Nat) (admiteParcial : Bool) : Nat × Nat :=
  if importe ≤ fondos then (importe, 0)
  else if admiteParcial then (fondos, importe - fondos)
  else (0, importe)

/-- Pago y saldo suman siempre el importe, y nunca se paga más de lo que hay. -/
theorem pago_y_saldo (i f : Nat) (p : Bool) :
    (pagoDelCheque i f p).1 + (pagoDelCheque i f p).2 = i ∧ (pagoDelCheque i f p).1 ≤ f := by
  unfold pagoDelCheque
  split
  · exact ⟨rfl, by assumption⟩
  · split <;> constructor <;> simp <;> omega

example : pagoDelCheque 100000 60000 true = (60000, 40000) := by decide

/-! ## Arts. 499, 502 y 520: multas y perjuicios -/

/-- Art. 499: "Se establece la multa del 10% sobre el valor de cada cheque
protestado por insuficiencia de fondos, que debe ser pagado por el girador". -/
def multaPorProtesto (importe : Nat) : Nat := porcentaje 10 importe

/-- Art. 499: la multa "será debitada por la entidad financiera, de las cuentas
del girador, hasta el monto que se mantenga en depósito". Débito y parte que
el girador sigue debiendo (I-1419). -/
def debitoDeLaMulta (importe saldoEnCuentas : Nat) : Nat × Nat :=
  let m := multaPorProtesto importe
  (min m saldoEnCuentas, m - saldoEnCuentas)

/-- Lo debitado y lo pendiente suman la multa. -/
theorem debito_y_pendiente (i s : Nat) :
    (debitoDeLaMulta i s).1 + (debitoDeLaMulta i s).2 = multaPorProtesto i := by
  simp only [debitoDeLaMulta]
  omega

/-- Cheque de US$ 1.000 con US$ 60 en la cuenta: multa de US$ 100, se debitan 60
y se deben 40. -/
example : debitoDeLaMulta (usd 1000) (usd 60) = (usd 60, usd 40) := by decide

/-- Formas en que el girado puede pagar un cheque "no a la orden". -/
inductive FormaDePago where
  | acreditarAlBeneficiario
  | acreditarATercero
  | monedaAlBeneficiario
  | monedaAlCesionario
  | monedaATercero
  deriving Repr, DecidableEq

/-- Art. 501: con esas expresiones, el banco "únicamente podrá acreditar su
valor en una cuenta perteneciente al beneficiario, o pagarlo en moneda al propio
beneficiario o al cesionario". -/
def pagoNoNegociablePermitido : FormaDePago → Bool
  | .acreditarAlBeneficiario | .monedaAlBeneficiario | .monedaAlCesionario => true
  | .acreditarATercero | .monedaATercero => false

/-- Art. 502: "El girado que no observe las disposiciones de esta sección,
responderá de los perjuicios hasta por una suma igual al importe del
cheque." -/
def responsabilidadDelGirado (forma : FormaDePago) (perjuicio importe : Nat) : Nat :=
  if pagoNoNegociablePermitido forma then 0 else min perjuicio importe

theorem responsabilidad_hasta_el_importe (f : FormaDePago) (p i : Nat) :
    responsabilidadDelGirado f p i ≤ i := by
  unfold responsabilidadDelGirado
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_right _ _

/-- Art. 520: los organismos de control sancionan los incumplimientos del
capítulo con "multas que estarán comprendidas entre uno y treinta salarios
básicos unificados". -/
def multa520Valida (salarioBasico multa : Nat) : Bool :=
  decide (salarioBasico ≤ multa) && decide (multa ≤ 30 * salarioBasico)

/-- El tope del Art. 520 es el piso del Art. 264 para los bancos: una multa que
cumpla los dos solo puede ser de treinta salarios. -/
theorem multa_520_y_264 {g : Gravedad} {a s m : Nat} (h : multa520Valida s m = true)
    (h' : multa264Valida g a true s m = true) : m = 30 * s := by
  simp only [multa520Valida, multa264Valida, pisoMulta264, Bool.and_eq_true, decide_eq_true_eq,
    ↓reduceIte] at h h'
  omega

end LeyesEcuador.CodigoMonetario
