import LeyesEcuador.Inquilinato.InquilinatoReparaciones

/-!
# Canon máximo, certificado y reajuste (Ley de Inquilinato, Arts. 10, 12 y 14 a 21)

Autor: Daniel Sánchez

Art. 17:

> La pensión mensual de arrendamiento de un inmueble no podrá exceder de la doceava
> parte del diez por ciento del avalúo comercial con que dicho inmueble conste en el Catastro
> Municipal, y de los impuestos municipales que gravaren a la propiedad urbana.

Los montos están en centavos y cada división se redondea hacia abajo (I-01). Los plazos de meses
y años se cuentan de fecha a fecha (I-604). Las transitorias de la codificación, que congelaron
pensiones en el año 2000, no se formalizan (I-3325).

Lean prueba que los arriendos de las partes de un edificio, sumados, no pasan del canon máximo
del edificio (Art. 17), que un inmueble sin certificado ni inscripción puede costar doce cánones
en multas (Arts. 12 y 14) y que nadie puede subir el canon por su sola voluntad (Art. 18).
-/

namespace LeyesEcuador.Inquilinato

open COGEP (Fecha ultimoDiaDelPlazo)

/-! ## Art. 17: el canon máximo -/

/-- Art. 17: la doceava parte del "diez por ciento del avalúo comercial con que dicho inmueble
conste en el Catastro Municipal, y de los impuestos municipales que gravaren a la propiedad
urbana". Se suman el 10 % del avalúo y los impuestos de un año, y el total se divide para doce
(I-3306). "Para la determinación del límite máximo del canon de arrendamiento se utilizará el
avalúo catastral vigente." -/
def canonMaximo (avaluo impuestosAnuales : Nat) : Nat :=
  (porcentaje 10 avaluo + impuestosAnuales) / 12

/-- Departamento con avalúo de US$ 60 000 e impuestos de US$ 120 al año: US$ 510 al mes. -/
example : canonMaximo (usd 60000) (usd 120) = usd 510 := by decide

/-- Las otras dos lecturas del Art. 17 (I-3306) quedan a los lados de la elegida: tomar el 10 %
también de los impuestos da un canon menor o igual, y sumar los impuestos de un año entero a cada
mes da uno mayor o igual. -/
theorem lecturas_del_canon_maximo (avaluo impuestos : Nat) :
    porcentaje 10 (avaluo + impuestos) / 12 ≤ canonMaximo avaluo impuestos ∧
      canonMaximo avaluo impuestos ≤ porcentaje 10 avaluo / 12 + impuestos := by
  change (avaluo + impuestos) * 10 / 100 / 12 ≤ (avaluo * 10 / 100 + impuestos) / 12 ∧
    (avaluo * 10 / 100 + impuestos) / 12 ≤ avaluo * 10 / 100 / 12 + impuestos
  omega

/-- Un avalúo mayor nunca baja el canon máximo. -/
theorem canonMaximo_mono {a b : Nat} (h : a ≤ b) (i : Nat) :
    canonMaximo a i ≤ canonMaximo b i := by
  change (a * 10 / 100 + i) / 12 ≤ (b * 10 / 100 + i) / 12
  omega

/-- Art. 17: "se tomarán en cuenta todos los departamentos, piezas o locales del inmueble,
inclusive los ocupados por el arrendador. Cuando se arrienda sólo una parte del predio, la
pensión se fijará proporcionalmente a dicha parte." Canon máximo de cada parte, según su peso en
el inmueble. La ley no dice si el peso es la superficie o el valor (I-3307). -/
def canonesDeLasPartes (avaluo impuestosAnuales : Nat) (pesos : List Nat) : List Nat :=
  repartir (canonMaximo avaluo impuestosAnuales) pesos

/-- Dividir una casa en cuartos no aumenta lo que se puede cobrar por ella. -/
theorem partes_no_pasan_del_todo (avaluo impuestos : Nat) (pesos : List Nat) :
    (canonesDeLasPartes avaluo impuestos pesos).sum ≤ canonMaximo avaluo impuestos :=
  repartir_sum_le _ _

/-- Casa de US$ 60 000 con el dueño en la mitad y dos departamentos iguales en la otra. -/
example : canonesDeLasPartes (usd 60000) (usd 120) [2, 1, 1] =
    [usd 255, usd 127 + 50, usd 127 + 50] := by decide

/-! ## Arts. 10 y 12: el certificado -/

/-- Art. 10: la oficina municipal entrega el certificado "en el plazo máximo de cuatro meses".
Último día para expedirlo, contado desde que el arrendador cumplió lo que le toca. -/
def ultimoDiaParaElCertificado (solicitud : Fecha) : Fecha := ultimoDiaDelPlazo solicitud 4

/-- Situación del certificado de fijación del canon máximo. -/
inductive Certificado where
  /-- Expedido, con el canon máximo que fija. -/
  | expedido (maximo : Nat)
  /-- El arrendador cumplió sus requisitos y la autoridad todavía está a tiempo. -/
  | enTramite
  /-- El arrendador cumplió sus requisitos y la autoridad no lo expidió en plazo. -/
  | demoradoPorLaAutoridad
  /-- Falta por causa imputable al arrendador. -/
  | faltaPorElArrendador
  deriving Repr, DecidableEq

/-- Situación del certificado que el arrendador pidió con todos sus requisitos y aún no llega. -/
def certificadoPedido (solicitud hoy : Fecha) : Certificado :=
  if hoy.noDespuesDe (ultimoDiaParaElCertificado solicitud) then .enTramite
  else .demoradoPorLaAutoridad

/-- Art. 12: "No podrá arrendarse, total o parcialmente, un predio sin contar con el
correspondiente certificado de fijación del canon máximo de arrendamiento". Si la autoridad no
lo expidió en plazo, "se tendrá por cumplida esta obligación respecto del arrendador". Mientras
corren los cuatro meses rige la prohibición (I-3308). -/
def puedeArrendar : Certificado → Bool
  | .expedido _ => true
  | .demoradoPorLaAutoridad => true
  | .enTramite => false
  | .faltaPorElArrendador => false

/-- Pedido el 5 de enero de 2027: el 5 de mayo la autoridad sigue a tiempo; desde el 6 el
arrendador puede arrendar sin el certificado. -/
example : puedeArrendar (certificadoPedido ⟨2027, 1, 5⟩ ⟨2027, 5, 5⟩) = false ∧
    puedeArrendar (certificadoPedido ⟨2027, 1, 5⟩ ⟨2027, 5, 6⟩) = true := by decide

/-- Art. 12: sin certificado, las partes pactan el canon "sin que este pueda exceder el límite
máximo determinado de conformidad con el artículo 17 de esta Ley". Con él rige el máximo que
fija. -/
def topeDelCanon (c : Certificado) (avaluo impuestosAnuales : Nat) : Nat :=
  match c with
  | .expedido maximo => maximo
  | _ => canonMaximo avaluo impuestosAnuales

/-- Art. 12: expedido el certificado, "si el canon pactado excediere el límite máximo establecido
en este, deberá ajustarse a dicho límite a partir de su expedición". -/
def canonDespuesDelCertificado (pactado maximo : Nat) : Nat := min pactado maximo

/-- El certificado baja el canon o lo deja igual; nunca lo sube. -/
theorem certificado_no_sube_el_canon (pactado maximo : Nat) :
    canonDespuesDelCertificado pactado maximo ≤ pactado ∧
      canonDespuesDelCertificado pactado maximo ≤ maximo :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- Art. 12: el arrendador que incumple "por causa que le sea imputable" paga al municipio "una
multa equivalente a seis cánones mensuales de arrendamiento". -/
def multaSinCertificado (arrendo : Bool) (c : Certificado) (canon : Nat) : Nat :=
  if arrendo && decide (c = .faltaPorElArrendador) then 6 * canon else 0

/-! ## Arts. 14 a 16: inscripción del predio -/

/-- Art. 14: el juez impone al arrendador "que no hubiere inscrito el predio destinado a vivienda,
vivienda y comercio, o vivienda y taller" una "multa equivalente a seis meses de pensiones de
arrendamiento". Art. 15: "Exonérase a las instituciones de derecho público y de derecho privado
con finalidad pública de la obligación de inscribir sus bienes inmuebles". -/
def multaSinInscripcion (uso : Uso) (institucionPublica inscrito : Bool) (canon : Nat) : Nat :=
  if uso.incluyeVivienda && !institucionPublica && !inscrito then 6 * canon else 0

/-- Art. 14: "correspondiendo el cincuenta por ciento al inquilino y el otro cincuenta por ciento
al Estado". Parte del inquilino y parte del Estado. -/
def repartoDeLaMulta (multa : Nat) : Nat × Nat := (porcentaje 50 multa, porcentaje 50 multa)

/-- El reparto de la multa del Art. 14 es exacto: tres cánones para cada uno. -/
theorem reparto_exacto (canon : Nat) :
    repartoDeLaMulta (multaSinInscripcion .vivienda false false canon) =
      (3 * canon, 3 * canon) := by
  simp only [repartoDeLaMulta, multaSinInscripcion, Uso.incluyeVivienda, porcentaje, Bool.and_self,
    Bool.not_false, ite_true]
  have : 6 * canon * 50 / 100 = 3 * canon := by omega
  rw [this]

/-- Las multas de los Arts. 12 y 14 las imponen autoridades distintas por faltas distintas: el
Art. 14 rige "Sin perjuicio de lo establecido por el artículo 12". Arrendar una vivienda sin
certificado ni inscripción puede costar doce cánones, un año de renta (I-3309). -/
theorem doce_canones_de_multa (canon : Nat) :
    multaSinCertificado true .faltaPorElArrendador canon +
      multaSinInscripcion .vivienda false false canon = 12 * canon := by
  have h1 : multaSinCertificado true .faltaPorElArrendador canon = 6 * canon := rfl
  have h2 : multaSinInscripcion .vivienda false false canon = 6 * canon := rfl
  omega

/-- Un local solo comercial y una institución pública no pagan la multa del Art. 14. -/
example : multaSinInscripcion .otro false false (usd 300) = 0 ∧
    multaSinInscripcion .vivienda true false (usd 300) = 0 := by decide

/-- Art. 16: las instituciones exoneradas de inscribir tampoco "podrán cobrar en concepto de
cánones de arrendamiento por sus inmuebles, valores superiores a los límites legales". El tope
es el mismo para todo arrendador, público o privado. -/
def cobroPermitido (cobrado : Nat) (c : Certificado) (avaluo impuestosAnuales : Nat) : Bool :=
  decide (cobrado ≤ topeDelCanon c avaluo impuestosAnuales)

/-! ## Art. 18: reajuste del canon -/

/-- Cómo se reajusta el canon durante el contrato. -/
inductive Reajuste where
  | unilateral
  | acuerdo (expresoYEscrito : Bool)
  /-- Fórmula pactada, con la duración del contrato, la fecha del reajuste anterior o la de
  inicio, y la de este. -/
  | formula (duracionEnMeses : Nat) (constaEnElContrato : Bool) (anterior este : Fecha)
  deriving Repr, DecidableEq

/-- Art. 18: "el canon pactado no podrá ser incrementado unilateralmente por el arrendador."
Puede reajustarse "mediante acuerdo expreso y escrito entre las partes, siempre que no exceda el
límite máximo establecido en el artículo 17 de esta Ley". "En los contratos cuya duración sea
superior a dos años" puede pactarse una fórmula, que "no podrá aplicarse más de una vez por
año". El año se cuenta desde el reajuste anterior (I-3310). -/
def aumentoValido (r : Reajuste) (nuevo tope : Nat) : Bool :=
  decide (nuevo ≤ tope) &&
    match r with
    | .unilateral => false
    | .acuerdo expresoYEscrito => expresoYEscrito
    | .formula duracion consta anterior este =>
      decide (24 < duracion) && consta && (ultimoDiaDelPlazo anterior 12).noDespuesDe este

/-- Ningún aumento por la sola voluntad del arrendador es válido. -/
theorem nunca_unilateral (nuevo tope : Nat) : aumentoValido .unilateral nuevo tope = false := by
  simp [aumentoValido]

/-- Ningún camino lleva el canon por encima del tope. -/
theorem aumento_dentro_del_tope {r : Reajuste} {nuevo tope : Nat}
    (h : aumentoValido r nuevo tope = true) : nuevo ≤ tope := by
  simp only [aumentoValido, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- Un contrato de dos años justos, el mínimo del Art. 28, no admite fórmula de reajuste. -/
theorem dos_anios_sin_formula (consta : Bool) (a e : Fecha) (nuevo tope : Nat) :
    aumentoValido (.formula 24 consta a e) nuevo tope = false := by
  simp [aumentoValido]

example : aumentoValido (.formula 36 true ⟨2027, 1, 1⟩ ⟨2027, 12, 31⟩) 310 400 = false ∧
    aumentoValido (.formula 36 true ⟨2027, 1, 1⟩ ⟨2028, 1, 1⟩) 310 400 = true := by decide

/-! ## Art. 19: cobro en exceso -/

/-- Dos años contados de fecha a fecha: `hoy` está dentro de los dos años que empiezan en
`desde`. -/
def dentroDeDosAnios (desde hoy : Fecha) : Bool := hoy.noDespuesDe (ultimoDiaDelPlazo desde 24)

/-- Un pago de arriendo. -/
structure Pago where
  fecha : Fecha
  monto : Nat
  deriving Repr, DecidableEq

/-- Art. 19: "La acción para demandar la devolución de lo cobrado en exceso y el derecho a
recabar dicha devolución, prescribirá en dos años." Los dos años corren por separado para cada
pago (I-3311). Capital exigible hoy, sin el "interés legal vigente a la fecha en que se ordene la
devolución". -/
def devolucionExigible (fijado : Nat) (pagos : List Pago) (hoy : Fecha) : Nat :=
  ((pagos.filter (fun p => dentroDeDosAnios p.fecha hoy)).map (fun p => p.monto - fijado)).sum

/-- Art. 19: "Quien cobrare una pensión mayor de la fijada" paga además "una multa equivalente al
valor del canon de arrendamiento mensual cobrado". La multa toma el canon cobrado, no el
fijado. -/
def multaPorCobroExcesivo (fijado cobrado : Nat) : Nat :=
  if fijado < cobrado then cobrado else 0

/-- Quien cobró hasta lo fijado no debe multa ni devolución. -/
theorem sin_exceso_no_debe_nada (fijado : Nat) (pagos : List Pago) (hoy : Fecha)
    (h : ∀ p ∈ pagos, p.monto ≤ fijado) :
    devolucionExigible fijado pagos hoy = 0 ∧
      ∀ p ∈ pagos, multaPorCobroExcesivo fijado p.monto = 0 := by
  constructor
  · unfold devolucionExigible
    induction pagos with
    | nil => rfl
    | cons p ps ih =>
      have hp := h p (List.mem_cons_self ..)
      have hs := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simp only [List.filter_cons]
      split
      · simp only [List.map_cons, List.sum_cons, hs]; omega
      · exact hs
  · intro p hp
    have := h p hp
    simp only [multaPorCobroExcesivo]
    split <;> omega

/-- Canon fijado en US$ 250 y cobrado en US$ 300. En marzo de 2029 ya prescribió el exceso de
enero de 2027; queda el de los otros dos pagos. -/
example : devolucionExigible (usd 250)
    [⟨⟨2027, 1, 5⟩, usd 300⟩, ⟨⟨2027, 4, 5⟩, usd 300⟩, ⟨⟨2027, 5, 5⟩, usd 300⟩] ⟨2029, 3, 1⟩ =
    usd 100 := by decide

/-! ## Arts. 20 y 21: fijación provisional y aumento -/

/-- Art. 20: "Si el inmueble no tuviere avalúo catastral comercial, la Oficina de Registro de
Arrendamientos, previa inspección, podrá autorizar el arrendamiento y fijar pensiones
provisionales." -/
def puedeFijarProvisional (tieneAvaluo inspeccionado : Bool) : Bool := !tieneAvaluo && inspeccionado

/-- Art. 20: en un edificio sin terminar se puede autorizar "el arrendamiento de los locales que
reúnan los requisitos del Art. 3". Locales que se pueden autorizar. -/
def localesAutorizables (locales : List Condiciones) : List Condiciones :=
  locales.filter esArrendable

/-- Obra hecha en el local. -/
inductive Obra where
  | mejora
  | mantenimiento
  | servicioExigidoPorElArt3
  deriving Repr, DecidableEq

/-- Art. 21: el arrendador puede pedir el aumento si hizo "obras que mejoren el local arrendado,
siempre y cuando éstas no sean obras de simple mantenimiento o de servicios necesarios exigidos
en el Art. 3 de esta Ley", o si pasaron "por lo menos dos años de haberse efectuado la última
fijación". -/
def puedePedirAumento (obras : List Obra) (ultimaFijacion hoy : Fecha) : Bool :=
  obras.contains .mejora || (ultimoDiaDelPlazo ultimaFijacion 24).noDespuesDe hoy

/-- Pintar y poner el servicio higiénico que faltaba no permite pedir el aumento antes de los dos
años. -/
example : puedePedirAumento [.mantenimiento, .servicioExigidoPorElArt3] ⟨2027, 3, 1⟩ ⟨2029, 2, 28⟩
    = false ∧ puedePedirAumento [] ⟨2027, 3, 1⟩ ⟨2029, 3, 1⟩ = true ∧
    puedePedirAumento [.mejora] ⟨2027, 3, 1⟩ ⟨2027, 6, 1⟩ = true := by decide

end LeyesEcuador.Inquilinato
