import LeyesEcuador.CodigoTributario.PlazosTributarios

/-!
# Responsables como adquirentes y transacción extraprocesal (Código Tributario, Arts. 28, 56.7 y 56.9)

Autor: Daniel Sánchez

Quien compra un inmueble responde por sus tributos del año de la compra y del
anterior; quien compra un negocio, por los del año de la compra y los dos
anteriores, hasta el valor de lo comprado; y esa responsabilidad termina un año
después de comunicar la transferencia a la administración (Art. 28). En la
transacción extraprocesal, quien paga de inmediato todo el capital puede
obtener la remisión de los intereses o una tasa menor, nunca por debajo de la
tasa pasiva referencial (Art. 56.7); y la primera solicitud de mediación
suspende la caducidad, pero no las siguientes (Art. 56.9).

Los años del Art. 28 son años fiscales (calendario): el de la transferencia y
los anteriores (I-412).
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Art. 28: adquirentes -/

/-- Qué se adquirió (Art. 28, numerales 1 y 2). -/
inductive Adquisicion where
  | inmueble
  | negocio
  deriving Repr, DecidableEq

/-- Art. 28, numeral 1: "Los adquirentes de bienes raíces, por los tributos
que afecten a dichas propiedades, correspondientes al año en que se haya
efectuado la transferencia y por el año inmediato anterior".

Art. 28, numeral 2: "por el año en que se realice la transferencia y por los
dos años anteriores, responsabilidad que se limitará al valor de esos bienes".

Años anteriores al de la transferencia que alcanza la responsabilidad. -/
def aniosAnterioresCubiertos : Adquisicion → Nat
  | .inmueble => 1
  | .negocio => 2

/-- El adquirente responde por los tributos del año `anioDelTributo`, si la
transferencia fue en `anioDeTransferencia` (I-412). -/
def respondePorElAnio (a : Adquisicion) (anioDeTransferencia anioDelTributo : Nat) : Bool :=
  decide (anioDelTributo ≤ anioDeTransferencia) &&
    decide (anioDeTransferencia ≤ anioDelTributo + aniosAnterioresCubiertos a)

/-- Monto por el que responde el adquirente de un negocio: lo adeudado, hasta
el valor de los bienes adquiridos. -/
def responsabilidadDelAdquirente (a : Adquisicion) (adeudado valorDeLosBienes : Nat) : Nat :=
  match a with
  | .negocio => min adeudado valorDeLosBienes
  | .inmueble => adeudado

theorem negocio_hasta_su_valor (d v : Nat) :
    responsabilidadDelAdquirente .negocio d v ≤ v := Nat.min_le_right _ _

/-- Quien compra un negocio en 2026 responde por 2024, 2025 y 2026, no por
2023; quien compra un inmueble, solo por 2025 y 2026. -/
example : respondePorElAnio .negocio 2026 2024 = true := by decide

example : respondePorElAnio .negocio 2026 2023 = false := by decide

example : respondePorElAnio .inmueble 2026 2024 = false := by decide

/-- Art. 28: "La responsabilidad señalada en los numerales 1 y 2 de este
artículo, cesará en un año, contado desde la fecha en que se haya comunicado a
la administración tributaria la realización de la transferencia." -/
def responsabilidadVigente (feriados : List Fecha) (comunicacion hoy : Fecha) : Bool :=
  hoy.noDespues (vencimientoEnAnios feriados comunicacion 1)

/-- Comunicada la venta el lunes 2 de febrero de 2026, la responsabilidad dura
hasta el martes 2 de febrero de 2027. -/
example : responsabilidadVigente [] ⟨2026, 2, 2⟩ ⟨2027, 2, 2⟩ = true := by decide

example : responsabilidadVigente [] ⟨2026, 2, 2⟩ ⟨2027, 2, 3⟩ = false := by decide

/-! ## Art. 56.7: remisión de intereses en la transacción -/

/-- Art. 56.7: "En caso de que el contribuyente ofertare realizar el pago
inmediato del cien por ciento del capital, podrá acordarse incluso la remisión
total de intereses, la reducción de la tasa de interés la que no podrá ser
inferior a la tasa pasiva referencial fijada por el Banco Central del Ecuador."

Tasa anual que queda tras el acuerdo, en centésimas de punto porcentual. Sin
pago inmediato de todo el capital, sigue la tasa ordinaria. Con él, puede
acordarse la remisión total (tasa cero) o una tasa reducida que no baja de la
pasiva. -/
def tasaTrasTransaccion (pagaTodoElCapital remisionTotal : Bool)
    (ordinaria acordada pasiva : Nat) : Nat :=
  if !pagaTodoElCapital then ordinaria
  else if remisionTotal then 0
  else max acordada pasiva

/-- Una tasa reducida nunca baja de la pasiva referencial. -/
theorem tasa_reducida_no_baja_de_pasiva (o a p : Nat) :
    p ≤ tasaTrasTransaccion true false o a p := by
  simp only [tasaTrasTransaccion]
  exact Nat.le_max_right a p

/-- Sin pagar todo el capital no hay reducción. -/
theorem sin_pago_total_sin_reduccion (r : Bool) (o a p : Nat) :
    tasaTrasTransaccion false r o a p = o := by
  simp [tasaTrasTransaccion]

/-! ## Art. 56.9: mediación y caducidad -/

/-- Art. 56.9: "la solicitud de mediación presentada por primera vez tendrá
por efecto la suspensión de todos los plazos de caducidad."

Art. 56.9: "Sin embargo, tales solicitudes de mediación no afectarán los
plazos aplicables de caducidad."

Días que se suspende la caducidad por la solicitud número `n` (la primera es
1), si el trámite de mediación duró `dias` días. -/
def suspensionDeCaducidad (n dias : Nat) : Nat := if n = 1 then dias else 0

/-- Solo la primera solicitud suspende la caducidad. -/
theorem solo_la_primera (n d : Nat) (h : n ≠ 1) : suspensionDeCaducidad n d = 0 := by
  simp [suspensionDeCaducidad, h]

end LeyesEcuador.CodigoTributario
