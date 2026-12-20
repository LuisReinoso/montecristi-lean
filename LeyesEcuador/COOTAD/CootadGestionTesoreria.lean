import LeyesEcuador.Basico

/-!
# Empresas mixtas, mancomunidades, asociaciones y tesorería de los GAD (COOTAD, Arts. 282 a 349)

Autor: Daniel Sánchez

La participación mínima del sector público en una empresa de economía mixta,
los pasos para conformar o reformar una mancomunidad, los aportes a las
entidades asociativas de los GAD y las reglas de la tesorería: plazo para
observar una orden de pago, multa por prestar fondos y frecuencia de los
depósitos.
-/

namespace LeyesEcuador.COOTAD

/-! ## Art. 282: empresas de economía mixta -/

/-- Art. 282: "En las empresas de economía mixta en que participan los
gobiernos autónomos descentralizados, deberá el sector público poseer al menos
el cincuenta y un por ciento del paquete accionario de la empresa." -/
def participacionPublicaSuficiente (accionesPublicas accionesTotales : Nat) : Bool :=
  accionesTotales * 51 ≤ accionesPublicas * 100

example : participacionPublicaSuficiente 51 100 = true := by decide
example : participacionPublicaSuficiente 50 100 = false := by decide

/-- Con el cincuenta y uno por ciento el sector público tiene la mayoría. -/
theorem cincuenta_y_uno_es_mayoria (p t : Nat) (ht : 0 < t)
    (h : participacionPublicaSuficiente p t = true) : t < p * 2 := by
  simp only [participacionPublicaSuficiente, decide_eq_true_eq] at h
  omega

/-! ## Arts. 287 y 288: mancomunidades -/

/-- Art. 287: pasos para conformar una mancomunidad: "1. La resolución de cada
uno de los órganos legislativos de los gobiernos autónomos descentralizados
integrantes"; "2. La suscripción del convenio de mancomunidad"; "3. La
publicación del convenio y de las resoluciones habilitantes de cada gobierno
autónomo descentralizado en el Registro Oficial"; "4. La inscripción de la
conformación de la mancomunidad en el Consejo Nacional de Competencias". -/
structure TramiteDeMancomunidad where
  /-- Cuántos órganos legislativos de los GAD integrantes aprobaron. -/
  resolucionesAprobadas : Nat
  integrantes : Nat
  convenioSuscrito : Bool
  publicadoEnElRegistroOficial : Bool
  inscritoEnElConsejo : Bool

def mancomunidadConformada (t : TramiteDeMancomunidad) : Bool :=
  2 ≤ t.integrantes && t.resolucionesAprobadas = t.integrantes && t.convenioSuscrito &&
    t.publicadoEnElRegistroOficial && t.inscritoEnElConsejo

/-- Art. 288: "La reforma al convenio de una mancomunidad deberá realizarse
cumpliendo el mismo procedimiento y requisitos que los exigidos para su
conformación, requiriendo la resolución de cada uno de los órganos
legislativos". -/
def reformaDeMancomunidadValida (t : TramiteDeMancomunidad) : Bool := mancomunidadConformada t

theorem reforma_sigue_el_tramite_de_conformacion (t : TramiteDeMancomunidad) :
    reformaDeMancomunidadValida t = mancomunidadConformada t := rfl

/-- Si falta la resolución de un integrante no hay mancomunidad. -/
example : mancomunidadConformada ⟨2, 3, true, true, true⟩ = false := by decide
example : mancomunidadConformada ⟨3, 3, true, true, true⟩ = true := by decide

/-! ## Art. 313: aportes a las entidades asociativas -/

/-- Art. 313: las entidades asociativas de los GAD provinciales y municipales
"serán financiadas por el aporte de sus miembros en el cinco por mil de las
transferencias que reciban de los ingresos permanentes y no permanentes del
presupuesto general del Estado." -/
def aporteProvincialOMunicipal (transferencias : Centavos) : Centavos := transferencias * 5 / 1000

/-- Art. 313: "Para el caso de la entidad asociativa de los gobiernos autónomos
descentralizados parroquiales rurales el aporte será del tres por ciento (3%)
de las transferencias señaladas, cuyos recursos se distribuirán en el uno por
ciento (1%) para la asociación nacional y el dos por ciento (2%) para las
asociaciones provinciales." -/
def aporteParroquialNacional (transferencias : Centavos) : Centavos := porcentaje 1 transferencias

def aporteParroquialProvincial (transferencias : Centavos) : Centavos := porcentaje 2 transferencias

/-- Las dos partes no pasan del tres por ciento. -/
theorem aporte_parroquial_es_tres_por_ciento (t : Centavos) :
    aporteParroquialNacional t + aporteParroquialProvincial t ≤ porcentaje 3 t := by
  simp only [aporteParroquialNacional, aporteParroquialProvincial, porcentaje, Centavos] at *
  omega

example : aporteProvincialOMunicipal (usd 1000000) = usd 5000 := by decide

/-- Art. 313: "Las entidades rendirán cuentas semestralmente ante sus socios del
uso de los recursos que reciban." -/
def rendicionesDeCuentasAlAnio : Nat := 2

/-! ## Arts. 345 y 347: pagos y préstamos -/

/-- Art. 345: si el tesorero encuentra que una orden de pago es ilegal,
"deberá observarla dentro del plazo de veinticuatro horas ante la máxima
autoridad financiera". -/
def observacionATiempo (horasDesdeLaOrden : Nat) : Bool := horasDesdeLaOrden ≤ 24

/-- Art. 347: "Se prohíbe a los gobiernos autónomos descentralizados dar en
préstamo sus fondos." Quienes lo ordenen y el tesorero que lo efectúe "serán
sancionados con una multa igual al doble del monto del préstamo". -/
def multaPorPrestamo (montoDelPrestamo : Centavos) : Centavos := 2 * montoDelPrestamo

example : multaPorPrestamo (usd 5000) = usd 10000 := by decide

/-! ## Arts. 348 y 349: depósitos -/

/-- Art. 348: "Los fondos de los gobiernos autónomos descentralizados serán
depositados diariamente en la subcuenta propia". Art. 349: "El tesorero
depositará diariamente los fondos correspondientes a terceros". "En los lugares
en que no existieren sucursales o agencias de los prenombrados bancos, se
transferirán vía electrónica los valores recaudados semanalmente". Días entre
un depósito de fondos de terceros y el siguiente. -/
def diasEntreDepositosDeTerceros (hayBanco : Bool) : Nat := if hayBanco then 1 else 7

def depositoATiempo (diasDesdeLaRecaudacion : Nat) (hayBanco : Bool) : Bool :=
  diasDesdeLaRecaudacion ≤ diasEntreDepositosDeTerceros hayBanco

end LeyesEcuador.COOTAD
