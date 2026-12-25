import LeyesEcuador.Constitucion.Trabajo
import LeyesEcuador.CodigoTrabajo.Principios
import LeyesEcuador.CodigoTrabajo.Menores

/-!
# Capacidad para contratar y efectos del contrato (Código del Trabajo, Arts. 23, 35, 36, 37, 38, 39 y 41)

Autor: Daniel Sánchez

Quién puede firmar un contrato de trabajo, quién responde solidariamente,
cuándo prima el Código sobre lo pactado y cómo se resuelve una divergencia
sobre la remuneración. Los Arts. 35 y 37 se prueban conformes con los
Arts. 134 del Código y 4 del Código (irrenunciabilidad).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 23: sujeción a los contratos colectivos -/

/-- Art. 23: "De existir contratos colectivos, los individuales no podrán
realizarse sino en la forma y condiciones fijadas en aquellos." Se lee como un
piso: lo pactado individualmente no puede ser inferior a lo colectivo (I-73). -/
def individualConforme (colectivo : Option Centavos) (pactado : Centavos) : Bool :=
  match colectivo with
  | none => true
  | some c => c ≤ pactado

/-- El contrato individual conforme al colectivo es el que el Art. 4 deja en
pie: rige lo pactado o el mínimo legal, lo que sea mayor, y aquí el mínimo es
lo colectivo. -/
theorem individual_conforme_iff_irrenunciable (c p : Nat) :
    individualConforme (some c) p = true ↔ irrenunciable p c = p := by
  simp only [individualConforme, irrenunciable, decide_eq_true_eq]
  constructor
  · intro h
    exact Nat.max_eq_left h
  · intro h
    have := Nat.le_max_right p c
    rw [h] at this
    exact this

/-- Sin contrato colectivo no hay piso. -/
theorem sin_colectivo_conforme (p : Centavos) : individualConforme none p = true := rfl

/-! ## Art. 35: quiénes pueden contratar -/

/-- Art. 35: "Son hábiles para celebrar contratos de trabajo todos los que la
Ley reconoce con capacidad civil para obligarse. Sin embargo, los adolescentes
que han cumplido quince años de edad tienen capacidad legal para suscribir
contratos de trabajo, sin necesidad de autorización alguna". La capacidad
civil llega como dato. La regla especial es de los adolescentes, menores de
dieciocho (I-68): un adulto sin capacidad civil no puede contratar. -/
def habilParaContratar (edad : Nat) (capacidadCivil : Bool) : Bool :=
  capacidadCivil || (15 ≤ edad && edad < 18)

example : habilParaContratar 40 false = false := by decide

/-- Art. 35: los adolescentes de quince años "recibirán directamente su
remuneración". -/
def recibeDirectamenteLaRemuneracion (edad : Nat) (capacidadCivil : Bool) : Bool :=
  habilParaContratar edad capacidadCivil

/-- Desde los quince años, todo adolescente puede contratar. -/
theorem quince_anios_habil (edad : Nat) (cc : Bool) (h : 15 ≤ edad) (h' : edad < 18) :
    habilParaContratar edad cc = true := by
  simp [habilParaContratar, h, h']

/-- Bajo los quince años solo sirve la capacidad civil. -/
theorem menor_de_quince (edad : Nat) (cc : Bool) (h : edad < 15) :
    habilParaContratar edad cc = cc := by
  have : ¬ 15 ≤ edad := by omega
  simp [habilParaContratar, this]

/-- Antes de los dieciocho, sin capacidad civil, quien puede contratar es exactamente quien puede
trabajar según el Art. 134: ni la prohibición de trabajar a los menores de
quince años ni la capacidad de contratar a los quince se contradicen. -/
theorem habil_iff_no_prohibido (edad : Nat) (h : edad < 18) :
    habilParaContratar edad false = true ↔ trabajoProhibido edad = false := by
  simp [habilParaContratar, trabajoProhibido, h]

/-! ## Arts. 36 y 41: solidaridad -/

/-- Art. 36: "El empleador y sus representantes serán solidariamente
responsables en sus relaciones con el trabajador." Y: "Exceptúase de la
solidaridad señalada en el inciso anterior a las entidades que conforman el
sector público y a las empresas públicas." -/
def representanteResponde (esSectorPublicoOEmpresaPublica : Bool) : Bool :=
  !esSectorPublicoOEmpresaPublica

/-- Art. 41: "Cuando el trabajo se realice para dos o más empleadores
interesados en la misma empresa, como condueños, socios o copartícipes, ellos
serán solidariamente responsables de toda obligación para con el trabajador."
Con solidaridad se puede exigir a cualquiera la deuda entera; sin ella, solo
su cuota. -/
def exigibleAUno (solidaria : Bool) (deudaTotal cuotaPropia : Centavos) : Centavos :=
  if solidaria then deudaTotal else cuotaPropia

/-- La solidaridad nunca deja al trabajador con menos de lo que tendría sin
ella, si la cuota no excede la deuda. -/
theorem solidaridad_no_perjudica (d c : Centavos) (h : c ≤ d) :
    exigibleAUno false d c ≤ exigibleAUno true d c := by
  simp [exigibleAUno, h]

/-! ## Art. 37: regulación de los contratos -/

/-- Art. 37: "Los contratos de trabajo están regulados por las disposiciones de
este Código, aún a falta de referencia expresa y a pesar de lo que se pacte en
contrario." Si el contrato calla, rige la condición legal; si pacta menos,
rige la legal; si pacta más, rige lo pactado (Art. 4). -/
def condicionAplicable (pactado : Option Centavos) (legal : Centavos) : Centavos :=
  match pactado with
  | none => legal
  | some p => irrenunciable p legal

/-- La condición aplicable nunca baja de la legal. -/
theorem condicion_aplicable_ge_legal (p : Option Centavos) (l : Centavos) :
    l ≤ condicionAplicable p l := by
  cases p with
  | none => exact Nat.le_refl l
  | some p => simp only [condicionAplicable, irrenunciable]; exact Nat.le_max_right p l

/-- El Art. 37 aplica la misma regla que el Art. 326.2 de la Constitución. -/
theorem art37_conforme_art326 (p l : Centavos) :
    condicionAplicable (some p) l = valorEfectivo p l :=
  art4_conforme_art326 p l

/-! ## Art. 38: riesgos del trabajo -/

/-- Art. 38: "Los riesgos provenientes del trabajo son de cargo del empleador
y cuando, a consecuencia de ellos, el trabajador sufre daño personal, estará
en la obligación de indemnizarle de acuerdo con las disposiciones de este
Código, siempre que tal beneficio no le sea concedido por el Instituto
Ecuatoriano de Seguridad Social." -/
def indemnizacionDelEmpleador (indemnizacionDelCodigo : Centavos)
    (iessConcedeElBeneficio : Bool) : Centavos :=
  if iessConcedeElBeneficio then 0 else indemnizacionDelCodigo

/-- El empleador nunca paga más que la indemnización del Código. -/
theorem indemnizacion_del_empleador_le (i : Centavos) (b : Bool) :
    indemnizacionDelEmpleador i b ≤ i := by
  cases b <;> simp [indemnizacionDelEmpleador]

/-! ## Art. 39: divergencias entre las partes -/

/-- Art. 39: "En caso de divergencias entre empleador y trabajador sobre la
remuneración acordada o clase de trabajo que el segundo debe ejecutar, se
determinarán, una y otra, por la remuneración percibida y la obra o servicios
prestados durante el último mes." Y: "Si esta regla no bastare para determinar
tales particulares, se estará a la costumbre establecida en la localidad para
igual clase de trabajo." Primero el último mes; si falta, la costumbre. -/
def determinarCondicion {α : Type} (ultimoMes costumbreLocal : Option α) : Option α :=
  match ultimoMes with
  | some x => some x
  | none => costumbreLocal

theorem ultimo_mes_prima {α : Type} (x : α) (c : Option α) :
    determinarCondicion (some x) c = some x := rfl

theorem sin_ultimo_mes_rige_la_costumbre {α : Type} (c : Option α) :
    determinarCondicion none c = c := rfl

example : individualConforme (some 500) 500 = true := by decide
example : individualConforme (some 500) 499 = false := by decide
example : habilParaContratar 15 false = true := by decide
example : habilParaContratar 14 false = false := by decide
example : condicionAplicable none 700 = 700 := by decide
example : condicionAplicable (some 600) 700 = 700 := by decide

end LeyesEcuador.CodigoTrabajo
