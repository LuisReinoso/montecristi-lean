import LeyesEcuador.CodigoCivil.CivilPago
import LeyesEcuador.CodigoCivil.CivilExtincion

/-!
# Mandato y comodato (Código Civil, Arts. 2020 a 2098)

Autor: Daniel Sánchez

> El comodatario está obligado a emplear el mayor cuidado en la conservación de
> la cosa, y responde hasta de la culpa levísima.

Los montos están en centavos y se redondean hacia abajo (I-01). Las tasas van
en centésimas de punto porcentual, como en el módulo del mutuo.

Lean prueba que la culpa de que responde el comodatario según a quién aprovecha
el contrato (Arts. 2081 y 2082) es la regla general del Art. 1563, que el
comodato se prueba por testigos aunque pase de los ochenta dólares del Art. 1726
(Art. 2078) y que el mandatario nunca entrega menos de lo que el mandante
designó ni se queda con el mayor beneficio (Art. 2051).
-/

namespace LeyesEcuador.CodigoCivil.Mandato

open LeyesEcuador.CodigoCivil

/-! ## Arts. 2050, 2051 y 2060: lo que el mandatario debe al mandante -/

/-- Art. 2051: el mandatario puede obtener mayor beneficio, pero "Se le prohíbe
apropiarse lo que exceda al beneficio o minore el gravamen designados en el
mandato. Por el contrario, si negociare con menos beneficio o más gravamen que
el designado en el mandato, le será imputable la diferencia." Lo que debe
entregar, dado lo designado y lo obtenido. -/
def debeEntregar (designado obtenido : Nat) : Nat := max designado obtenido

theorem no_menos_que_lo_designado (d o : Nat) : d ≤ debeEntregar d o := Nat.le_max_left d o

theorem no_se_queda_el_exceso (d o : Nat) : o ≤ debeEntregar d o := Nat.le_max_right d o

/-- Diferencia que se le imputa si negoció peor. -/
def diferenciaImputable (designado obtenido : Nat) : Nat := designado - obtenido

theorem entrega_lo_obtenido_mas_la_diferencia (d o : Nat) :
    debeEntregar d o = o + diferenciaImputable d o := by
  simp only [debeEntregar, diferenciaImputable]
  omega

/-- Art. 2050: "Colocándolos a mayor interés que el designado por el mandante,
deberá abonárselo íntegramente, salvo que se le haya autorizado para apropiarse
el exceso." Si la colocó a menos, "le será imputable la diferencia" (Art. 2051).
Tasa que se abona al mandante. -/
def tasaParaElMandante (designada obtenida : Nat) (autorizadoAApropiarse : Bool) : Nat :=
  if autorizadoAApropiarse then designada else max designada obtenida

example : tasaParaElMandante 800 600 false = 800 ∧ tasaParaElMandante 800 900 false = 900 ∧
    tasaParaElMandante 800 900 true = 800 := by decide

/-- Art. 2060: "Debe al mandante los intereses corrientes de los dineros de éste
que haya empleado en utilidad propia." -/
def interesesPorUsoPropio (dinero tasaCorriente anios : Nat) : Nat :=
  interesSimple dinero tasaCorriente anios

/-! ## Arts. 2078, 2081 y 2082: comodato -/

/-- Art. 2078: "El contrato de comodato podrá probarse por testigos, cualquiera
que sea el valor de la cosa prestada." Es una excepción de las del Art. 1728. -/
def comodatoAdmiteTestigos (valor : Nat) : Bool := Extincion.admiteTestigos valor false true

theorem comodato_siempre_por_testigos (v : Nat) : comodatoAdmiteTestigos v = true := by
  simp [comodatoAdmiteTestigos, Extincion.admiteTestigos]

/-- Art. 2081: responde "hasta de la culpa levísima". Art. 2082: "si el comodato
fuere en pro de ambas partes, no se extenderá la responsabilidad del
comandatario sino hasta la culpa leve; y si en pro del comodante, sólo hasta la
culpa lata." -/
def culpaDelComodatario : Pago.Utilidad → Pago.Culpa
  | .soloAlDeudor => .levisima
  | .reciproca => .leve
  | .soloAlAcreedor => .lata

/-- El comodatario es el deudor de la restitución: su culpa sigue el Art. 1563. -/
theorem comodato_como_regla_general (u : Pago.Utilidad) :
    culpaDelComodatario u = Pago.culpaDeQueResponde u := by
  cases u <;> rfl

/-! ## Arts. 2083, 2097 y 2098: restitución y precario -/

/-- Art. 2083: "podrá exigirse la restitución aún antes del tiempo estipulado, en
tres casos". Numeral 1: "Si muere el comodatario, a menos que la cosa haya sido
prestada para un servicio particular que no pueda diferirse o suspenderse";
numeral 2: "Si sobreviene al comodante una necesidad imprevista y urgente de la
cosa"; numeral 3: "Si ha terminado o no tiene lugar el servicio para el cual se
ha prestado la cosa." -/
def restitucionExigible (vencioElTiempo murioElComodatario servicioInaplazable necesidadUrgente
    servicioTerminado : Bool) : Bool :=
  vencioElTiempo || (murioElComodatario && !servicioInaplazable) || necesidadUrgente ||
    servicioTerminado

/-- Art. 2098: "Se entiende precario cuando no se presta la cosa para un servicio
particular, ni se fija tiempo para su restitución." Art. 2097: también si "el
comodante se reserva la facultad de pedir la restitución de la cosa prestada, en
cualquier tiempo." -/
def esPrecario (paraServicioParticular tiempoFijado reservaDeRestitucion : Bool) : Bool :=
  reservaDeRestitucion || (!paraServicioParticular && !tiempoFijado)

end LeyesEcuador.CodigoCivil.Mandato
