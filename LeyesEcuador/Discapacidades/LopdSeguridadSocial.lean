import LeyesEcuador.LeySeguridadSocial.Jubilacion
import LeyesEcuador.LOSEP.CompensacionYSupresion

/-!
# Pensión por discapacidad y jubilación especial (Ley Orgánica de las Personas con Discapacidad, Arts. 102 y 103)

Autor: Daniel Sánchez

La pensión por discapacidad permanente sin aportaciones mínimas, la
jubilación especial con trescientas aportaciones (doscientas cuarenta en la
discapacidad intelectual), su monto, el beneficio por jubilación de los
servidores públicos y la mejora de la pensión por reingreso.

Los mínimos, máximos y ajustes que fija el Instituto Ecuatoriano de Seguridad
Social no están en esta ley: el modelo calcula el porcentaje y deja esos
límites fuera (I-1622).

La pensión del Art. 102 se compara con la jubilación por invalidez del Art. 186
de la Ley de Seguridad Social (`Jubilacion.lean`), y el beneficio por
jubilación del Art. 103 con el del Art. 129 de la LOSEP
(`CompensacionYSupresion.lean`).
-/

namespace LeyesEcuador.Discapacidades

/-! ## Art. 102: pensión sin aportaciones mínimas -/

/-- Art. 102: los afiliados "a quienes les sobrevenga una discapacidad
permanente total o permanente absoluta tendrán derecho a la pensión por
discapacidad sin requisito mínimo de aportaciones previas." Las aportaciones
no entran en la regla. -/
def derechoAPensionPorDiscapacidad (afiliado permanenteTotalOAbsoluta : Bool)
    (_aportaciones : Nat) : Bool :=
  afiliado && permanenteTotalOAbsoluta

/-- Con una sola aportación, la Ley de Seguridad Social niega la jubilación por
invalidez (exige sesenta) y esta ley da la pensión. -/
theorem pension_sin_las_sesenta :
    LeySeguridadSocial.invalidezEnActividad 1 1 = false ∧
      derechoAPensionPorDiscapacidad true true 1 = true := by decide

/-- Las aportaciones no cambian el derecho. -/
theorem aportaciones_irrelevantes (a p : Bool) (n m : Nat) :
    derechoAPensionPorDiscapacidad a p n = derechoAPensionPorDiscapacidad a p m := rfl

/-! ## Art. 103: jubilación especial -/

/-- Art. 103: las personas con discapacidad afiliadas "que acrediten
trescientas aportaciones, sin límite de edad, tendrán derecho a una pensión".
"En los casos de personas con discapacidad intelectual tendrán derecho a la
pensión jubilar cuando acrediten doscientas cuarenta aportaciones." -/
def aportacionesParaJubilacionEspecial (discapacidadIntelectual : Bool) : Nat :=
  if discapacidadIntelectual then 240 else 300

/-- Tiene derecho a la jubilación especial, a cualquier edad. -/
def derechoAJubilacionEspecial (discapacidadIntelectual : Bool) (aportaciones : Nat) : Bool :=
  decide (aportacionesParaJubilacionEspecial discapacidadIntelectual ≤ aportaciones)

/-- La edad no entra en la regla: con 300 aportaciones se jubila a los
cuarenta años, y con 240 si la discapacidad es intelectual. -/
example : derechoAJubilacionEspecial false 300 = true ∧
    derechoAJubilacionEspecial false 299 = false ∧
    derechoAJubilacionEspecial true 240 = true := by decide

/-- Art. 103: la pensión "será igual al sesenta y ocho punto setenta y cinco por
ciento del promedio de los cinco años de mejor remuneración básica unificada
de aportación". El 68,75 % se calcula en diezmilésimas, con redondeo hacia
abajo (I-01); el promedio llega como dato. -/
def pensionJubilacionEspecial (promedioDeLosCincoMejoresAnios : Centavos) : Centavos :=
  promedioDeLosCincoMejoresAnios * 6875 / 10000

/-- Con un promedio de US$ 1.000, la pensión es US$ 687,50. -/
example : pensionJubilacionEspecial (usd 1000) = 68750 := by decide

/-- Art. 103: los servidores públicos con discapacidad que se jubilen tienen
derecho a recibir de su empleador, "por una sola vez, cinco salarios básicos
unificados del trabajador en general por cada año de servicio en una misma
institución, contados a partir del quinto año y hasta un monto máximo de ciento
cincuenta salarios básicos unificados del trabajador en general." Desde cinco
años de servicio cuentan todos los años (I-1621). Número de salarios básicos:
es la misma función que el Art. 129 de la LOSEP. -/
abbrev salariosPorJubilacionConDiscapacidad : Nat → Nat := LOSEP.salariosPorJubilacion

/-- El beneficio en dinero, con el salario básico vigente al jubilarse. A
diferencia de la LOSEP, que usa el salario de 2015, esta ley no fija el año
(I-1621). -/
def beneficioPorJubilacionConDiscapacidad (salarioBasico : Centavos) (aniosDeServicio : Nat) :
    Centavos :=
  salariosPorJubilacionConDiscapacidad aniosDeServicio * salarioBasico

/-- El tope es de ciento cincuenta salarios básicos. -/
theorem beneficio_tope (n : Nat) : salariosPorJubilacionConDiscapacidad n ≤ 150 :=
  LOSEP.jubilacion_tope n

/-- Diez años en la misma institución con el salario de 2026: cincuenta
salarios, US$ 24.100. Con cuatro años no hay beneficio. -/
example : beneficioPorJubilacionConDiscapacidad (usd 482) 10 = usd 24100 ∧
    beneficioPorJubilacionConDiscapacidad (usd 482) 4 = 0 := by decide

/-- Art. 103: la persona jubilada que reingresa a trabajar "tendrá derecho a
una mejora en su pensión de jubilación, una vez que cese en su nuevo empleo y
haya realizado como mínimo doce aportaciones." -/
def derechoAMejoraPorReingreso (ceso : Bool) (aportacionesDelNuevoEmpleo : Nat) : Bool :=
  ceso && decide (12 ≤ aportacionesDelNuevoEmpleo)

example : derechoAMejoraPorReingreso true 12 = true ∧
    derechoAMejoraPorReingreso true 11 = false ∧
    derechoAMejoraPorReingreso false 24 = false := by decide

end LeyesEcuador.Discapacidades
