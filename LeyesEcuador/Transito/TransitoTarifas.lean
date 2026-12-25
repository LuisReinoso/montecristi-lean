import LeyesEcuador.Constitucion.AdultosMayores
import LeyesEcuador.Discapacidades.LopdBeneficios

/-!
# Tarifas y grupos de atención prioritaria (LOTTTSV, Arts. 47, 47A, 48, 48A y 201)

Autor: Daniel Sánchez

La ley de tránsito manda tener tarifas diferenciadas, pero no fija el descuento. El de las personas con
discapacidad sale de su propia ley.
-/

namespace LeyesEcuador.Transito

open Constitucion (esAdultoMayor tieneRebaja)
open Discapacidades (tarifaDeTransporte)

/-! ## Arts. 47 y 47A: cómo se fija la tarifa -/

/-- Art. 47: la Agencia y los GAD "realizarán cada cuatro años los estudios de costos reales de mercado,
que permitirán establecer los ajustes tarifarios". Antes de la reforma de 2026 eran cada dos. Años desde
el último estudio. -/
def tocaEstudioDeCostos (aniosDesdeElUltimo : Nat) : Bool := decide (4 ≤ aniosDesdeElUltimo)

/-- Art. 47A: la tarifa "se sustentará obligatoriamente en estudios técnicos de costos de operación", con
una metodología nacional "que será de obligatorio cumplimiento." Un GAD no puede fijar una tarifa sin las
dos cosas. -/
def fijacionValida (conEstudioTecnico siguioLaMetodologiaNacional : Bool) : Bool :=
  conEstudioTecnico && siguioLaMetodologiaNacional

/-! ## Arts. 48 y 201: quién tiene tarifa diferenciada -/

/-- Los rasgos del pasajero que miran los Arts. 48 y 201. -/
structure Pasajero where
  edad : Nat
  discapacidad : Bool
  embarazada : Bool
  estudiante : Bool
  deriving DecidableEq, Repr

/-- Art. 48: "En el transporte terrestre, gozarán de atención preferente de calidad y calidez las
personas con discapacidad, adultos mayores de 65 años de edad, mujeres embarazadas, niñas, niños y
adolescentes". Los de 65 años cumplidos ya entran, como en el Art. 36 de la Constitución (I-2215). -/
def atencionPreferente (p : Pasajero) : Bool :=
  p.discapacidad || esAdultoMayor p.edad || p.embarazada || decide (p.edad < 18)

/-- Art. 48: "Se establecerá un sistema de tarifas diferenciadas en beneficio de niñas, niños y
adolescentes, personas con discapacidad, adultas y adultos mayores." -/
def tarifaDiferenciada (p : Pasajero) : Bool :=
  p.discapacidad || esAdultoMayor p.edad || decide (p.edad < 18)

/-- Art. 201: el usuario tiene derecho a que "se respete las tarifas aprobadas, en especial la de los
niños, estudiantes, adultos mayores de 65 años de edad y personas con discapacidad". -/
def tarifaEspecialPorRespetar (p : Pasajero) : Bool :=
  p.discapacidad || esAdultoMayor p.edad || decide (p.edad < 18) || p.estudiante

/-- Toda tarifa diferenciada viene con atención preferente. Al revés no: la mujer embarazada tiene
atención preferente y paga completo. -/
theorem diferenciada_implica_preferente (p : Pasajero) (h : tarifaDiferenciada p = true) :
    atencionPreferente p = true := by
  simp only [tarifaDiferenciada, atencionPreferente, Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h <;> simp [h]

example : atencionPreferente ⟨30, false, true, false⟩ = true ∧
    tarifaDiferenciada ⟨30, false, true, false⟩ = false := by decide

/-- La diferencia entre los Arts. 48 y 201 es el estudiante adulto: el Art. 201 le protege una tarifa que
el Art. 48 ya no manda crear. -/
theorem estudiante_adulto_es_la_diferencia (p : Pasajero) :
    (tarifaEspecialPorRespetar p = true ∧ tarifaDiferenciada p = false) ↔
      (p.estudiante = true ∧ tarifaDiferenciada p = false) := by
  simp only [tarifaEspecialPorRespetar, tarifaDiferenciada]
  cases p.discapacidad <;> cases esAdultoMayor p.edad <;> cases decide (p.edad < 18) <;>
    cases p.estudiante <;> decide

example : tarifaEspecialPorRespetar ⟨20, false, false, true⟩ = true ∧
    tarifaDiferenciada ⟨20, false, false, true⟩ = false := by decide

/-- La rebaja en el transporte de los adultos mayores viene de la Constitución (Art. 37.4), también cuando
el servicio es privado. -/
theorem rebaja_constitucional_del_adulto_mayor (p : Pasajero) (h : 65 ≤ p.edad) :
    tarifaDiferenciada p = true ∧ tieneRebaja .transportePrivado = true := by
  refine ⟨?_, rfl⟩
  have : esAdultoMayor p.edad = true := decide_eq_true h
  simp [tarifaDiferenciada, this]

/-! ## Cuánto se paga -/

/-- Art. 48: el Directorio de la Agencia "determinará los parámetros, la forma y el procedimiento para su
implementación." La tarifa de cada grupo es dato, salvo la de las personas con discapacidad, que la Ley
Orgánica de las Personas con Discapacidad (Art. 87) fija en la mitad.

Si una persona está en varios grupos paga la menor de sus tarifas (I-2216). `diferenciada` es la que fijó
la autoridad. -/
def pasaje (p : Pasajero) (regular diferenciada : Nat) : Nat :=
  if p.discapacidad then min diferenciada (tarifaDeTransporte regular)
  else if tarifaDiferenciada p then min diferenciada regular
  else regular

/-- Sea cual sea la tarifa que apruebe la autoridad, la persona con discapacidad paga a lo sumo la
mitad. -/
theorem discapacidad_a_lo_sumo_la_mitad (p : Pasajero) (r d : Nat) (h : p.discapacidad = true) :
    2 * pasaje p r d ≤ r := by
  have hm := Discapacidades.transporte_mitad r
  simp only [pasaje, h, ite_true]
  have : min d (tarifaDeTransporte r) ≤ tarifaDeTransporte r := Nat.min_le_right _ _
  exact Nat.le_trans (Nat.mul_le_mul_left 2 this) hm

/-- La ley de tránsito sola no garantiza ningún porcentaje: una tarifa «diferenciada» igual a la regular
deja al adulto mayor pagando completo. -/
theorem sin_porcentaje_en_la_ley (r : Nat) : pasaje ⟨70, false, false, false⟩ r r = r := by
  show min r r = r
  exact Nat.min_self r

/-- Con un pasaje urbano de US$ 0,45 y una tarifa diferenciada de US$ 0,30, el estudiante de quince años
paga 30 centavos y la persona con discapacidad, 22. -/
example : pasaje ⟨15, false, false, true⟩ 45 30 = 30 ∧ pasaje ⟨40, true, false, false⟩ 45 30 = 22 := by
  decide

/-- Art. 48: la compensación por las tarifas diferenciadas no será subsidiada "por la administración
pública, sino que se deberán incluir dentro de los estudios tarifarios correspondientes a cada modalidad."
El descuento de unos lo pagan los demás pasajeros. Tarifa completa que cubre `costo` con `completos`
pasajeros de tarifa completa y `medios` que pagan la mitad, redondeada hacia arriba. No cuenta el centavo
que se pierde al partir una tarifa impar. -/
def tarifaCompletaQueCubre (costo completos medios : Nat) : Nat :=
  (2 * costo + (2 * completos + medios) - 1) / (2 * completos + medios)

/-- La tarifa calculada recauda al menos el costo. -/
theorem cubre_el_costo (k c m : Nat) (h : 0 < 2 * c + m) :
    2 * k ≤ tarifaCompletaQueCubre k c m * (2 * c + m) := by
  unfold tarifaCompletaQueCubre
  generalize 2 * c + m = n at h ⊢
  have h1 := Nat.div_add_mod (2 * k + n - 1) n
  have h2 := Nat.mod_lt (2 * k + n - 1) h
  rw [Nat.mul_comm] at h1
  omega

/-- Con un costo de US$ 45 por viaje, cien pasajeros completos pagan 45 centavos; si veinte pagan la mitad,
los otros ochenta pagan 50. -/
example : tarifaCompletaQueCubre 4500 100 0 = 45 ∧ tarifaCompletaQueCubre 4500 80 20 = 50 := by decide

/-! ## Art. 48A: identificación del vehículo -/

/-- Art. 48A: la autoridad emite "gratuitamente la identificación de los vehículos para el uso y traslado
de personas con discapacidad", que reemplaza al salvoconducto "siempre que su conductor o acompañante sea
la persona con discapacidad." -/
def distintivoSirve (distintivoEmitido viajaLaPersonaConDiscapacidad : Bool) : Bool :=
  distintivoEmitido && viajaLaPersonaConDiscapacidad

end LeyesEcuador.Transito
