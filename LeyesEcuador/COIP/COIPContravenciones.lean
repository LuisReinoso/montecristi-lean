import LeyesEcuador.COIP.COIPTransito

/-!
# Contravenciones de tránsito de tercera a séptima clase y contravenciones generales (COIP, Arts. 388 a 397)

Autor: Daniel Sánchez

Las multas de las contravenciones de tránsito de tercera a séptima clase, en porcentaje de un
salario básico unificado, y las penas de las contravenciones de los Arts. 393 a 397.
-/

namespace LeyesEcuador.COIP

/-- Art. 388: las contravenciones de tercera clase se sancionan "con multa equivalente al cuarenta
por ciento de un salario básico unificado del trabajador en general".

Art. 389: las de cuarta clase, "con multa equivalente al treinta por ciento de un salario básico
unificado del trabajador en general".

Art. 390: las de quinta clase, "con multa equivalente al quince por ciento de un salario básico
unificado del trabajador en general".

Art. 391: las de sexta clase, "con multa equivalente al diez por ciento de un salario básico
unificado del trabajador general".

Art. 392: las de séptima clase, "con multa equivalente al cinco por ciento de un salario básico
unificado del trabajador general".

Los cinco artículos repiten: "A las o los ciclistas y peatones, en los casos que corresponda, se los
sancionará únicamente con la multa." Estas clases no restan puntos en el COIP. -/
def multaContravencionTransito : Fin 5 → Nat
  | 0 => 40
  | 1 => 30
  | 2 => 15
  | 3 => 10
  | 4 => 5

/-- La multa de la clase `c`, con `c` de 3 a 7. -/
def multaPorClase (c : Nat) : Option Nat :=
  if h : 3 ≤ c ∧ c ≤ 7 then some (multaContravencionTransito ⟨c - 3, by omega⟩) else none

/-- Las siete clases de contravenciones de tránsito, de la primera (Art. 386) a la séptima
(Art. 392), con la multa menor de cada una. La multa baja en cada clase. -/
def multasTransitoPorClase : List Nat :=
  [(primeraClase .sinLicencia).multa, (segundaClase true).multa] ++
    (List.finRange 5).map multaContravencionTransito

theorem multas_transito_bajan :
    multasTransitoPorClase = [100, 50, 40, 30, 15, 10, 5] ∧
      (multasTransitoPorClase.zip multasTransitoPorClase.tail).all (fun (a, b) => decide (b < a)) =
        true := by
  decide

/-- Con un salario básico de 482 dólares (2026), la multa de séptima clase es de 24,10 dólares. -/
example : porcentaje (multaContravencionTransito 4) 48200 = 2410 := by decide

/-- Art. 389: "Si el automotor es nuevo el conductor o propietario tendrá un plazo máximo de treinta
días para obtener la documentación correspondiente." -/
def plazoPlacasVehiculoNuevo : Nat := 30

/-- Art. 392, numeral 13: el comprador que no registre el traspaso de dominio "dentro del plazo de
treinta días, contado a partir de la fecha del respectivo contrato." -/
def traspasoTardio (diasDesdeContrato : Nat) : Bool := decide (30 < diasDesdeContrato)

example : traspasoTardio 30 = false ∧ traspasoTardio 31 = true := by decide

/-! ## Arts. 393 a 397: contravenciones generales -/

/-- Art. 393: las contravenciones de primera clase se sancionan "con trabajo comunitario de hasta
cincuenta horas o pena privativa de libertad de uno a cinco días". -/
def contravencionPrimeraClase : Rango := ⟨1, 5⟩

def horasComunitariasPrimeraClase : Nat := 50

/-- Art. 394: las de segunda clase, "con pena privativa de libertad de cinco a diez días". -/
def contravencionSegundaClase : Rango := ⟨5, 10⟩

/-- Art. 395: las de tercera clase, "con pena privativa de libertad de diez a quince días". -/
def contravencionTerceraClase : Rango := ⟨10, 15⟩

/-- Art. 396: las de cuarta clase, "con pena privativa de libertad de quince a treinta días". -/
def contravencionCuartaClase : Rango := ⟨15, 30⟩

/-- Las cuatro clases se encadenan: el máximo de una es el mínimo de la siguiente. -/
theorem clases_encadenadas :
    contravencionPrimeraClase.max = contravencionSegundaClase.min ∧
      contravencionSegundaClase.max = contravencionTerceraClase.min ∧
      contravencionTerceraClase.max = contravencionCuartaClase.min := by decide

/-- Ninguna contravención general pasa de treinta días, el máximo de las contravenciones del
Art. 19. -/
theorem contravenciones_hasta_treinta_dias :
    [contravencionPrimeraClase, contravencionSegundaClase, contravencionTerceraClase,
      contravencionCuartaClase].all (fun r => r.bienFormado && decide (r.max ≤ 30)) = true := by
  decide

/-- Art. 396, numeral 4: quien hiera o golpee a otro "causándole lesiones o incapacidad para el
trabajo, que no excedan de tres días." Es el tramo que el Art. 152 deja fuera: hasta tres días de
incapacidad no hay delito de lesiones. -/
def lesionContravencional (diasIncapacidad : Nat) : Bool := decide (diasIncapacidad ≤ 3)

theorem contravencion_o_delito (d : Nat) :
    lesionContravencional d = true ↔ lesionesPorDias d = none := by
  simp only [lesionContravencional, lesionesPorDias, decide_eq_true_eq]
  constructor
  · intro h; simp; omega
  · intro h
    by_cases h1 : d < 4
    · omega
    · by_cases h2 : d ≤ 8 <;> by_cases h3 : d ≤ 30 <;> by_cases h4 : d ≤ 90 <;> simp [h1, h2, h3, h4] at h

/-- Art. 397: la primera clase de contravenciones en escenarios deportivos se sanciona "con trabajo
comunitario de cincuenta a cien horas y prohibición de ingreso a todo escenario deportivo o de
concurrencia masiva hasta un año".

Art. 397: la segunda, con "multa del veinticinco por ciento del salario básico unificado del
trabajador en general y prohibición de ingreso a todo escenario deportivo o de concurrencia masiva
hasta un año". Su privación de libertad es de uno a diez días. -/
def horasComunitariasEscenarios : Rango := ⟨50, 100⟩

def prohibicionIngresoMaxima : Nat := anios 1

def escenariosPrivacion : Rango := ⟨1, 10⟩

def multaEscenarios : Nat := 25

/-- Las horas de trabajo comunitario de los Arts. 393 y 397 caben en el tope de ciento veinte horas
de las contravenciones (Art. 63). -/
theorem horas_contravenciones_en_tope :
    horasComunitariasPrimeraClase ≤ horasMaximasServicioComunitario .contravencion 0 ∧
      horasComunitariasEscenarios.max ≤ horasMaximasServicioComunitario .contravencion 0 := by
  decide

end LeyesEcuador.COIP
