import LeyesEcuador.Constitucion.Trabajo
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Salario mínimo y política salarial (Código del Trabajo, Arts. 81, 118, 122, 123, 127, 128 y 130 a 133.1)

Autor: Daniel Sánchez

El piso del salario (Art. 81 contra el Art. 326.2 de la Constitución), cómo se
fijan las remuneraciones cuando el Consejo Nacional de Trabajo y Salarios no
llega a consenso (Art. 118), las comisiones sectoriales, la prohibición de
indexar al salario básico (Art. 130), el salario mínimo vital de US$ 4,00
(Art. 133) y el límite a las brechas salariales (Art. 133.1).

El salario básico de cada año es un dato y está en
`Acuerdos/SalarioBasico.lean`. Los Arts. 117, 119 a 121, 124 a 126 y 129 solo
dicen quién fija o quién propone, sin una regla que se pueda calcular.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 81: estipulación de sueldos y salarios -/

/-- Art. 81, inciso 1: "Los sueldos y salarios se estipularán libremente, pero
en ningún caso podrán ser inferiores a los mínimos legales, de conformidad con
lo prescrito en el artículo 117 de este Código." -/
def sueldoPactadoValido (pactado minimoLegal : Centavos) : Bool :=
  minimoLegal ≤ pactado

/-- Lo que rige: lo pactado si respeta el mínimo, y si no, el mínimo. -/
def sueldoQueRige (pactado minimoLegal : Centavos) : Centavos :=
  max pactado minimoLegal

/-- El Art. 81 es la misma regla que el Art. 326.2 de la Constitución: lo que
rige es el valor efectivo. -/
theorem art81_conforme_art326 (pactado minimoLegal : Centavos) :
    sueldoQueRige pactado minimoLegal = valorEfectivo pactado minimoLegal := by
  simp only [sueldoQueRige, valorEfectivo, Nat.max_def, Centavos]
  split <;> split <;> omega

/-- Un sueldo pactado válido rige tal cual. -/
theorem sueldo_valido_rige (pactado minimoLegal : Centavos)
    (h : sueldoPactadoValido pactado minimoLegal = true) :
    sueldoQueRige pactado minimoLegal = pactado := by
  have h' : minimoLegal ≤ pactado := of_decide_eq_true h
  simp only [sueldoQueRige, Nat.max_def, Centavos] at h' ⊢
  split <;> omega

/-- Los ingresos de una persona trabajadora que el Art. 81 distingue. -/
inductive Ingreso where
  | salarioBasico
  | extraordinariasYSuplementarias
  | comisiones
  | participacionEnBeneficios
  | fondosDeReserva
  | utilidades
  | viaticosOcasionales
  | remuneracionesAdicionales
  | otraRetribucionNormal
  deriving Repr, DecidableEq

/-- Art. 81, inciso 2: "Se entiende por Salario Básico la retribución
económica mínima que debe recibir una persona por su trabajo de parte de su
empleador, el cual forma parte de la remuneración y no incluye aquellos
ingresos en dinero, especie o en servicio, que perciba por razón de trabajos
extraordinarios y suplementarios, comisiones, participación en beneficios, los
fondos de reserva, el porcentaje legal de utilidades, los viáticos o subsidios
ocasionales, las remuneraciones adicionales, ni ninguna otra retribución que
tenga carácter normal o convencional y todos aquellos que determine la Ley." -/
def cuentaParaSalarioBasico : Ingreso → Bool
  | .salarioBasico => true
  | _ => false

/-- Lo que cuenta para el salario básico dentro de una lista de ingresos. -/
def totalQueCuentaParaElBasico (ingresos : List (Ingreso × Centavos)) : Centavos :=
  ((ingresos.filter (fun p => cuentaParaSalarioBasico p.1)).map (·.2)).sum

/-- Se cumple el salario básico si lo que cuenta llega al básico. -/
def cumpleSalarioBasico (salarioBasico : Centavos)
    (ingresos : List (Ingreso × Centavos)) : Bool :=
  salarioBasico ≤ totalQueCuentaParaElBasico ingresos

/-- Un ingreso que no es salario básico no ayuda a completarlo. -/
theorem otros_ingresos_no_completan (i : Ingreso) (x : Centavos)
    (ingresos : List (Ingreso × Centavos)) (h : cuentaParaSalarioBasico i = false) :
    totalQueCuentaParaElBasico ((i, x) :: ingresos) =
      totalQueCuentaParaElBasico ingresos := by
  simp [totalQueCuentaParaElBasico, h]

/-- US$ 300,00 de sueldo más US$ 400,00 de comisiones no cumplen el básico de
2026. -/
example : cumpleSalarioBasico (usd 482)
    [(.salarioBasico, usd 300), (.comisiones, usd 400)] = false := by decide

example : cumpleSalarioBasico (usd 482)
    [(.salarioBasico, usd 482), (.comisiones, usd 400)] = true := by decide

/-- El básico de 2026 que fija el acuerdo ministerial. -/
example : Acuerdos.salarioBasico 2026 = some (usd 482) := rfl

/-! ## Art. 118: fijación de remuneraciones -/

/-- Art. 118, inciso 2: "Respecto de la fijación de remuneraciones, si el
Consejo Nacional del Trabajo y Salarios no adoptare una resolución por
consenso en la reunión que convocada para el efecto, se auto convocará para
una nueva reunión que tendrá lugar a más tardar dentro de los cinco días
hábiles siguientes; si aún en ella no se llegare al consenso, el Ministro del
Trabajo los fijará en un porcentaje de incremento equivalente al índice de
precios al consumidor proyectado, establecido por la entidad pública autorizada
para el efecto."

Los incrementos se miden en centésimas de punto porcentual (255 es 2,55 %),
para no usar decimales (I-100). -/
def incrementoFijado (primeraReunion segundaReunion : Option Nat)
    (ipcProyectado : Nat) : Nat :=
  match primeraReunion with
  | some x => x
  | none =>
    match segundaReunion with
    | some y => y
    | none => ipcProyectado

/-- La segunda reunión es dentro de los cinco días hábiles siguientes. -/
def segundaReunionEnPlazo (diasHabiles : Nat) : Bool := diasHabiles ≤ 5

/-- Remuneración después de un incremento en centésimas de punto porcentual,
redondeada hacia abajo (I-01). -/
def remuneracionReajustada (actual : Centavos) (centesimas : Nat) : Centavos :=
  actual + actual * centesimas / 10000

/-- Sin consenso en ninguna reunión, el incremento es el IPC proyectado. -/
theorem sin_consenso_rige_el_ipc (ipc : Nat) :
    incrementoFijado none none ipc = ipc := rfl

/-- Con consenso en la primera reunión, no hay segunda reunión ni IPC. -/
theorem consenso_primera_reunion (x : Nat) (s : Option Nat) (ipc : Nat) :
    incrementoFijado (some x) s ipc = x := rfl

/-- Nadie queda con menos remuneración tras un incremento. -/
theorem reajuste_no_baja (actual : Centavos) (c : Nat) :
    actual ≤ remuneracionReajustada actual c := by
  simp only [remuneracionReajustada, Centavos]
  omega

example : remuneracionReajustada (usd 470) 0 = usd 470 := by decide
example : remuneracionReajustada (usd 400) 500 = usd 420 := by decide

/-- Salario básico de 2027 que el Decreto Ejecutivo 538 (R.O.-3S. 419, 30-XI-2026) dispone fijar por
acuerdo ministerial. Ese acuerdo no estaba en el Registro Oficial hasta el 24-XII-2026, así que
`Acuerdos.salarioBasico` todavía no tiene el dato de 2027. -/
def salarioBasicoDispuesto2027 : Centavos := usd 500

/-- Art. 118, inciso 2: sin consenso en ninguna de las dos reuniones, pasar de US$ 482 a US$ 500 pide un
índice de precios proyectado de al menos 3,74 %. -/
theorem quinientos_sin_consenso_pide_374 (ipc : Nat) :
    salarioBasicoDispuesto2027 ≤ remuneracionReajustada (usd 482) (incrementoFijado none none ipc) ↔
      374 ≤ ipc := by
  simp only [salarioBasicoDispuesto2027, remuneracionReajustada, incrementoFijado, usd, Centavos]
  omega

/-- Con el 2,2 % de inflación que el decreto prevé para 2027, el salario básico sin consenso sería
US$ 492,60. El modelo no dice si hubo consenso. -/
example : remuneracionReajustada (usd 482) (incrementoFijado none none 220) = 49260 := by decide

/-! ## Art. 122: comisiones sectoriales -/

/-- Quién nombra a cada vocal de la comisión sectorial. -/
inductive Vocal where
  | ministerio
  | empleadores
  | trabajadores
  deriving Repr, DecidableEq

/-- Art. 122, inciso 1: las comisiones sectoriales "estarán integradas de la
siguiente manera: a) Un vocal nombrado por el Ministro de Trabajo y Empleo,
quien las presidirá; b) Un vocal nombrado en representación de los
empleadores; y, c) Un vocal que represente a los trabajadores." -/
def comisionSectorialValida (vocales : List Vocal) : Bool :=
  vocales.length == 3 && vocales.count .ministerio == 1 &&
    vocales.count .empleadores == 1 && vocales.count .trabajadores == 1

/-- En una comisión válida, empleadores y trabajadores pesan lo mismo. -/
theorem comision_paritaria (vs : List Vocal)
    (h : comisionSectorialValida vs = true) :
    vs.count .empleadores = vs.count .trabajadores := by
  simp only [comisionSectorialValida, Bool.and_eq_true, beq_iff_eq] at h
  omega

example : comisionSectorialValida [.ministerio, .empleadores, .trabajadores] = true := by
  decide
example : comisionSectorialValida [.ministerio, .empleadores, .empleadores] = false := by
  decide

/-! ## Art. 123: convocatoria a las comisiones sectoriales -/

/-- Art. 123, inciso 3: "las comisiones realizarán su trabajo orientado a
revisar los sueldos y salarios básicos y remuneración básica mínima unificada
de la respectiva rama de actividad." Lo hacen "Durante los tres meses
posteriores a la convocatoria efectuada por el". -/
def mesesDeTrabajoDeLaComision : Nat := 3

/-- Art. 123, inciso 3: "Concluido el estudio y las investigaciones o vencido
el plazo antes anotado, remitirá su informe técnico para conocimiento del".
Meses desde la convocatoria hasta el informe: cuando concluye el estudio, o
tres meses si no concluye antes. -/
def mesesHastaElInforme (concluyeElEstudioEn : Option Nat) : Nat :=
  min (concluyeElEstudioEn.getD mesesDeTrabajoDeLaComision) mesesDeTrabajoDeLaComision

/-- El informe nunca pasa de los tres meses. -/
theorem informe_en_tres_meses (c : Option Nat) : mesesHastaElInforme c ≤ 3 := by
  simp only [mesesHastaElInforme, mesesDeTrabajoDeLaComision]
  exact Nat.min_le_right _ _

/-! ## Art. 127: recurso de apelación -/

/-- Art. 127: "Si las resoluciones de la comisión no fueren tomadas por
unanimidad, los miembros no conformes podrán apelar de ellas, en el término de
tres días ante el" Consejo. Solo hay apelación si no hubo unanimidad y se
apela dentro de los tres días. -/
def apelacionAdmisible (hubUnanimidad : Bool) (diasDesdeLaResolucion : Nat) : Bool :=
  !hubUnanimidad && diasDesdeLaResolucion ≤ 3

example : apelacionAdmisible false 3 = true := by decide
example : apelacionAdmisible false 4 = false := by decide
example : apelacionAdmisible true 1 = false := by decide

/-! ## Art. 133: salario mínimo vital general -/

/-- Art. 133: "Mantiénese, exclusivamente para fines referenciales, el salario
mínimo vital general de cuatro dólares de los Estados Unidos de América (US $
4.00), el que se aplica para el cálculo y determinación de sueldos y salarios
indexados de los trabajadores públicos y privados mediante leyes especiales y
convenios individuales colectivos; sanciones o multas; impuestos y tasas;
cálculo de la jubilación patronal; o, para la aplicación de cualquier
disposición legal o reglamentaria en la que se haga referencia a este tipo de
salario." -/
def salarioMinimoVitalGeneral : Centavos := usd 4

theorem salario_minimo_vital_cuatro_dolares : salarioMinimoVitalGeneral = 400 := rfl

/-- El salario mínimo vital es referencial: está muy por debajo del básico de
2026 (US$ 482). -/
theorem vital_menor_que_basico_2026 :
    salarioMinimoVitalGeneral < usd 482 := by decide

/-! ## Art. 128: sanción a quien no exhibe su contabilidad -/

/-- Art. 128, literal a): quien no exhibe la contabilidad ni presenta los datos
"será sancionada con multa del veinticinco al ciento por ciento del salario
mínimo vital a juicio del Subsecretario de Trabajo, hasta conseguir su
presentación." La multa va de US$ 1,00 a US$ 4,00. -/
def multaPorNoExhibirValida (multa : Centavos) : Bool :=
  porcentaje 25 salarioMinimoVitalGeneral ≤ multa &&
    multa ≤ porcentaje 100 salarioMinimoVitalGeneral

theorem multa_no_exhibir_entre_1_y_4_dolares (m : Nat)
    (h : multaPorNoExhibirValida m = true) : usd 1 ≤ m ∧ m ≤ usd 4 := by
  simp only [multaPorNoExhibirValida, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [porcentaje, salarioMinimoVitalGeneral, usd, Centavos] at h ⊢
  omega

/-! ## Art. 130: prohibición de indexación -/

/-- Referentes con los que se podría indexar un ingreso. -/
inductive Referente where
  | sueldoOBasicaMinimaUnificada
  | salarioSectorialUnificado
  | salarioMinimoVital
  | otro
  deriving Repr, DecidableEq

/-- Art. 130: "Prohíbese establecer el sueldo o remuneración básica mínima
unificada o el salario sectorial unificado como referentes para cuantificar o
reajustar toda clase de ingreso de los trabajadores públicos o privados,
siendo nula cualquier indexación con estas referencias." Solo esos referentes
quedan prohibidos; el salario mínimo vital del Art. 133 se mantiene (I-97). -/
def indexacionValida : Referente → Bool
  | .sueldoOBasicaMinimaUnificada => false
  | .salarioSectorialUnificado => false
  | _ => true

theorem indexar_al_basico_es_nulo :
    indexacionValida .sueldoOBasicaMinimaUnificada = false := rfl

theorem indexar_al_vital_vale :
    indexacionValida .salarioMinimoVital = true := rfl

/-! ## Arts. 131 y 132: unificación salarial -/

/-- Art. 132: "congelase los valores correspondientes a la compensación por el
incremento del costo de vida y a la bonificación complementaria mensualizada,
al 1 de enero del año 2000, esto es, doce dólares (US $ 12.00) y veintiocho
dólares de los Estados Unidos de América (US $ 28.00), respectivamente." -/
def compensacionPorCostoDeVida : Centavos := usd 12

def bonificacionComplementaria : Centavos := usd 28

/-- Art. 132: "Prohíbese expresamente la revisión e incremento de la
bonificación complementaria y de la compensación por el incremento del costo de
vida, y prohíbese el establecimiento de cualquier otro sueldo o remuneración
adicional." -/
def revisionPermitida : Bool := false

/-- Art. 131: los dos componentes, "cuya suma a la fecha es de cuarenta dólares
de los Estados Unidos de América (US $ 40) mensuales". Las cifras del
Art. 132 suman lo que dice el Art. 131. -/
theorem componentes_suman_cuarenta :
    compensacionPorCostoDeVida + bonificacionComplementaria = usd 40 := by decide

/-! ## Art. 133.1: límites a brechas remunerativas -/

/-- Art. 133.1: "El ministerio rector del trabajo para establecer la
remuneración máxima de los gerentes generales o altos directivos tomará en
cuenta el monto resultante de multiplicar la remuneración más baja percibida
dentro de la respectiva empresa, por el valor que establezca anualmente." -/
def remuneracionMaximaDeDirectivos (masBaja multiplo : Nat) : Centavos :=
  masBaja * multiplo

/-- Art. 133.1: "El exceso del límite de remuneraciones que establezca el
Ministerio rector del trabajo no será deducible para efectos del pago del
Impuesto a la Renta, conforme lo establecido en el numeral 1 del artículo 28
del Reglamento para la Aplicación de la Ley de Régimen Tributario Interno." -/
def excesoNoDeducible (pagada limite : Centavos) : Centavos := pagada - limite

/-- Lo deducible es lo pagado hasta el límite. -/
def valorDeducible (pagada limite : Centavos) : Centavos := min pagada limite

/-- Lo deducible y el exceso suman lo pagado. -/
theorem deducible_mas_exceso (pagada limite : Nat) :
    valorDeducible pagada limite + excesoNoDeducible pagada limite = pagada := by
  show min pagada limite + (pagada - limite) = pagada
  omega

/-- Dentro del límite no hay exceso. -/
theorem dentro_del_limite_sin_exceso (pagada limite : Nat) (h : pagada ≤ limite) :
    excesoNoDeducible pagada limite = 0 := by
  show pagada - limite = 0
  omega

example : excesoNoDeducible (usd 10000) (remuneracionMaximaDeDirectivos (usd 482) 25) = 0 := by
  decide
example : excesoNoDeducible (usd 10000) (remuneracionMaximaDeDirectivos (usd 482) 10)
    = usd 10000 - usd 4820 := by decide

end LeyesEcuador.CodigoTrabajo
