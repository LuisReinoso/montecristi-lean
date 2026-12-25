import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.AtencionPrioritaria
import LeyesEcuador.CodigoTrabajo.ObligacionesEmpleador
import LeyesEcuador.CodigoTrabajo.Terminacion
import LeyesEcuador.CodigoTrabajo.DespidoIneficaz
import LeyesEcuador.CodigoTrabajo.Maternidad
import LeyesEcuador.CodigoTrabajo.TransporteAgricolaDiscapacidad
import LeyesEcuador.LOSEP.MovilidadYOcasionales
import LeyesEcuador.LOSEP.CompensacionYSupresion
import LeyesEcuador.LOSEP.Licencias
import LeyesEcuador.Discapacidades.LopdCalificacion

/-!
# Inclusión laboral (Ley Orgánica de las Personas con Discapacidad, Arts. 52, 53, 54, 56, 57 y 58)

Autor: Daniel Sánchez

El cupo de inclusión laboral, el tope de las personas sustitutas dentro del
cupo, la deducción del impuesto a la renta por quienes pasan del cupo, la
indemnización por despido injustificado y los permisos.

La misma regla del cupo está en otras dos leyes, y aquí se prueba su relación:

* Código del Trabajo, Art. 42, numeral 33: desde su quinto año pide lo mismo
  que esta ley (`cuota_igual_codigo`).
* LOSEP, Art. 64: obliga desde "más de veinte y cinco" servidores. Con
  exactamente veinticinco la LOSEP no obliga y esta ley sí.

El Art. 195.3 del Código del Trabajo todavía remite a la ley de 2012 para la
indemnización por despido de una persona con discapacidad. La regla vigente
es la del Art. 56 de esta ley.

Defectos del texto vigente:

* Art. 57 da dos horas diarias de cuidado por una persona con "discapacidad
  severa" y el Art. 58 por una con discapacidad "grave, muy grave o
  completa". "Severa" no es uno de los niveles del Art. 108 (I-1611).
* Art. 53: con menos de cien trabajadores ninguna persona sustituta cuenta
  para el cupo (`sustitutas_no_cuentan_bajo_cien`), porque el tope es la
  cuarta parte del cuatro por ciento (I-1605).

Las lecturas que el texto no fija son I-1605 a I-1611 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.Discapacidades

open Constitucion

/-! ## Art. 52: cupo del cuatro por ciento -/

/-- Art. 52: "La o el empleador público o privado que cuente con un número
mínimo de veinticinco trabajadores está obligado a contratar, un mínimo de
cuatro por ciento de personas con discapacidad". -/
def obligadoAlCupo (trabajadores : Nat) : Bool := 25 ≤ trabajadores

/-- Personas que hacen falta para llegar al cuatro por ciento de `base`. -/
def minimoDelCupo (base : Nat) : Nat := (4 * base + 99) / 100

/-- Llegar al cuatro por ciento sin redondear es tener al menos
`minimoDelCupo` personas. -/
theorem alMenos_cuatro_iff (c base : Nat) :
    alMenos 4 100 c base = decide (minimoDelCupo base ≤ c) := by
  unfold alMenos minimoDelCupo
  by_cases h : base * 4 ≤ c * 100
  · have : (4 * base + 99) / 100 ≤ c := by omega
    simp [h, this]
  · have : ¬ (4 * base + 99) / 100 ≤ c := by omega
    simp [h, this]

example : minimoDelCupo 25 = 1 := by decide
example : minimoDelCupo 26 = 2 := by decide
example : minimoDelCupo 100 = 4 := by decide

/-- Art. 53: "Las personas en calidad de sustitutas podrán formar parte del
porcentaje de cumplimiento de la cuota de inclusión laboral. Los empleadores
no podrán contratar más del veinticinco por ciento del porcentaje legal
establecido como cuota laboral." La cuarta parte del cuatro por ciento es el
uno por ciento de la base; las sustitutas que pasan de ese tope no cuentan
(I-1605). -/
def sustitutasComputables (base sustitutas : Nat) : Nat := min sustitutas (base / 100)

/-- Art. 52: "Para efectos del cálculo del porcentaje de inclusión laboral se
excluirán todos aquellos contratos que la Ley de la materia no establezca de
naturaleza estable o permanente." `trabajadores` son todos, para el umbral de
veinticinco; `base` son los contratos estables o permanentes, para el
porcentaje; `conDiscapacidad` y `sustitutas` son las personas con contrato
estable (I-1606). Se exige el cuatro por ciento sin redondear (I-1605). -/
def cumpleCupo (trabajadores base conDiscapacidad sustitutas : Nat) : Bool :=
  !obligadoAlCupo trabajadores
    || alMenos 4 100 (conDiscapacidad + sustitutasComputables base sustitutas) base

/-- Con menos de cien trabajadores estables, ninguna sustituta cuenta. -/
theorem sustitutas_no_cuentan_bajo_cien {base : Nat} (h : base < 100) (s : Nat) :
    sustitutasComputables base s = 0 := by
  have : base / 100 = 0 := Nat.div_eq_of_lt h
  simp [sustitutasComputables, this]

/-- Las sustitutas nunca cubren más de la cuarta parte del cupo. -/
theorem sustitutas_cuarta_parte (base s : Nat) :
    4 * sustitutasComputables base s * 100 ≤ 4 * base := by
  unfold sustitutasComputables
  have := Nat.min_le_right s (base / 100)
  have := Nat.div_mul_le_self base 100
  omega

/-- Con 200 trabajadores estables hacen falta ocho personas; dos pueden ser
sustitutas, la tercera ya no cuenta. -/
example : cumpleCupo 200 200 6 2 = true := by decide
example : cumpleCupo 200 200 5 3 = false := by decide

/-- Con 50 trabajadores, dos personas con discapacidad; una sustituta no
reemplaza a ninguna. -/
example : cumpleCupo 50 50 2 0 = true := by decide
example : cumpleCupo 50 50 1 1 = false := by decide

/-- Los contratos que no son estables no cuentan en la base: con 30
trabajadores, de los cuales 20 son estables, basta una persona. -/
example : cumpleCupo 30 20 1 0 = true := by decide

/-! ## Relación con el Código del Trabajo y la LOSEP -/

/-- Desde el quinto año del Art. 42, numeral 33, del Código del Trabajo, y sin
contratos temporales ni sustitutas, el Código y el Art. 52 piden lo mismo. El
Código pide además "al menos, a una persona", que el cuatro por ciento ya
asegura desde veinticinco trabajadores. -/
theorem cuota_igual_codigo (a total c : Nat) (ha : 5 ≤ a) :
    cumpleCupo total total c 0 = CodigoTrabajo.cumpleCupoDiscapacidad a total c := by
  have h4 := CodigoTrabajo.desde_quinto_anio_cuatro a ha
  simp only [cumpleCupo, obligadoAlCupo, sustitutasComputables, Nat.zero_min, Nat.add_zero,
    CodigoTrabajo.cumpleCupoDiscapacidad, h4, alMenos]
  by_cases ht : total < 25
  · have : ¬ 25 ≤ total := by omega
    simp [ht, this]
  · have h25 : 25 ≤ total := by omega
    by_cases h : total * 4 ≤ c * 100
    · have h1 : 1 ≤ c := by omega
      simp [ht, h25, h, h1]
    · simp [ht, h25, h]

/-- Con más de veinticinco servidores, la LOSEP (Art. 64) y esta ley piden lo
mismo. -/
theorem cuota_igual_losep (total c : Nat) (ht : 25 < total) :
    cumpleCupo total total c 0 = LOSEP.cumpleCupoDiscapacidadPublico total c := by
  have h25 : 25 ≤ total := by omega
  have hn : ¬ total ≤ 25 := by omega
  simp [cumpleCupo, obligadoAlCupo, sustitutasComputables, LOSEP.cumpleCupoDiscapacidadPublico,
    h25, hn]

/-- Con exactamente veinticinco servidores la LOSEP no obliga; esta ley sí. -/
example : LOSEP.cumpleCupoDiscapacidadPublico 25 0 = true ∧ cumpleCupo 25 25 0 0 = false :=
  ⟨rfl, rfl⟩

/-- La multa mensual del Código del Trabajo (diez salarios básicos) es menor
que la mínima de esta ley por incumplir el cupo, que es una infracción muy
grave de once a quince salarios básicos (Art. 128, numeral 3). -/
theorem multa_del_codigo_bajo_la_minima (s : Nat) (hs : 0 < s) :
    CodigoTrabajo.multaMensualPorDiscapacidad s < 11 * s := by
  show 10 * s < 11 * s
  omega

/-! ## Art. 54: deducción por inclusión laboral y centros especiales de empleo -/

/-- Personas con derecho a la deducción del Art. 54: las que pasan del cupo.
Las que cubren el cupo son las primeras `minimoDelCupo`; si el empleador no
está obligado al cupo, todas dan derecho (I-1607). `contratadas` incluye a las personas
sustitutas. Art. 54: cuentan además los contratos "de las y los trabajadores que tengan
cónyuge, pareja en unión de hecho o hijo con discapacidad y que se encuentren bajo su
cuidado". -/
def personasConDeduccion (trabajadores base contratadas conDependienteACargo : Nat) : Nat :=
  (if obligadoAlCupo trabajadores then contratadas - minimoDelCupo base else contratadas) +
    conDependienteACargo

/-- Art. 54: "Las o los empleadores podrán deducir el ciento cincuenta por
ciento adicional para el cálculo de la base imponible del impuesto a la renta
respecto de las remuneraciones y beneficios sociales sobre los que se aporten
al Instituto Ecuatoriano de Seguridad Social de cada empleado contratado con
personas con discapacidad". Y: "siempre que no hayan sido contratados para
cumplir con la exigencia del personal mínimo con discapacidad, fijado en el
cuatro por ciento". Recibe la suma de las remuneraciones de esas personas. -/
def deduccionAdicional (remuneraciones : Centavos) : Centavos := porcentaje 150 remuneraciones

/-- La deducción adicional nunca es menor que lo pagado. -/
theorem deduccion_ge_remuneracion (r : Nat) : r ≤ deduccionAdicional r := by
  show r ≤ r * 150 / 100
  omega

/-- Con cien trabajadores y seis personas con discapacidad, dos pasan del
cupo. -/
example : personasConDeduccion 100 100 6 0 = 2 := by decide

/-- Quien está justo en el cupo y no tiene trabajadores con dependientes a cargo no deduce
nada. -/
theorem en_el_cupo_sin_deduccion (t base : Nat) (h : obligadoAlCupo t = true) :
    personasConDeduccion t base (minimoDelCupo base) 0 = 0 := by
  simp [personasConDeduccion, h]

/-- Un año de salario básico de 2026 (US$ 482 por doce) da una deducción
adicional de US$ 8.676. -/
example : deduccionAdicional (12 * usd 482) = usd 8676 := by decide

/-- Art. 54: "Se podrán constituir centros especiales de empleo públicos o
particulares con sujeción a la Ley, integrados al menos por un ochenta por
ciento de trabajadores con discapacidad". -/
def esCentroEspecialDeEmpleo (trabajadores conDiscapacidad : Nat) : Bool :=
  alMenos 80 100 conDiscapacidad trabajadores

/-- Un centro especial de empleo cumple el cupo del Art. 52. -/
theorem centro_especial_cumple_cupo (t c : Nat) (h : esCentroEspecialDeEmpleo t c = true) :
    cumpleCupo t t c 0 = true := by
  simp only [esCentroEspecialDeEmpleo, alMenos, decide_eq_true_eq] at h
  simp only [cumpleCupo, alMenos, sustitutasComputables, Nat.zero_min, Nat.add_zero,
    Bool.or_eq_true, decide_eq_true_eq]
  right
  omega

/-! ## Art. 56: estabilidad e indemnización -/

/-- Art. 56: "En el caso de despido injustificado de una persona con
discapacidad o de quien tenga a su cargo la manutención de la persona con
discapacidad, deberá ser indemnizada con un valor equivalente a dieciocho
meses de la mejor remuneración, adicionalmente de la indemnización legal
correspondiente". La indemnización legal es la del Art. 188 del Código del
Trabajo, sobre la remuneración que percibía (I-1608). -/
def indemnizacionPorDespidoInjustificado (mejorRemuneracion remuneracion : Centavos)
    (diasDeServicio : Nat) : Centavos :=
  18 * mejorRemuneracion + CodigoTrabajo.indemnizacionDespido remuneracion diasDeServicio

/-- Con la mejor remuneración igual a la que percibía, la indemnización va de
veintiún a cuarenta y tres meses de remuneración. -/
theorem despido_entre_21_y_43 (r : Nat) (dias : Nat) :
    21 * r ≤ indemnizacionPorDespidoInjustificado r r dias ∧
      indemnizacionPorDespidoInjustificado r r dias ≤ 43 * r := by
  have h1 : 3 * r ≤ CodigoTrabajo.indemnizacionDespido r dias :=
    CodigoTrabajo.indemnizacion_minima r dias
  have h2 : 25 * r ≥ CodigoTrabajo.indemnizacionDespido r dias :=
    CodigoTrabajo.indemnizacion_maxima r dias
  show 21 * r ≤ 18 * r + CodigoTrabajo.indemnizacionDespido r dias ∧
    18 * r + CodigoTrabajo.indemnizacionDespido r dias ≤ 43 * r
  constructor <;> omega

/-- La indemnización de esta ley supera en al menos seis meses la del Art.
195.3 del Código del Trabajo para el despido por discriminación (doce meses
más la del Art. 188). -/
theorem supera_la_del_codigo (m r : Nat) (dias : Nat) (h : r ≤ m) :
    CodigoTrabajo.indemnizacionPorDiscriminacion r dias + 6 * r ≤
      indemnizacionPorDespidoInjustificado m r dias := by
  show 12 * r + CodigoTrabajo.indemnizacionDespido r dias + 6 * r ≤
    18 * m + CodigoTrabajo.indemnizacionDespido r dias
  omega

/-- El Art. 195.3 del Código del Trabajo remite, para el despido injustificado
de una persona con discapacidad, a la Ley Orgánica de Discapacidades de 2012,
que la disposición derogatoria primera de esta ley dejó sin efecto. El proyecto
lee esa remisión hacia el Art. 56 de esta ley (I-1617). -/
def indemnizacionRemisionArt195_3 (mejorRemuneracion remuneracion : Centavos)
    (diasDeServicio : Nat) : Centavos :=
  indemnizacionPorDespidoInjustificado mejorRemuneracion remuneracion diasDeServicio

/-- Con esa lectura, la persona con discapacidad despedida sin causa recibe al
menos seis meses más que por el despido discriminatorio del Art. 195.3. -/
theorem remision_195_3_supera_discriminacion (m r : Nat) (dias : Nat) (h : r ≤ m) :
    CodigoTrabajo.indemnizacionPorDiscriminacion r dias + 6 * r ≤
      indemnizacionRemisionArt195_3 m r dias :=
  supera_la_del_codigo m r dias h

/-- Con US$ 482 de remuneración, que también fue la mejor, y cuatro años de
servicio: dieciocho meses más cuatro, US$ 10.604. -/
example : indemnizacionPorDespidoInjustificado (usd 482) (usd 482) (4 * 365) = usd 10604 := by
  decide

/-- Art. 56: "La estabilidad laboral se extiende a los contratos ocasionales
celebrados entre una persona con discapacidad y una entidad pública que hayan
durado más de un año." Un año tiene 365 días (I-02). -/
def ocasionalConEstabilidad (diasDeDuracion : Nat) : Bool := 365 < diasDeDuracion

example : ocasionalConEstabilidad 365 = false := by decide
example : ocasionalConEstabilidad 366 = true := by decide

/-- Art. 56: "para la cesación de funciones por supresión de puestos o por
compra de renuncias con indemnización, no se considerarán los que ocupen las
personas con discapacidad o quienes tengan a su cuidado y responsabilidad un
hijo, cónyuge, pareja en unión de hecho o progenitor con discapacidad." Rige
desde el nivel moderado, como las demás medidas de acción afirmativa
(I-1609). `none` es que no hay discapacidad. -/
def puestoSuprimible (nivelPropio nivelDelFamiliarACargo : Option Nivel) : Bool :=
  !((nivelPropio.map tieneAccionAfirmativa).getD false
    || (nivelDelFamiliarACargo.map tieneAccionAfirmativa).getD false)

/-- Una servidora con discapacidad moderada no pierde su puesto por supresión
con esta ley; con el Art. 60 de la LOSEP, que pide discapacidad severa, sí lo
podría perder. -/
example : puestoSuprimible (some .moderada) none = false ∧
    LOSEP.puestoSuprimible
      { discapacidadSevera := false, cuidaAFamiliarConDiscapacidadSevera := false,
        embarazada := false, enLicenciaDeMaternidad := false,
        enPermisoDeLactancia := false } = true := ⟨rfl, rfl⟩

/-! ## Art. 57: permisos, maternidad y remuneración -/

/-- Art. 57: "El permiso por maternidad se ampliará por tres meses
adicionales, en el caso del nacimiento de niñas o niños con discapacidad o
congénitos graves." Los tres meses se cuentan como noventa días sobre la
licencia del Art. 152 del Código del Trabajo (I-1610). -/
def licenciaMaternidadConDiscapacidad (nacimientoMultiple : Bool) : Nat :=
  CodigoTrabajo.licenciaMaternidadDias nacimientoMultiple + 90

/-- Doce semanas y tres meses: 174 días; con nacimiento múltiple, 184. -/
example : licenciaMaternidadConDiscapacidad false = 174 := by decide
example : licenciaMaternidadConDiscapacidad true = 184 := by decide

/-- Art. 57: "Se prohíbe disminuir la remuneración de la o del trabajador con
discapacidad por cualquier circunstancia relativa a su condición." Es la regla
del Art. 330 de la Constitución, que se toma de `AtencionPrioritaria.lean`. -/
def remuneracionDelTrabajadorConDiscapacidad (actual propuesta : Nat)
    (motivoEsLaDiscapacidad : Bool) : Nat :=
  remuneracionResultante actual propuesta motivoEsLaDiscapacidad

theorem igual_al_art_330 (a p : Nat) (m : Bool) :
    remuneracionDelTrabajadorConDiscapacidad a p m = remuneracionResultante a p m := rfl

/-! ## Arts. 57 y 58: dos horas diarias para el cuidado -/

/-- Art. 58: "Las y los servidores públicos y las y los empleados privados
contratados en jornada de trabajo de ocho horas diarias, que tengan bajo su
responsabilidad a personas con discapacidad grave, muy grave o completa,
debidamente certificada, tendrán derecho a dos horas diarias para su cuidado".
El Art. 57 da el mismo permiso por "discapacidad severa", que se lee como
grave o mayor (I-1611). -/
def horasDiariasDeCuidado (horasDeJornada : Nat) (nivel : Nivel) : Nat :=
  if horasDeJornada = 8 && graveOMas nivel then 2 else 0

example : horasDiariasDeCuidado 8 .grave = 2 := by decide
example : horasDiariasDeCuidado 8 .moderada = 0 := by decide
example : horasDiariasDeCuidado 6 .completa = 0 := by decide

/-- El permiso de cuidado del Art. 33 de la LOSEP para un hijo con
discapacidad severa es el mismo: dos horas diarias. -/
example : LOSEP.permisoCuidadoDeFamiliares (.consanguinidad 1) true = horasDiariasDeCuidado 8 .grave :=
  rfl

/-- Art. 58: "El permiso médico otorgado a la niña, niño o adolescente con
discapacidad se trasladará a la persona en calidad de sustituta que le tenga
bajo su cuidado y protección, en el caso que requiera de cuidados especiales.
Este beneficio no podrá trasladarse a más de una persona, por persona con
discapacidad." -/
def permisoMedicoSeTraslada (menorDeEdad requiereCuidadosEspeciales esSustituta
    yaSeTrasladoAOtra : Bool) : Bool :=
  menorDeEdad && requiereCuidadosEspeciales && esSustituta && !yaSeTrasladoAOtra

theorem una_sola_persona_recibe_el_permiso (m r s : Bool) :
    permisoMedicoSeTraslada m r s true = false := by
  simp [permisoMedicoSeTraslada]

end LeyesEcuador.Discapacidades
