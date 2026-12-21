import LeyesEcuador.Constitucion.FinanzasPublicas

/-!
# Inversión pública y cooperación (COPLAFIP, Arts. 56, 58 a 61 y 69)

Autor: Daniel Sánchez

Qué necesita un proyecto para recibir recursos públicos, quién lo prioriza
según la entidad y quién aprueba la cooperación internacional no reembolsable.
-/

namespace LeyesEcuador.Coplafip

/-! ## Arts. 56, 60 y 61: condiciones para financiar un proyecto -/

structure ProyectoDeInversion where
  /-- Evaluación de viabilidad (Art. 56). -/
  viabilidadEvaluada : Bool
  /-- Estudios que lo sustentan (Art. 56). -/
  tieneEstudios : Bool
  /-- Registro en el banco de proyectos (Art. 61). -/
  registradoEnElBanco : Bool
  /-- Consta en el Plan Anual de Inversiones (Art. 60). -/
  enElPlanAnual : Bool
  deriving Repr, DecidableEq

/-- Art. 56: "Los ejecutores de los programas y proyectos de inversión pública deberán disponer
de la evaluación de viabilidad y los estudios que los sustenten."
Art. 61: "Ningún programa o proyecto podrá recibir financiamiento público si no ha sido
debidamente registrado en el banco de proyectos." -/
def puedeRecibirFinanciamientoPublico (p : ProyectoDeInversion) : Bool :=
  p.viabilidadEvaluada && p.tieneEstudios && p.registradoEnElBanco

/-- Art. 60: "Únicamente los programas y proyectos incluidos en el Plan Anual de Inversiones
podrán recibir recursos del Presupuesto General del Estado." -/
def puedeRecibirDelPresupuestoGeneral (p : ProyectoDeInversion) : Bool :=
  puedeRecibirFinanciamientoPublico p && p.enElPlanAnual

/-- Art. 61: "El registro de información en el banco de proyectos no implica la asignación o
transferencia de recursos públicos." Registrado y viable, pero fuera del plan anual, no recibe
recursos del Presupuesto General del Estado. -/
theorem registro_no_implica_recursos :
    puedeRecibirDelPresupuestoGeneral ⟨true, true, true, false⟩ = false := rfl

/-- Quien recibe del Presupuesto General está registrado. -/
theorem financiado_esta_registrado (p : ProyectoDeInversion)
    (h : puedeRecibirDelPresupuestoGeneral p = true) : p.registradoEnElBanco = true := by
  simp only [puedeRecibirDelPresupuestoGeneral, puedeRecibirFinanciamientoPublico,
    Bool.and_eq_true] at h
  exact h.1.2

/-! ## Art. 58: temporalidad y techos -/

/-- Art. 58: "Los planes de inversión serán cuatrianuales y anuales." -/
def duracionDePlanValida (anios : Nat) : Bool := anios == 4 || anios == 1

/-- Los cuatro años son los de la programación presupuestaria del Art. 294 de la
Constitución. -/
theorem plan_cuatrianual_es_la_programacion :
    duracionDePlanValida Constitucion.aniosProgramacion = true := by decide

/-- Quién fija los techos presupuestarios. -/
inductive QuienFijaElTecho where
  | enteRectorDeFinanzas
  | organoDelNivelDeGobierno
  deriving Repr, DecidableEq

/-- Art. 58: "En lo referente al Presupuesto General del Estado y empresas públicas de la Función
Ejecutiva, el ente rector de las finanzas públicas emitirá las directrices sobre los techos
presupuestarios globales, institucionales y de gasto" y "Para las entidades no contenidas en el
inciso anterior, esta competencia le corresponderá al órgano que cada nivel de gobierno
determine." El Art. 97 repite la regla. -/
def quienFijaElTecho (enPresupuestoGeneral empresaDeLaFuncionEjecutiva : Bool) :
    QuienFijaElTecho :=
  if enPresupuestoGeneral || empresaDeLaFuncionEjecutiva then .enteRectorDeFinanzas
  else .organoDelNivelDeGobierno

/-- La empresa pública de un municipio no recibe el techo del ministerio. -/
example : quienFijaElTecho false false = .organoDelNivelDeGobierno := by decide

/-! ## Arts. 59 y 60: quién formula y quién prioriza -/

inductive EntidadInversora where
  | presupuestoGeneral
  | empresaPublica
  | universidad
  | gobiernoAutonomo
  | seguridadSocial
  | bancaPublica
  deriving Repr, DecidableEq

/-- Art. 59: "Los planes de inversión del presupuesto general del Estado serán formulados por el
Ente rector de la planificación nacional." En "Empresas Públicas, Banca Pública, Seguridad
Social y gobiernos autónomos descentralizados, cada entidad formulará sus respectivos planes de
inversión." La universidad está en el Presupuesto General, así que su plan lo formula el ente
rector. -/
def formulaSuPropioPlan : EntidadInversora → Bool
  | .presupuestoGeneral | .universidad => false
  | _ => true

inductive QuienPrioriza where
  | enteRectorDePlanificacion
  | directorio
  | maximaAutoridad
  | maximaAutoridadEjecutiva
  deriving Repr, DecidableEq

/-- Art. 60: la prioridad la da el ente rector de la planificación en el Presupuesto General. Fuera
de él, y "para las universidades y escuelas politécnicas": "Para el caso de las empresas
públicas, a través de sus respectivos directorios"; "Para el caso de universidades y escuelas
politécnicas, por parte de su máxima autoridad"; en los GAD, "por parte de la máxima autoridad
ejecutiva del gobierno autónomo descentralizado"; "Para el caso de la seguridad social, por
parte de su máxima autoridad"; y en la banca pública, según su marco legal, "y, en ausencia de
disposición expresa, se realizará por parte de cada uno de sus directorios." Se modela el caso
sin disposición expresa. -/
def quienPrioriza : EntidadInversora → QuienPrioriza
  | .presupuestoGeneral => .enteRectorDePlanificacion
  | .empresaPublica | .bancaPublica => .directorio
  | .universidad | .seguridadSocial => .maximaAutoridad
  | .gobiernoAutonomo => .maximaAutoridadEjecutiva

/-- Las universidades son la excepción: no formulan su plan, pero sí dan la prioridad. -/
theorem universidad_prioriza_sin_formular :
    formulaSuPropioPlan .universidad = false ∧
      quienPrioriza .universidad ≠ .enteRectorDePlanificacion := by decide

/-- Toda entidad que formula su plan da también la prioridad a sus proyectos. -/
theorem quien_formula_prioriza (e : EntidadInversora) (h : formulaSuPropioPlan e = true) :
    quienPrioriza e ≠ .enteRectorDePlanificacion := by
  cases e <;> simp_all [formulaSuPropioPlan, quienPrioriza]

/-! ## Programas de preservación de capital (innumerado tras el Art. 60) -/

/-- `innumerado-tras-60-1`: es programa de preservación "el que preserve o aumente la riqueza, el
patrimonio o la capacidad financiera del Estado", y "deberá emitirse un informe técnico que
sustente que el proyecto es económica y financieramente viable y que genere un impacto social
favorable." -/
def programaDePreservacionProcede (preservaRiquezaPatrimonioOCapacidad viabilidadInformada
    impactoSocialFavorable : Bool) : Bool :=
  preservaRiquezaPatrimonioOCapacidad && viabilidadInformada && impactoSocialFavorable

/-- La rentabilidad sola no basta: falta el impacto social. -/
example : programaDePreservacionProcede true true false = false := by decide

/-! ## Art. 69: cooperación internacional no reembolsable -/

inductive ReceptorDeCooperacion where
  | universidad
  | gobiernoAutonomo
  | seguridadSocial
  | otraEntidadPublica
  deriving Repr, DecidableEq

inductive QuienApruebaCooperacion where
  | enteRectorDePlanificacion
  | maximaAutoridadDeLaEntidad
  deriving Repr, DecidableEq

/-- Art. 69: la aprobación "se realizará por el ente rector de la planificación, con excepción de
aquellos que reciban y ejecuten las universidades, escuelas politécnicas, gobiernos autónomos
descentralizados y la Seguridad Social. En estos casos, los programas y proyectos serán
aprobados por las máximas autoridades de dichas entidades". -/
def quienApruebaCooperacion : ReceptorDeCooperacion → QuienApruebaCooperacion
  | .otraEntidadPublica => .enteRectorDePlanificacion
  | _ => .maximaAutoridadDeLaEntidad

/-- Art. 69: quienes "ejecuten acciones, programas y proyectos con recursos provenientes de la
cooperación internacional no reembolsable, tienen obligación de registrarlos ante el organismo
técnico competente." La autonomía para aprobar no exime del registro. -/
def debeRegistrarCooperacion (_receptor : ReceptorDeCooperacion) (ejecuta : Bool) : Bool :=
  ejecuta

theorem registro_para_todos (r : ReceptorDeCooperacion) :
    debeRegistrarCooperacion r true = true := rfl

end LeyesEcuador.Coplafip
