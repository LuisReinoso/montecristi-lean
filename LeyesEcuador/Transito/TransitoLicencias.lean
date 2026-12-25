import LeyesEcuador.CodigoCivil.Personas
import LeyesEcuador.Transito.TransitoPuntos

/-!
# Quién puede conducir (LOTTTSV, Arts. 64E, 90, 92 a 94, 96, 96A y 100)

Autor: Daniel Sánchez

Edades, estudios y experiencia para obtener la licencia, el permiso del menor de edad, las licencias
extranjeras y las causas por las que se anula, revoca o suspende una licencia.
-/

namespace LeyesEcuador.Transito

open COIP (embriaguez)
open CodigoCivil (esMayorDeEdad)

/-! ## Art. 90: edad y permiso -/

/-- Lo que hace falta para el permiso de un menor de edad. -/
structure SolicitudDePermiso where
  edad : Nat
  solicitudEscritaDelRepresentante : Bool
  garantiaBancaria : Centavos
  deriving DecidableEq, Repr

/-- Art. 90: la garantía es "por un valor igual a veinticinco (25) remuneraciones básicas unificadas del
trabajador en general". -/
def garantiaDelPermiso (sbu : Centavos) : Centavos := 25 * sbu

/-- Art. 90: el permiso es para "los menores adultos, mayores a dieciséis años". Se lee como quien ya
cumplió dieciséis (I-2207). La ley dice "se podrá autorizar": estos son los requisitos, y la decisión es
de la autoridad. -/
def cumpleRequisitosDePermiso (s : SolicitudDePermiso) (sbu : Centavos) : Bool :=
  decide (16 ≤ s.edad) && !esMayorDeEdad s.edad && s.solicitudEscritaDelRepresentante &&
    decide (garantiaDelPermiso sbu ≤ s.garantiaBancaria)

/-- Con el salario básico de US$ 482 la garantía es de US$ 12.050. -/
example : garantiaDelPermiso (usd 482) = usd 12050 := by decide

example : cumpleRequisitosDePermiso ⟨16, true, usd 12050⟩ (usd 482) = true ∧
    cumpleRequisitosDePermiso ⟨15, true, usd 12050⟩ (usd 482) = false ∧
    cumpleRequisitosDePermiso ⟨18, true, usd 12050⟩ (usd 482) = false := by decide

/-- Con qué documento maneja la persona. -/
inductive Habilitacion where
  /-- Licencia propia; dice si la persona goza de los derechos de ciudadanía. -/
  | licencia (goceDeDerechos : Bool)
  /-- Permiso; dice si va con un mayor de edad que tiene licencia. -/
  | permiso (acompaniadoPorMayorConLicencia : Bool)
  | ninguna
  deriving DecidableEq, Repr

/-- Art. 90: "se requiere ser mayor de edad, estar en pleno goce de los derechos de ciudadanía y haber
obtenido el título de conductor profesional o el certificado de conductor no profesional y la respectiva
licencia de conducir."

Art. 90: quienes conducen con permiso "deberán estar acompañados por una persona mayor de edad, que posea
licencia de conducir". -/
def puedeConducir (edad : Nat) : Habilitacion → Bool
  | .licencia goce => esMayorDeEdad edad && goce
  | .permiso acompaniado => decide (16 ≤ edad) && !esMayorDeEdad edad && acompaniado
  | .ninguna => false

/-- Antes de los dieciséis años nadie conduce, con ningún documento. -/
theorem menor_de_dieciseis_no_conduce (e : Nat) (h : e < 16) (d : Habilitacion) :
    puedeConducir e d = false := by
  have h1 : ¬ 16 ≤ e := by omega
  have h2 : ¬ 18 ≤ e := by omega
  cases d <;> simp [puedeConducir, esMayorDeEdad, h1, h2]

/-- El permiso y la licencia no se superponen: a los dieciocho años el permiso deja de servir. -/
theorem permiso_o_licencia (e : Nat) (g a : Bool) :
    (puedeConducir e (.licencia g) && puedeConducir e (.permiso a)) = false := by
  cases h : esMayorDeEdad e <;> simp [puedeConducir, h]

/-! ## Arts. 93, 94 y 96: cursos y exámenes -/

/-- Estudios aprobados, en orden. -/
inductive Estudios where
  | menosQueBasicaMedia
  | basicaMedia
  | primeroDeBachillerato
  deriving DecidableEq, Repr

/-- Art. 93: para el curso no profesional, "el aspirante deberá tener aprobada como mínimo la educación
básica media o su equivalente." -/
def estudiosParaCursoNoProfesional : Estudios → Bool
  | .menosQueBasicaMedia => false
  | _ => true

/-- El curso profesional, por el tipo de licencia al que lleva. -/
inductive CursoProfesional where
  | tipoC
  | tipoG
  | tipoD
  | tipoE
  | otro
  deriving DecidableEq, Repr

/-- La licencia que el aspirante ya tiene. -/
structure LicenciaPrevia where
  esTipoB : Bool
  aniosVigente : Nat
  deriving DecidableEq, Repr

/-- Art. 96, letra c): "Tener vigente al menos 2 años la licencia de conducir en la categoría no
profesional tipo B; o en cualquier tipo, para poder acceder a un curso de licencia tipo D o E; a
excepción de la licencia tipo C y la licencia especial tipo G."

Art. 96: para la licencia "tipo C y G por primera vez y que no implique un cambio de categoría, no es
requisito el haber contado previamente con una licencia de conducir tipo B." La excepción de la letra c)
se lee igual: los cursos C y G no piden licencia previa (I-2208). -/
def licenciaPreviaSuficiente (c : CursoProfesional) (previa : Option LicenciaPrevia) : Bool :=
  match c, previa with
  | .tipoC, _ | .tipoG, _ => true
  | _, none => false
  | .tipoD, some l | .tipoE, some l => decide (2 ≤ l.aniosVigente)
  | .otro, some l => l.esTipoB && decide (2 ≤ l.aniosVigente)

/-- Art. 96, letra a): "Haber cumplido los 18 años de edad al momento del inicio de clases del curso de
conducción".

Art. 96, letra b): "Haber aprobado el primer año de bachillerato". -/
def puedeMatricularse (c : CursoProfesional) (edadAlInicio : Nat) (e : Estudios)
    (previa : Option LicenciaPrevia) : Bool :=
  esMayorDeEdad edadAlInicio && decide (e = .primeroDeBachillerato) && licenciaPreviaSuficiente c previa

/-- Como la licencia se da desde los dieciocho años (Art. 90), nadie entra antes de los veinte a un curso
que no sea de tipo C o G. -/
theorem otros_cursos_desde_los_veinte (c : CursoProfesional) (edad : Nat) (e : Estudios)
    (l : LicenciaPrevia) (hc : c ≠ .tipoC) (hg : c ≠ .tipoG) (hl : l.aniosVigente + 18 ≤ edad)
    (h : puedeMatricularse c edad e (some l) = true) : 20 ≤ edad := by
  cases c <;> simp [puedeMatricularse, licenciaPreviaSuficiente] at h hc hg <;> omega

/-- Al curso de tipo C sí se entra a los dieciocho, sin licencia previa. -/
example : puedeMatricularse .tipoC 18 .primeroDeBachillerato none = true ∧
    puedeMatricularse .tipoE 18 .primeroDeBachillerato none = false := by decide

/-- Art. 94: "Los conductores profesionales se someterán anualmente a los exámenes médicos". Los no
profesionales se someten a los suyos "cada vez que renueven su licencia de conducir". Exámenes durante
los cinco años de la licencia, contada la renovación. -/
def examenesPorVigencia (profesional : Bool) : Nat :=
  if profesional then vigenciaLicenciaAnios else 1

/-- Art. 92: el curso "se realizará únicamente para la primera emisión de la licencia". Renovar no exige
otro.

Art. 94: quien agota los intentos de las pruebas "deberá cumplir un proceso obligatorio de reentrenamiento
o capacitación complementaria". El número de intentos lo fija la Agencia. -/
def cursoExigido (primeraEmision agotoLosIntentos : Bool) : Bool := primeraEmision || agotoLosIntentos

/-- Art. 96: "Las licencias de conducir tendrán una vigencia de 5 años, contados a partir de la fecha de
su expedición". "Quienes hayan perdido la totalidad de puntos no podrán renovar su licencia, ni obtener
otra categoría o tipo de licencia de conducir".

Art. 179: el contraventor "no podrá renovar su licencia de conducir, realizar la revisión técnica
vehicular, ni matricular el vehículo que esté a su nombre" si debe multas y no firmó un convenio. -/
def puedeRenovar (saldo : Nat) (pruebasAprobadas debeMultas convenioDePago : Bool) : Bool :=
  decide (0 < saldo) && pruebasAprobadas && (!debeMultas || convenioDePago)

example : puedeRenovar 1 true false false = true ∧ puedeRenovar 0 true false false = false ∧
    puedeRenovar 30 true true false = false ∧ puedeRenovar 30 true true true = true := by decide

/-! ## Art. 96A: licencias del exterior -/

/-- Quién llega con una licencia de otro país. -/
inductive ConductorDelExterior where
  /-- Extranjero; dice si conserva la categoría migratoria de visitante temporal. -/
  | extranjero (esVisitanteTemporal : Bool)
  /-- Ecuatoriano residente en el exterior; días conduciendo en el país. -/
  | ecuatorianoResidenteFuera (dias : Nat)
  deriving DecidableEq, Repr

/-- Art. 96A: pueden conducir "únicamente vehículos automotores de servicio particular, por el tiempo que
dure la categoría migratoria de visitante temporal en el caso de las personas extranjeras y, hasta un año
en el caso de las personas ecuatorianas que residen en el exterior." Un año tiene 365 días (I-02).

Art. 64E: cuando termina la categoría de visitante temporal, "un ciudadano extranjero perdería la facultad
de conducir un vehículo dentro del territorio ecuatoriano". -/
def conduceConLicenciaExtranjera (servicioParticular : Bool) : ConductorDelExterior → Bool
  | .extranjero visitante => servicioParticular && visitante
  | .ecuatorianoResidenteFuera dias => servicioParticular && decide (dias ≤ 365)

theorem taxi_exige_licencia_ecuatoriana (c : ConductorDelExterior) :
    conduceConLicenciaExtranjera false c = false := by cases c <;> rfl

/-! ## Art. 100: anulación, revocación y suspensión -/

/-- Lo que el Art. 100 enumera, sobre una licencia válidamente emitida. -/
structure Historial where
  incapacidadDeterminadaPorExamen : Bool
  /-- Sanciones por ebriedad o drogas en el período de un año. -/
  sancionesPorEbriedadEnUnAnio : Nat
  /-- Veces que se le sancionó con la suspensión de la licencia. No cuenta la suspensión automática por
  puntos del Art. 98A (I-2209). -/
  suspensiones : Nat
  usoLicenciaSuspendida : Bool
  fallecio : Bool
  saldo : Nat
  noSuperoPruebasDeRenovacion : Bool
  infraccionConSuspension : Bool
  deriving DecidableEq, Repr

inductive EstadoLicencia where
  | anulada
  | revocada
  | suspendida
  | vigente
  deriving DecidableEq, Repr

/-- Art. 100: se revoca "Cuando el titular sea sancionado por segunda vez en el período de un año, por
conducir un vehículo en estado de ebriedad". También "Cuando el titular haya sido sancionado en dos
ocasiones con la suspensión del permiso o la licencia de conducir" y "Por hacer uso de la licencia de
conducción estando suspendida". -/
def seRevoca (h : Historial) : Bool :=
  h.incapacidadDeterminadaPorExamen || decide (2 ≤ h.sancionesPorEbriedadEnUnAnio) ||
    decide (2 ≤ h.suspensiones) || h.usoLicenciaSuspendida || h.fallecio

/-- Art. 100: se suspende "Por efecto de pérdida del total del puntaje en el registro de la licencia de
conducir sin haber agotado el proceso para su recuperación". También cuando no se superan las pruebas de
renovación o "Por cometer aquellas infracciones de tránsito que conlleven esta sanción". -/
def seSuspende (h : Historial) : Bool :=
  h.noSuperoPruebasDeRenovacion || decide (h.saldo = 0) || h.infraccionConSuspension

/-- Art. 100: "Las licencias de conducir serán anuladas cuando se detecte que estas han sido otorgadas
mediante un acto viciado". La anulación va primero y la revocación antes que la suspensión. Los "demás
casos" de otras normas quedan fuera. -/
def estadoLicencia (otorgamientoViciado : Bool) (h : Historial) : EstadoLicencia :=
  if otorgamientoViciado then .anulada
  else if seRevoca h then .revocada
  else if seSuspende h then .suspendida
  else .vigente

/-- Dos sanciones en un año por el nivel más bajo de alcohol del COIP (Art. 385, numeral 1) dejan veinte
puntos, y aun así la licencia se revoca. -/
theorem dos_ebriedades_revocan_con_puntos :
    ∃ s, embriaguez 30 false = some s ∧
      trasSancion (trasSancion puntosIniciales s) s = 20 ∧
      estadoLicencia false ⟨false, 2, 0, false, false, 20, false, false⟩ = .revocada :=
  ⟨⟨⟨5, 5⟩, 100, 5⟩, by decide, by decide, by decide⟩

/-- La segunda sanción de suspensión revoca la licencia, aunque hayan pasado más de doce meses y el saldo
esté completo. La escala del Art. 98A llega a cuatro suspensiones porque son automáticas y no se cuentan
aquí (I-2209). -/
theorem segunda_suspension_revoca (h : Historial) (hs : 2 ≤ h.suspensiones) :
    estadoLicencia false h = .revocada := by
  simp [estadoLicencia, seRevoca, hs]

end LeyesEcuador.Transito
