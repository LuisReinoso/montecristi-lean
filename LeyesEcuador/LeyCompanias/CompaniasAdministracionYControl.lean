import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Administración, auditoría externa y control (Ley de Compañías, Arts. 13, 14, 134, 135, 318, 321, 323, 324, 449 y 457)

Autor: Daniel Sánchez

Plazos de los administradores, mujeres en el directorio, auditoría externa,
contribuciones a la Superintendencia y tope de las multas.

El tope de las multas usa el salario básico de `Acuerdos/SalarioBasico.lean`.
El dinero va en centavos.
-/

namespace LeyesEcuador.LeyCompanias

open Acuerdos

/-! ## Administradores (Arts. 13, 14 y 134) -/

/-- Art. 13: el administrador "inscribirá su nombramiento, con la razón de su
aceptación, en el Registro Mercantil, dentro de los treinta días posteriores a
su designación". -/
def nombramientoInscritoATiempo (diasDesdeLaDesignacion : Nat) : Bool :=
  decide (diasDesdeLaDesignacion ≤ 30)

/-- Art. 13: el plazo del cargo de administrador, "con excepción de lo que se
refiere a las compañías en nombre colectivo y en comandita simple, no podrá
exceder de cinco años, sin perjuicio de que el administrador pueda ser
indefinidamente reelegido". `sinTope` es la colectiva o la comandita simple. -/
def duracionDelCargoValida (sinTope : Bool) (anios : Nat) : Bool :=
  sinTope || decide (anios ≤ 5)

example : duracionDelCargoValida false 5 = true := by decide
example : duracionDelCargoValida false 6 = false := by decide
example : duracionDelCargoValida true 10 = true := by decide

/-- Art. 14: la falta de inscripción se sanciona "con multa de diez a doscientos
sucres por cada día de retardo, sin que la multa pueda exceder del monto fijado
en el Art. 457 de esta Ley." El sucre dejó de circular en 2000: la multa diaria
entra ya en centavos de dólar y el modelo solo aplica el tope (I-1222). -/
def multaPorFaltaDeInscripcion (multaDiaria diasDeRetardo tope : Nat) : Nat :=
  min (multaDiaria * diasDeRetardo) tope

theorem multa_por_inscripcion_con_tope (m d t : Nat) : multaPorFaltaDeInscripcion m d t ≤ t :=
  Nat.min_le_right _ _

/-- Art. 134: "Toda acción contra los gerentes o administradores prescribirá en
el plazo de tres meses cuando se trate de solicitar la remoción de dicho
funcionario." Meses completos desde el hecho (I-1223). -/
def accionDeRemocionPrescrita (meses : Nat) : Bool := decide (3 ≤ meses)

/-- Art. 135: "En las compañías en las que el número de socios exceda de diez
podrá designarse una comisión de vigilancia" y "La comisión de vigilancia
estará integrada por tres miembros, socios o no". -/
def puedeTenerComisionDeVigilancia (socios : Nat) : Bool := decide (10 < socios)

def miembrosDeLaComisionDeVigilancia : Nat := 3

example : puedeTenerComisionDeVigilancia 10 = false := by decide
example : puedeTenerComisionDeVigilancia 11 = true := by decide

/-! ## Mujeres en el directorio -/

/- `innumerado-tras-20-1`: "Todas las especies de compañías amparadas en esta
Ley, al momento de la conformación de sus directorios, cuando estos tengan 3 o
más integrantes, deberán observar que por cada 3 integrantes uno de ellos sea
de género femenino." -/

/-- Integrantes de género femenino que exige el innumerado tras el Art. 20: uno
por cada tres integrantes completos (I-1221). -/
def mujeresMinimasEnDirectorio (integrantes : Nat) : Nat := integrantes / 3

def directorioConforme (integrantes mujeres : Nat) : Bool :=
  decide (mujeresMinimasEnDirectorio integrantes ≤ mujeres) && decide (mujeres ≤ integrantes)

/-- Un directorio de dos no tiene exigencia. -/
theorem directorio_pequeno_sin_exigencia (n : Nat) (h : n < 3) :
    mujeresMinimasEnDirectorio n = 0 := by
  simp only [mujeresMinimasEnDirectorio]
  omega

/-- Con tres o más integrantes, al menos una mujer. -/
theorem desde_tres_al_menos_una (n : Nat) (h : 3 ≤ n) : 1 ≤ mujeresMinimasEnDirectorio n := by
  simp only [mujeresMinimasEnDirectorio]
  omega

/-- La exigencia nunca pasa de la tercera parte del directorio. -/
theorem exigencia_hasta_un_tercio (n : Nat) : mujeresMinimasEnDirectorio n * 3 ≤ n := by
  simp only [mujeresMinimasEnDirectorio]
  omega

example : mujeresMinimasEnDirectorio 5 = 1 := by decide
example : mujeresMinimasEnDirectorio 9 = 3 := by decide
example : directorioConforme 7 1 = false := by decide
example : directorioConforme 7 2 = true := by decide

/-! ## Auditoría externa (Arts. 318, 321, 323 y 324) -/

/-- Art. 318: las compañías "cuyos activos excedan del monto que fije por
Resolución la Superintendencia de Compañías, Valores y Seguros, deberán contar
con informe anual de auditoría externa sobre sus estados financieros." El
monto lo recibe el modelo; el Superintendente puede además disponerla de forma
excepcional. -/
def auditoriaExternaObligatoria (activos montoFijado : Nat) (dispuestaExcepcionalmente : Bool) :
    Bool :=
  decide (montoFijado < activos) || dispuestaExcepcionalmente

/-- Art. 321: "la contratación de los auditores externos se efectuará hasta
noventa días antes de la fecha de cierre del ejercicio económico, debiendo la
compañía informar a la Superintendencia de Compañías, Valores y Seguros, en el
plazo de treinta días contados desde la fecha de contratación". -/
def contratacionDeAuditoresATiempo (diasAntesDelCierre diasHastaInformar : Nat) : Bool :=
  decide (90 ≤ diasAntesDelCierre) && decide (diasHastaInformar ≤ 30)

/-- Con el cierre el 31 de diciembre (Art. 26), noventa días antes es el 2 de
octubre: el día 275 de un año de 365 días. -/
example : 365 - 90 = 275 := rfl

/-- Art. 323: los administradores entregarán la información a los auditores
"por lo menos con cuarenta y cinco días de anticipación a la fecha en que éstos
deban presentar su informe", les notificarán la fecha de la junta "con un
mínimo de veinte días de anticipación", y el informe "estará a disposición de
los socios o accionistas por lo menos ocho días antes de la Junta General que
lo conocerá." -/
structure PlazosArt323 where
  diasAntesDelInforme : Nat
  diasDeAvisoDeLaJunta : Nat
  diasDelInformeAntesDeLaJunta : Nat

def plazosArt323Cumplidos (p : PlazosArt323) : Bool :=
  decide (45 ≤ p.diasAntesDelInforme) && decide (20 ≤ p.diasDeAvisoDeLaJunta) &&
    decide (8 ≤ p.diasDelInformeAntesDeLaJunta)

example : plazosArt323Cumplidos ⟨45, 20, 8⟩ = true := by decide
example : plazosArt323Cumplidos ⟨45, 19, 8⟩ = false := by decide

/-- Art. 324: los auditores pueden ser llamados a la junta "por los socios o
accionistas que representen por lo menos el diez por ciento del capital social
pagado". Y deben remitir su informe a la Superintendencia "hasta ocho días
después de su presentación a la compañía." -/
def puedenLlamarAlAuditor (capitalPagadoDeLosSolicitantes capitalPagado : Nat) : Bool :=
  decide (capitalPagado ≤ capitalPagadoDeLosSolicitantes * 10)

def informeRemitidoATiempo (diasDesdeLaPresentacion : Nat) : Bool :=
  decide (diasDesdeLaPresentacion ≤ 8)

/-! ## Contribuciones a la Superintendencia (Art. 449) -/

/-- Art. 449: "La contribución anual de cada compañía no excederá del uno por
mil de sus activos reales". Y "Pagarán la mitad de la contribución las
compañías en las que el cincuenta por ciento o más del capital estuviere
representado por acciones pertenecientes a instituciones del sector público o
de derecho privado con finalidad social o pública." `tasaPorMil` es la tasa
que fija el Superintendente, en milésimas de milésima (1.000 = uno por mil);
el modelo la limita al tope (I-1224). -/
def contribucionAnual (activosReales tasa capital capitalPublico : Nat) : Nat :=
  let base := activosReales * min tasa 1000 / 1000000
  if capital ≤ capitalPublico * 2 then base / 2 else base

/-- La contribución nunca pasa del uno por mil de los activos. -/
theorem contribucion_hasta_uno_por_mil (a t c p : Nat) :
    contribucionAnual a t c p ≤ a / 1000 := by
  simp only [contribucionAnual]
  have h1 : a * min t 1000 / 1000000 ≤ a * 1000 / 1000000 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left a (Nat.min_le_right t 1000))
  have h2 : a * 1000 / 1000000 = a / 1000 := by omega
  split <;> omega

/-- Una compañía con la mitad de su capital en manos públicas paga la mitad. -/
example : contribucionAnual (usd 1000000) 1000 100 50 = usd 500 := by decide
example : contribucionAnual (usd 1000000) 1000 100 49 = usd 1000 := by decide

/-- Art. 449: la contribución se deposita "hasta el treinta de septiembre de
cada año". Y "Las compañías que hubieren pagado por lo menos el cincuenta por
ciento de la contribución podrán solicitar al Superintendente autorización
para pagar la segunda cuota hasta el treinta y uno de diciembre del mismo
año." Día del año (1 a 365) hasta el que puede pagarse el saldo: el 30 de
septiembre es el día 273 y el 31 de diciembre el 365, en un año no bisiesto. -/
def ultimoDiaParaElSaldo (contribucion pagadoAl30DeSeptiembre : Nat) (autorizado : Bool) :
    Nat :=
  if autorizado && decide (contribucion ≤ pagadoAl30DeSeptiembre * 2) then 365 else 273

example : ultimoDiaParaElSaldo (usd 1000) (usd 500) true = 365 := by decide
example : ultimoDiaParaElSaldo (usd 1000) (usd 499) true = 273 := by decide

/-! ## Multas (Art. 457) -/

/-- Art. 457: "Las multas previstas en esta Ley podrán imponerse hasta por un
monto de doce salarios básicos unificados del trabajador en general, de acuerdo
con la gravedad de la infracción". Tope en centavos para el año, si se conoce
el salario básico. -/
def topeDeMulta (anio : Nat) : Option Nat :=
  (salarioBasico anio).map (12 * ·)

def multaDentroDelTope (anio multa : Nat) : Bool :=
  match topeDeMulta anio with
  | some t => decide (multa ≤ t)
  | none => false

/-- En 2026 el tope es de US$ 5.784 (doce veces US$ 482). -/
example : topeDeMulta 2026 = some (usd 5784) := by decide
example : multaDentroDelTope 2026 (usd 5784) = true := by decide
example : multaDentroDelTope 2026 (usd 5785) = false := by decide

/-- El tope sube con el salario básico: 2024, 2025 y 2026. -/
example : topeDeMulta 2024 = some (usd 5520) ∧ topeDeMulta 2025 = some (usd 5640) := by decide

end LeyesEcuador.LeyCompanias
