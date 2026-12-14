import LeyesEcuador.Constitucion.Elecciones

/-!
# Voto, día de elecciones, nulidad y posesión (Código de la Democracia, Arts. 11, 14, 15, 91, 92, 114, 115, 118, 123, 137 y 147)

Autor: Daniel Sánchez

Quién vota y quién puede hacerlo sin obligación, a qué hora se abre y se cierra
la votación, cuándo se anula una elección y en qué fecha se posesionan los
electos. Las horas van en minutos desde la medianoche.
-/

namespace LeyesEcuador.CodigoDemocracia

open Constitucion

/-! ## Quién vota -/

/-- Art. 11, numeral 2: el voto es facultativo para las personas que enumera
el Art. 62 de la Constitución y además para "las personas analfabetas". -/
def votoArt11 (e : Elector) (analfabeta : Bool) : Voto :=
  if analfabeta && voto e == .obligatorio then .facultativo else voto e

/-- Para quien sabe leer, el Art. 11 dice lo mismo que el Art. 62. -/
theorem art11_es_art62 (e : Elector) : votoArt11 e false = voto e := by
  simp [votoArt11]

/-- Para una persona analfabeta de 30 años el Código hace facultativo un voto
que el Art. 62 hace obligatorio (I-1020). -/
example : voto { edad := 30 } = .obligatorio ∧ votoArt11 { edad := 30 } true = .facultativo := by
  decide

/-- El Art. 11 nunca vuelve obligatorio un voto que la Constitución hace
facultativo. -/
theorem art11_no_obliga_mas (e : Elector) (a : Bool) (h : votoArt11 e a = .obligatorio) :
    voto e = .obligatorio := by
  unfold votoArt11 at h
  split at h
  · simp at h
  · exact h

/-- Art. 11: el voto es facultativo también "para las extranjeras y extranjeros
desde los dieciséis años de edad que hayan residido legalmente en el país al
menos cinco años y se hubieren inscrito en el Registro Electoral". -/
def votoExtranjeroArt11 (edad aniosResidenciaLegal : Nat) (inscrito : Bool) : Voto :=
  if 16 ≤ edad && 5 ≤ aniosResidenciaLegal && inscrito then .facultativo else .sinDerecho

/-- Quien vota así cumple los cinco años del Art. 63 de la Constitución. -/
theorem extranjero_cumple_art63 (e a : Nat) (i : Bool) (h : votoExtranjeroArt11 e a i = .facultativo) :
    tieneVotoExtranjero a = true := by
  unfold votoExtranjeroArt11 at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [tieneVotoExtranjero, aniosResidenciaVotoExtranjero]
    exact decide_eq_true hc.1.2
  · simp at h

/-- Art. 14: el goce de los derechos políticos se suspende por las dos causas
del Art. 64 de la Constitución y además "Cuando el Tribunal Contencioso
Electoral haya declarado en sentencia ejecutoriada la responsabilidad por el
cometimiento de alguna infracción de las tipificadas en esta ley con esa
sanción". -/
def suspendidoPorArt14 (interdiccion insolvenciaNoFraudulenta condena sentenciaTCE : Bool) :
    Bool :=
  suspendidoPorArt64 interdiccion insolvenciaNoFraudulenta condena || sentenciaTCE

theorem art14_amplia_art64 (i n c : Bool) :
    suspendidoPorArt14 i n c false = suspendidoPorArt64 i n c := by
  simp [suspendidoPorArt14]

/-! ## El día de las elecciones -/

/-- Art. 114: las juntas se instalan "A las seis horas treinta (06h30)" y en el
exterior "a las ocho horas treinta (08h30) del día señalado en la convocatoria".
Art. 115: la votación empieza "A las siete horas (07h00) en el territorio
nacional y a las nueve horas (09h00) en el exterior". Art. 118: "El sufragio
terminará a las diecisiete horas (17h00) en el territorio nacional y a las
diecinueve horas (19h00) en el exterior". -/
def instalacion (exterior : Bool) : Nat := if exterior then 8 * 60 + 30 else 6 * 60 + 30

def apertura (exterior : Bool) : Nat := if exterior then 9 * 60 else 7 * 60

def cierre (exterior : Bool) : Nat := if exterior then 19 * 60 else 17 * 60

/-- Art. 118: quienes están en la fila al cierre "no podrán votar pero se les
entregará un certificado provisional de presentación". -/
def puedeVotarA (exterior : Bool) (minuto : Nat) : Bool :=
  apertura exterior ≤ minuto && minuto < cierre exterior

/-- La votación dura diez horas, dentro y fuera del país, y la junta se instala
media hora antes de abrir. -/
theorem diez_horas (x : Bool) :
    cierre x - apertura x = 10 * 60 ∧ apertura x - instalacion x = 30 := by
  cases x <;> decide

example : puedeVotarA false (17 * 60) = false := by decide
example : puedeVotarA false (17 * 60 - 1) = true := by decide

/-- Art. 123: "Durante el día de las elecciones, treinta y seis (36) horas antes
y doce (12) después, no se permitirá la venta, la distribución o el consumo de
bebidas alcohólicas." `hora` se cuenta desde la medianoche que abre el día de
las elecciones; las horas anteriores son negativas. -/
def prohibidoAlcohol (hora : Int) : Bool := -36 ≤ hora && hora < 24 + 12

/-- La prohibición dura tres días completos. -/
theorem ley_seca_72_horas : (24 + 12) - (-36 : Int) = 72 := by decide

example : prohibidoAlcohol (-36) = true := by decide
example : prohibidoAlcohol (-37) = false := by decide
example : prohibidoAlcohol 36 = false := by decide

/-- Art. 15: "Únicamente si el Presidente de la República decreta el estado de
excepción, se podrá convocar a las reservas en los treinta días anteriores y
durante los ocho días posteriores a los procesos electorales." `dia` es
negativo antes de la elección. -/
def puedeConvocarReservas (estadoDeExcepcion : Bool) (dia : Int) : Bool :=
  if -30 ≤ dia && dia ≤ 8 then estadoDeExcepcion else true

/-! ## Resultados y nulidad -/

/-- Art. 137: la notificación de los resultados "se efectuará en el plazo de un
día". "De la adjudicación de dignidades en elecciones unipersonales o de
binomio, no cabe recurso subjetivo contencioso electoral." En las pluripersonales
el recurso va "en el plazo de tres días contados a partir de la notificación de
los resultados". -/
def admiteRecursoAdjudicacion (pluripersonal : Bool) (dias : Nat) : Bool :=
  pluripersonal && dias ≤ 3

/-- Lo que el Art. 147 necesita saber de una elección. -/
structure ResultadoElectoral where
  juntas : Nat
  juntasConVotacionNula : Nat
  juntasSinInstalarOSuspendidas : Nat
  /-- Si esas juntas afectan los resultados definitivos. -/
  afectaResultado : Bool
  votosNulos : Nat
  /-- Votos de todas las candidaturas o listas juntas. -/
  votosCandidaturas : Nat
  deriving Repr

/-- Art. 147: se anula la elección "Cuando se hubiera declarado la nulidad de
las votaciones en al menos el treinta por ciento de juntas receptoras del voto,
siempre que esto afecte los resultados definitivos"; cuando no se instalaron o
se suspendieron "en al menos el treinta por ciento de juntas receptoras del
voto", con la misma condición; y "Cuando los votos nulos superen a los votos de
la totalidad de candidatas o candidatos". Las dos primeras causales se cuentan
por separado (I-1021). -/
def nulidadDeLaEleccion (r : ResultadoElectoral) : Bool :=
  (alMenos 30 100 r.juntasConVotacionNula r.juntas && r.afectaResultado)
    || (alMenos 30 100 r.juntasSinInstalarOSuspendidas r.juntas && r.afectaResultado)
    || r.votosCandidaturas < r.votosNulos

/-- Con 100 juntas, 20 anuladas y 20 sin instalar no anulan la elección, aunque
juntas pasen del 30 %. -/
example : nulidadDeLaEleccion
    { juntas := 100, juntasConVotacionNula := 20, juntasSinInstalarOSuspendidas := 20,
      afectaResultado := true, votosNulos := 0, votosCandidaturas := 1000 } = false := by decide

/-- La tercera causal no pide que se afecte el resultado. -/
theorem nulos_anulan_siempre (r : ResultadoElectoral) (h : r.votosCandidaturas < r.votosNulos) :
    nulidadDeLaEleccion r = true := by
  simp [nulidadDeLaEleccion, h]

/-! ## Posesión -/

/-- Art. 91: la Presidencia se posesiona "el veinte y cuatro de mayo del año de
su elección"; los asambleístas se instalan "diez días antes que lo haga la
Presidenta o Presidente de la República"; los representantes al Parlamento
Andino, "cinco días antes"; las autoridades locales "se posesionarán y
entrarán en funciones el catorce de mayo del año de su elección". Los días son
de mayo. -/
def posesionPresidencia : Nat := 24

def instalacionAsamblea : Nat := posesionPresidencia - 10

def posesionParlamentoAndino : Nat := posesionPresidencia - 5

def posesionAutoridadesLocales : Nat := 14

/-- La Asamblea se instala el mismo día en que se posesionan las autoridades
locales. -/
theorem asamblea_y_locales_el_mismo_dia : instalacionAsamblea = posesionAutoridadesLocales := rfl

/-- Art. 91: en elecciones anticipadas o tras una revocatoria, la posesión "no
podrá ser posterior a quince días contados desde la fecha de la proclamación de
resultados". -/
def posesionAnticipadaATiempo (dias : Nat) : Bool := dias ≤ 15

/-- Art. 92: la primera reunión de los Consejos Provinciales es "en el décimo
quinto día posterior a la posesión de las alcaldesas y los alcaldes". -/
def primeraReunionConsejoProvincial : Nat := posesionAutoridadesLocales + 15

/-- El 29 de mayo, cinco días después de la posesión presidencial. -/
theorem consejo_provincial_29_de_mayo :
    primeraReunionConsejoProvincial = 29 ∧
      primeraReunionConsejoProvincial = posesionPresidencia + 5 := ⟨rfl, rfl⟩

end LeyesEcuador.CodigoDemocracia
