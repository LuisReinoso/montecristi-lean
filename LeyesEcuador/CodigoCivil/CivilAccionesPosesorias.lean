import LeyesEcuador.CodigoCivil.CivilServidumbres
import LeyesEcuador.CodigoCivil.CivilPosesion
import LeyesEcuador.CodigoCivil.CivilObligaciones

/-!
# Acciones posesorias (Código Civil, Arts. 960 a 992)

Autor: Daniel Sánchez

> Art. 962: "No podrá proponer acción posesoria sino el que ha estado en posesión tranquila y no interrumpida un
> año completo. Para el ejercicio de la acción es suficiente la posesión material."

Los montos están en centavos y se redondean hacia abajo (I-01). El tiempo se cuenta en meses completos
(I-1505) y las distancias en centímetros.

Lean prueba que no hay acción posesoria sobre un tránsito (Arts. 926 y 961), que la violencia o la
clandestinidad nunca acortan el año para recuperar (Art. 964), que quien no llega al año de posesión
conserva la acción por despojo violento (Art. 972) y que la recompensa de la acción popular va del diez por
ciento a la tercera parte (Art. 990).
-/

namespace LeyesEcuador.CodigoCivil.AccionesPosesorias

open LeyesEcuador.CodigoCivil

/-! ## Arts. 960 a 964: quién las tiene y hasta cuándo -/

/-- Lo que se posee. -/
inductive Poseido where
  | bienRaiz
  | servidumbre (clase : Servidumbres.Clase)
  /-- Otro derecho real constituido en un bien raíz. -/
  | otroDerechoRealSobreRaiz
  | mueble
  deriving DecidableEq, Repr

/-- Art. 960: las acciones conservan o recuperan "la posesión de bienes raíces o de derechos reales constituidos en ellos." Art. 961:
"Sobre las cosas que no pueden ganarse por prescripción, como las servidumbres no aparentes o discontinuas, no puede haber
acción posesoria." -/
def admiteAccionPosesoria : Poseido → Bool
  | .bienRaiz | .otroDerechoRealSobreRaiz => true
  | .servidumbre c => c.continua && c.aparente
  | .mueble => false

theorem sin_accion_por_el_transito : admiteAccionPosesoria (.servidumbre Servidumbres.transitoPorSenda) = false := rfl

/-- La servidumbre admite acción posesoria justo cuando se gana por prescripción (Art. 926). -/
theorem accion_si_se_gana_por_prescripcion (c : Servidumbres.Clase) :
    admiteAccionPosesoria (.servidumbre c) = Servidumbres.seAdquiere c {} 60 0 := by
  rcases c with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- Qué busca la acción. -/
inductive Fin where
  /-- Mes del acto de molestia. -/
  | conservar (molestia : Nat)
  /-- Mes en que perdió la posesión; mes del último acto de violencia o en que cesó la clandestinidad, si los hubo. -/
  | recuperar (perdida : Nat) (finDelVicio : Option Nat)
  deriving DecidableEq, Repr

/-- Art. 964: las de conservar se cuentan "desde el acto de molestia o embarazo inferido a ella"; las de recuperar, "desde que el
poseedor anterior la ha perdido. Si la nueva posesión ha sido violenta o clandestina, se contará este año desde el último acto de
violencia, o desde que haya cesado la clandestinidad." -/
def inicioDelAnio : Fin → Nat
  | .conservar m => m
  | .recuperar p v => max p (v.getD p)

/-- Arts. 962 y 964: "prescriben al cabo de un año completo". Posesión del actor en meses, más la de los antecesores que agrega (Art.
732). -/
def puedeProponerla (p : Poseido) (propia : PosesionReglas.Tramo) (antecesores : List PosesionReglas.Tramo) (f : Fin)
    (hoy : Nat) : Bool :=
  let posesion := PosesionReglas.sumarPosesiones propia antecesores
  admiteAccionPosesoria p && decide (12 ≤ posesion.meses) && !posesion.viciosa && decide (hoy < inicioDelAnio f + 12)

theorem el_vicio_no_acorta_el_anio (p : Nat) (v : Option Nat) :
    inicioDelAnio (.recuperar p none) ≤ inicioDelAnio (.recuperar p v) := by
  simp only [inicioDelAnio, Option.getD_none, Nat.max_self]
  exact Nat.le_max_left _ _

/-- Perdida en el mes 20 a escondidas hasta el mes 30: hay acción hasta el 41. -/
example : puedeProponerla .bienRaiz ⟨12, false⟩ [] (.recuperar 20 (some 30)) 41 = true ∧
    puedeProponerla .bienRaiz ⟨12, false⟩ [] (.recuperar 20 none) 32 = false ∧
    puedeProponerla .bienRaiz ⟨7, false⟩ [] (.conservar 20) 21 = false ∧
    puedeProponerla .bienRaiz ⟨7, false⟩ [⟨5, false⟩] (.conservar 20) 21 = true := by decide

/-! ## Arts. 966, 968, 971 y 972: sentencia, inscripción y despojo -/

/-- Art. 966: las sentencias contra el usufructuario, el usuario o el que tiene habitación "obligan al propietario; menos si se
tratare de la posesión del dominio de la finca o de derechos anexos a él, en cuyo caso no valdrá la sentencia contra el
propietario que no haya intervenido en el juicio." -/
def obligaAlPropietario (sobreElDominio propietarioIntervino : Bool) : Bool := !sobreElDominio || propietarioIntervino

/-- Art. 968: "La posesión de los derechos inscritos se prueba por la inscripción; y mientras ésta subsista, y con tal que haya
durado un año completo, no es admisible ninguna prueba de posesión con que se pretenda impugnarla." -/
def cabePruebaContraLaInscripcion (subsiste : Bool) (mesesInscrita : Nat) : Bool :=
  !subsiste || decide (mesesInscrita < 12)

example : cabePruebaContraLaInscripcion true 11 = true ∧ cabePruebaContraLaInscripcion true 12 = false := by decide

/-- Contra quién se pide la restitución. -/
inductive Tenedor where
  | usurpador
  /-- Su posesión se deriva de la del usurpador; dice si está de mala fe. -/
  | tercero (malaFe : Bool)
  deriving DecidableEq, Repr

/-- Art. 971: no indemnizan "sino el usurpador mismo, o el tercero de mala fe; y habiendo varias personas obligadas, todas lo serán in
sólidum." -/
def debeIndemnizar : Tenedor → Bool
  | .usurpador => true
  | .tercero m => m

/-- Lo que se puede exigir a cada uno: todo el daño, porque la obligación es solidaria. -/
def exigibleACadaUno (daño obligados : Nat) (t : Tenedor) : Nat :=
  if debeIndemnizar t then Obligaciones.exigibleAUnDeudor daño obligados true else 0

example : exigibleACadaUno (usd 900) 2 .usurpador = usd 900 ∧ exigibleACadaUno (usd 900) 2 (.tercero false) = 0 := by decide

/-- Art. 972: el despojado violentamente "sea de la posesión, sea de la mera tenencia", que no pueda proponer acción posesoria pide que
se restablezcan las cosas "sin que para esto necesite probar más que el despojo violento". "Este derecho prescribe en seis
meses." -/
def restablecimientoPorDespojo (violento : Bool) (mesesDesdeElDespojo : Nat) : Bool :=
  violento && decide (mesesDesdeElDespojo < 6)

/-- Con siete meses de posesión no hay acción posesoria, pero sí por el despojo violento. -/
example : puedeProponerla .bienRaiz ⟨7, false⟩ [] (.recuperar 20 none) 23 = false ∧
    restablecimientoPorDespojo true 3 = true ∧ restablecimientoPorDespojo true 6 = false := by decide

/-! ## Arts. 974 y 975: obra nueva -/

/-- Obra que se quiere denunciar. -/
inductive Obra where
  /-- En el suelo que posee el denunciante. -/
  | enSueloQuePosee
  /-- Para precaver la ruina: si se reduce a lo estrictamente necesario y si se restituyen las cosas a costa del dueño. -/
  | contraLaRuina (soloLoNecesario restituye : Bool)
  /-- Limpieza de caminos, acequias o cañerías. -/
  | limpieza
  /-- En el predio sirviente, y embaraza el goce de la servidumbre. -/
  | embarazaLaServidumbre
  /-- Se sustenta en edificio ajeno; dice si este debe esa servidumbre. -/
  | sustentadaEnEdificioAjeno (sujetoAEsaServidumbre : Bool)
  /-- Voladiza que atraviesa el plan vertical de la línea divisoria. -/
  | voladiza
  deriving DecidableEq, Repr

/-- Art. 974: el poseedor pide que se prohíba "toda obra nueva que se trate de construir en el suelo de que está en posesión"; no la
necesaria para precaver la ruina "siempre que se reduzcan a lo estrictamente necesario para ello, y que, terminadas, se
restituyan las cosas al estado anterior", ni los trabajos para "mantener la debida limpieza en los caminos, acequias, cañerías".
Art. 975: son denunciables las que "embarazan el goce de una servidumbre", las que se sustentan en edificio ajeno "que no esté sujeto
a tal servidumbre" y "toda obra voladiza que atraviesa el plan vertical de la línea divisoria de dos predios, aunque no se apoye
sobre el predio ajeno". -/
def denunciable : Obra → Bool
  | .enSueloQuePosee | .embarazaLaServidumbre | .voladiza => true
  | .contraLaRuina necesario restituye => !(necesario && restituye)
  | .limpieza => false
  | .sustentadaEnEdificioAjeno sujeto => !sujeto

/-! ## Arts. 976, 978, 981 y 984: ruina y aguas -/

/-- Lo que ordena el juez. -/
inductive OrdenPorRuina where
  | caucion
  | reparar
  | derribar
  deriving DecidableEq, Repr

/-- Art. 976: se manda derribar el edificio "si estuviere tan deteriorado que no admita reparación"; si la admite, "se le ordene hacerla
inmediatamente". "Si el daño que se teme no fuere grave, bastará que el querellado rinda caución". -/
def ordenPorRuina (dañoGrave admiteReparacion : Bool) : OrdenPorRuina :=
  if !dañoGrave then .caucion else if admiteReparacion then .reparar else .derribar

/-- Por qué cayó el edificio. -/
inductive Caida where
  | porSuMalaCondicion
  /-- Caso fortuito; dice si se probó que sin el mal estado no lo hubiera derribado. -/
  | casoFortuito (sinElMalEstadoNoCaia : Bool)
  deriving DecidableEq, Repr

/-- Art. 978: practicada la citación, si cae por su mala condición "se indemnizará de todo perjuicio a los vecinos"; si cae por caso
fortuito no, "a menos de probarse que el caso fortuito, sin el mal estado del edificio, no lo hubiere derribado. No habrá lugar a
indemnización, si no hubiere precedido citación de la querella." -/
def indemnizaLaCaida (huboCitacion : Bool) (c : Caida) : Bool :=
  huboCitacion &&
    match c with
    | .porSuMalaCondicion => true
    | .casoFortuito p => p

example : indemnizaLaCaida false .porSuMalaCondicion = false ∧ indemnizaLaCaida true (.casoFortuito true) = true := by decide

/-- Art. 981: la acción contra obras que desvían aguas alcanza a "las ya hechas, mientras no haya transcurrido tiempo bastante para
constituir un derecho de servidumbre. Pero ninguna prescripción se admitirá en favor de las obras que corrompan el aire". El tiempo
bastante es el del Art. 926 (I-1538). -/
def cabeContraLaObraHecha (clase : Servidumbres.Clase) (meses : Nat) (corrompeElAire : Bool) : Bool :=
  corrompeElAire || !Servidumbres.seAdquiere clase {} meses 0

example : cabeContraLaObraHecha ⟨true, true⟩ 59 false = true ∧ cabeContraLaObraHecha ⟨true, true⟩ 60 false = false ∧
    cabeContraLaObraHecha ⟨true, true⟩ 600 true = true := by decide

/-- Art. 984: por las aguas que se derraman por negligencia se resarce el perjuicio, "y para que, en caso de reincidencia, se le pague
el doble de lo que el perjuicio importare." -/
def pagoPorDerrame (perjuicio : Nat) (reincidente : Bool) : Nat := if reincidente then 2 * perjuicio else perjuicio

/-! ## Arts. 985 y 986: árboles y plantas -/

/-- Lo que se planta. -/
inductive Planta where
  /-- Árbol común. -/
  | arbol
  /-- Árbol que extiende a gran distancia sus raíces; distancia que ordena el juez, en centímetros. -/
  | arbolDeRaicesLargas (ordenada : Nat)
  | hortalizaOFlor
  deriving DecidableEq, Repr

/-- Art. 985: el dueño de una casa impide "que se planten árboles a menos distancia que la de quince decímetros, ni hortalizas o flores a
menos distancia que la de cinco decímetros." Para los de raíces largas, "el máximo de la distancia señalada por el juez será de cinco
metros." -/
def distanciaMinima : Planta → Nat
  | .arbol => 150
  | .arbolDeRaicesLargas d => max 150 (min d 500)
  | .hortalizaOFlor => 50

/-- Art. 985: el derecho subsiste contra lo plantado, "a menos que la plantación haya precedido a la construcción de las paredes." -/
def puedeImpedirla (p : Planta) (distancia : Nat) (plantadaAntesDeLaPared : Bool) : Bool :=
  !plantadaAntesDeLaPared && decide (distancia < distanciaMinima p)

theorem nunca_mas_de_cinco_metros (p : Planta) : distanciaMinima p ≤ 500 := by
  cases p <;> simp only [distanciaMinima] <;> omega

example : puedeImpedirla .arbol 149 false = true ∧ puedeImpedirla .arbol 150 false = false ∧
    puedeImpedirla (.arbolDeRaicesLargas 800) 499 false = true ∧ puedeImpedirla .arbol 10 true = false := by decide

/-- Lo que el dueño del suelo hace con el árbol que lo invade. -/
inductive Remedio where
  /-- Exigir al vecino que corte. -/
  | exigirElCorte
  /-- Cortar él mismo. -/
  | cortarElMismo
  deriving DecidableEq, Repr

/-- Art. 986: puede "exigir que se corte la parte excedente de las ramas, y cortar él mismo las raíces. Lo cual se entiende aún cuando el
árbol esté plantado a la distancia debida." La distancia no cambia el remedio. -/
def remedioContraLaInvasion (sonRaices : Bool) (_aDistanciaDebida : Bool) : Remedio :=
  if sonRaices then .cortarElMismo else .exigirElCorte

/-! ## Arts. 988, 990 y 992: varios dueños, acción popular y plazo -/

/-- Art. 988: la indemnización por una obra de muchos "se repartirá entre todos, por igual, sin perjuicio de que los gravados con esta
indemnización la dividan entre sí, a prorrata de la parte que tenga cada uno en la obra." Lo que paga cada uno al vecino y lo que
soporta al final. -/
def cuotaAnteElVecino (indemnizacion dueños : Nat) : Nat := indemnizacion / dueños

def cuotaFinal (indemnizacion : Nat) (partes : List Nat) : List Nat := repartir indemnizacion partes

/-- El dueño del 75 % paga la mitad al vecino y luego completa hasta sus tres cuartas partes. -/
example : cuotaAnteElVecino (usd 800) 2 = usd 400 ∧ cuotaFinal (usd 800) [3, 1] = [usd 600, usd 200] := by decide

/-- Art. 990: al actor popular se le recompensa "a costa del querellado, con una suma que no baje de la décima, ni exceda de la tercera
parte de lo que cueste la demolición o enmienda o el resarcimiento del daño". Límites entre los que fija el juez. -/
def recompensa (costo : Nat) : Nat × Nat := (costo / 10, costo / 3)

/-- Art. 990: si se castiga con pena pecuniaria, "se adjudique al actor la mitad." -/
def parteDeLaMulta (multa : Nat) : Nat := multa / 2

theorem la_recompensa_tiene_margen (c : Nat) : (recompensa c).1 ≤ (recompensa c).2 := by
  simp only [recompensa]
  omega

example : recompensa (usd 3000) = (usd 300, usd 1000) := by decide

/-- Las acciones de este Título. -/
inductive AccionEspecial where
  | indemnizacionDelDaño
  /-- Precaver el daño; dice si hay justo motivo de temerlo. -/
  | precaverElDaño (justoTemor : Bool)
  /-- Contra una obra nueva, por la vía posesoria. -/
  | contraObraNueva
  deriving DecidableEq, Repr

/-- Art. 992: las de indemnización "prescriben al cabo de un año completo. Las dirigidas a precaver el daño no prescriben mientras haya
justo motivo de temerlo." Contra la obra nueva, pasado el año, el denunciado es amparado en el juicio posesorio y queda solo "la vía
ordinaria". -/
def enTiempo (a : AccionEspecial) (meses : Nat) : Bool :=
  match a with
  | .indemnizacionDelDaño | .contraObraNueva => decide (meses < 12)
  | .precaverElDaño temor => temor

/-- Art. 992: la vía ordinaria contra la obra nueva cae "cuando, según las reglas dadas para la servidumbre, haya prescrito el derecho." -/
def quedaLaViaOrdinaria (clase : Servidumbres.Clase) (meses : Nat) : Bool :=
  !enTiempo .contraObraNueva meses && !Servidumbres.seAdquiere clase {} meses 0

/-- Contra una obra a la vista y permanente la vía ordinaria dura del primero al quinto año. -/
example : quedaLaViaOrdinaria ⟨true, true⟩ 11 = false ∧ quedaLaViaOrdinaria ⟨true, true⟩ 12 = true ∧
    quedaLaViaOrdinaria ⟨true, true⟩ 60 = false := by decide

end LeyesEcuador.CodigoCivil.AccionesPosesorias
