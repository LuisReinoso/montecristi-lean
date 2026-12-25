import LeyesEcuador.CodigoCivil.CivilServidumbres

/-!
# Servidumbres de acueducto, luz, vista y aguas lluvias (Código Civil, Arts. 898 a 923)

Autor: Daniel Sánchez

> La parte inferior de la ventana distará del suelo de la vivienda a que da luz, tres metros a lo menos.

Los montos están en centavos y se redondean hacia abajo (I-01). Las distancias van en centímetros y el
tiempo en meses completos (I-1505). La cita es del Art. 919.

Lean prueba que por el acueducto se paga siempre más que el suelo ocupado (Art. 904), que quien pasa sus
aguas por un acueducto ajeno no paga el diez por ciento (Art. 907) y que hacer medianera la pared cierra
el derecho a la ventana (Arts. 918 y 921).
-/

namespace LeyesEcuador.CodigoCivil.Acueducto

open LeyesEcuador.CodigoCivil

/-! ## Arts. 898 a 900: quién la impone y sobre qué -/

/-- A favor de quién se pide. -/
inductive Beneficiado where
  /-- Heredad que carece de las aguas necesarias para sementeras, plantaciones o pastos. -/
  | heredadSinAguaParaCultivo
  /-- Pueblo que las necesita para el servicio doméstico. -/
  | puebloParaServicioDomestico
  /-- Establecimiento industrial, para mover sus máquinas. -/
  | industriaParaSusMaquinas
  | otro
  deriving DecidableEq, Repr

/-- Art. 898: "Toda heredad está sujeta a la servidumbre de acueducto y sus conexas" en favor de otra que carezca de agua
"para el cultivo de sementeras, plantaciones o pastos", de un pueblo "para el servicio doméstico de los habitantes" o de un
establecimiento industrial "para el movimiento de sus máquinas". -/
def puedeImponerla : Beneficiado → Bool
  | .otro => false
  | _ => true

/-- Una casa con sus corrales, patios, huertas y jardines. Meses contados desde un mismo origen. -/
structure Casa where
  construida : Nat
  deriving DecidableEq, Repr

/-- El juicio en que se pide el acueducto. -/
structure Juicio where
  citacion : Nat
  /-- Meses que estuvo suspendido el juicio. -/
  mesesSuspendido : Nat
  /-- Meses desde la última notificación de la sentencia sin empezar la acequia. -/
  mesesSinConstruir : Nat
  deriving DecidableEq, Repr

/-- Art. 899: las casas y sus dependencias "no están sujetos a la servidumbre de acueducto." Art. 900: no cuentan las
construidas "con posterioridad a la citación de la demanda", regla que cae "si se suspendiere por un año la continuación del
juicio propuesto o se dejase pasar un año, desde la última notificación de la sentencia". ¿Queda la casa a salvo? -/
def casaASalvo (c : Casa) (j : Juicio) : Bool :=
  decide (c.construida ≤ j.citacion) || decide (12 ≤ j.mesesSuspendido) || decide (12 ≤ j.mesesSinConstruir)

/-- La casa levantada después de la citación solo se salva por la demora de un año. -/
example : casaASalvo ⟨5⟩ ⟨3, 0, 0⟩ = false ∧ casaASalvo ⟨5⟩ ⟨3, 0, 12⟩ = true ∧ casaASalvo ⟨2⟩ ⟨3, 0, 0⟩ = true := by
  decide

/-! ## Art. 903: rumbo -/

/-- Un trazado posible. -/
structure Rumbo where
  permiteElLibreDescenso : Bool
  excesivamenteDispendioso : Bool
  /-- Longitud en metros. -/
  largo : Nat
  /-- Perjuicio probado a los terrenos cultivados, en centavos. -/
  perjuicioProbado : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 903: el rumbo debe permitir "el libre descenso de las aguas, y que, por la naturaleza del suelo, no haga
excesivamente dispendiosa la obra." -/
def rumboAdmisible (r : Rumbo) : Bool := r.permiteElLibreDescenso && !r.excesivamenteDispendioso

/-- Art. 903: va "por el rumbo que menos perjuicios ocasione a los terrenos cultivados. El rumbo más corto se mirará como el
menos perjudicial a la heredad sirviente y el menos costoso al interesado, si no se probare lo contrario." ¿Se prefiere `a`
sobre `b`? Con el perjuicio probado en los dos, decide el perjuicio; si no, el largo. -/
def prefiereRumbo (a b : Rumbo) : Bool :=
  rumboAdmisible a &&
    (!rumboAdmisible b ||
      match a.perjuicioProbado, b.perjuicioProbado with
      | some x, some y => decide (x < y)
      | _, _ => decide (a.largo < b.largo))

example : prefiereRumbo ⟨true, false, 200, none⟩ ⟨true, false, 300, none⟩ = true ∧
    prefiereRumbo ⟨true, false, 200, some 500⟩ ⟨true, false, 300, some 100⟩ = false ∧
    prefiereRumbo ⟨false, false, 100, none⟩ ⟨true, false, 300, none⟩ = false := by decide

/-! ## Arts. 904 y 906 a 908: precio -/

/-- Art. 904: el espacio "a cada uno de los costados, que no bajará de un metro de anchura en toda la extensión de su curso,
y podrá ser mayor por convenio de las partes, o por disposición del juez". Anchura de cada costado, en centímetros. -/
def anchuraDelCostado (fijada : Option Nat) : Nat := max 100 (fijada.getD 100)

/-- Superficie que se paga, en centímetros por metro de largo del acueducto: el canal y los dos costados. -/
def franja (anchoDelCanal costado : Nat) : Nat := anchoDelCanal + 2 * costado

/-- Un canal de 80 cm ocupa una franja de 2,80 m. -/
example : franja 80 (anchuraDelCostado none) = 280 ∧ anchuraDelCostado (some 60) = 100 ∧
    anchuraDelCostado (some 150) = 150 := by decide

/-- Art. 904: se paga "el precio de todo el terreno que fuere ocupado por el acueducto"; el del espacio lateral; "y un diez por
ciento más sobre la suma total." "Tendrá, además, derecho para que se le indemnice de cualquier perjuicio". El recargo va
sobre los dos terrenos, no sobre los perjuicios (I-1536). Es la cuenta del texto; hoy se paga la de
`indemnizacionPorAcueducto` (I-1543). Art. 908: a las obras nuevas para meter más agua se aplica "lo
dispuesto en el Art. 904." -/
def pagoPorAcueducto (terreno costados perjuicios : Nat) : Nat :=
  terreno + costados + porcentaje 10 (terreno + costados) + perjuicios

theorem se_paga_mas_que_el_suelo (t c p : Nat) : t + c ≤ pagoPorAcueducto t c p := by
  simp only [pagoPorAcueducto]
  omega

example : pagoPorAcueducto (usd 400) (usd 600) (usd 50) = usd 1150 := by decide

/-- Lo que se paga hoy por la servidumbre de acueducto (I-1543). La Ley Orgánica de Recursos
Hídricos, Art. 98 (R.O.-2S. 305, 6-VIII-2014), indemniza según los daños que cause la servidumbre:
el suelo cuenta como un daño más y no hay recargo. La sentencia 45-15-IN/22 declaró
inconstitucional esa ley por la forma y la mantuvo vigente hasta que haya otra. -/
def indemnizacionPorAcueducto (sueloPerdido otrosDanios : Nat) : Nat := sueloPerdido + otrosDanios

/-- Si se pierde todo el suelo ocupado, la diferencia con el Art. 904 es el diez por ciento. -/
theorem ley_de_aguas_sin_recargo (t c p : Nat) :
    indemnizacionPorAcueducto (t + c) p + porcentaje 10 (t + c) = pagoPorAcueducto t c p := by
  simp only [indemnizacionPorAcueducto, pagoPorAcueducto]
  omega

/-- Extinción de una servidumbre de agua. -/
structure ExtincionDeAgua where
  obrasNoEjecutadasATiempo : Bool := false
  /-- Meses completos sin uso y si pasó algún día más. -/
  mesesSinUso : Nat := 0
  algunDiaMas : Bool := false
  faltaDeUsoJustificada : Bool := false
  objetoCumplido : Bool := false
  usoDistintoDelAutorizado : Bool := false
  /-- Terminó el plazo de una servidumbre temporal; en las demás el fin de un plazo no cuenta. -/
  finDelPlazoTemporal : Bool := false
  deriving DecidableEq, Repr

/-- Las servidumbres de agua se extinguen con las causas de la Ley de Recursos Hídricos, Art. 102, y
no con los diez años del Art. 929 (I-1543). La falta de uso debe ser injustificada y de más de un
año. -/
def extinguidaPorLaLeyDeAguas (e : ExtincionDeAgua) : Bool :=
  e.obrasNoEjecutadasATiempo || e.objetoCumplido || e.usoDistintoDelAutorizado || e.finDelPlazoTemporal ||
    (!e.faltaDeUsoJustificada &&
      (decide (12 < e.mesesSinUso) || (e.mesesSinUso == 12 && e.algunDiaMas)))

/-- Trece meses sin usar el canal, sin justificarlo, extinguen el acueducto. Con el Código Civil
harían falta diez años y un acto contrario. -/
example : extinguidaPorLaLeyDeAguas { mesesSinUso := 13 } = true ∧
    extinguidaPorLaLeyDeAguas { mesesSinUso := 12 } = false ∧
    extinguidaPorLaLeyDeAguas { mesesSinUso := 13, faltaDeUsoJustificada := true } = false ∧
    Servidumbres.extinguida { mesesSinGozar := 13 } = false := by decide

/-- Art. 906: el dueño del acueducto impide "toda plantación u obra nueva en el espacio lateral de que habla el Art. 904."
Distancia de la plantación al canal, en centímetros. -/
def puedeImpedirLaPlantacion (distancia costado : Nat) : Bool := decide (distancia < costado)

/-- Art. 907: el dueño de un acueducto se opone a otro nuevo "ofreciendo paso por el suyo a las aguas", y se le paga el suelo
ocupado, incluso el espacio lateral, "a prorrata del nuevo volumen de agua introducido en él, y se le reembolsará, además, en
la misma proporción lo que valiere la obra". La proporción es el volumen nuevo sobre el total (I-1537). -/
def pagoPorPasarPorElAjeno (suelo obra volumenAntiguo volumenNuevo : Nat) : Nat :=
  (suelo + obra) * volumenNuevo / (volumenAntiguo + volumenNuevo)

/-- Art. 907: si hay que ensanchar, paga "el nuevo terreno ocupado por él, y por el espacio lateral, y cualquier otro
perjuicio, pero sin el diez por ciento de recargo." -/
def pagoPorEnsanchar (terreno costados perjuicios : Nat) : Nat := terreno + costados + perjuicios

theorem ensanchar_sin_recargo (t c p : Nat) :
    pagoPorEnsanchar t c p + porcentaje 10 (t + c) = pagoPorAcueducto t c p := by
  simp only [pagoPorEnsanchar, pagoPorAcueducto]
  omega

/-- Se dobla el agua: paga la mitad del suelo y de la obra. -/
example : pagoPorPasarPorElAjeno (usd 1000) (usd 3000) 50 50 = usd 2000 := by decide

/-! ## Arts. 910, 912 y 916: abandono y número de acequias -/

/-- Art. 910: "Abandonado un acueducto, vuelve el terreno a la propiedad y uso exclusivo del dueño de la heredad sirviente, sin
obligación de restituir nada de lo que se le pagó por el valor del suelo." -/
def restituyePorAbandonoDelAcueducto (_pagado : Nat) : Nat := 0

/-- Es lo contrario del tránsito que deja de ser indispensable, donde se devuelve el valor del terreno (Art. 885). -/
theorem al_reves_que_el_transito (v : Nat) (h : 0 < v) :
    restituyePorAbandonoDelAcueducto v < Servidumbres.restituyeAlExonerarse .porOtrosPredios v := h

/-- Art. 912: "no podrán abrir en el predio sirviente sino una sola acequia"; destruida o abandonada, van por otro punto. La
autoridad impone dos o más "siempre que no disminuyere apreciablemente el valor comercial del predio sirviente" y "previo
informe técnico que demuestre la necesidad y utilidad". ¿Cabe una acequia más? -/
def cabeOtraAcequia (enUso : Nat) (bajaApreciablementeElValor informeTecnico : Bool) : Bool :=
  enUso == 0 || (!bajaApreciablementeElValor && informeTecnico)

example : cabeOtraAcequia 0 true false = true ∧ cabeOtraAcequia 1 false false = false ∧ cabeOtraAcequia 1 false true = true := by
  decide

/-- Art. 916: si el que abre una toma o acequia "abandonare la obra por más de un año, se entenderá que ha renunciado su
derecho". Meses completos de abandono y si pasó algún día más. -/
def renuncioALaToma (mesesCompletos : Nat) (algunDiaMas : Bool) : Bool :=
  decide (12 < mesesCompletos) || (mesesCompletos == 12 && algunDiaMas)

/-- Un año exacto no basta: el artículo pide más de un año. -/
example : renuncioALaToma 12 false = false ∧ renuncioALaToma 12 true = true := by decide

/-! ## Arts. 918, 919, 921 y 922: luz y vista -/

/-- Art. 918: "No se puede abrir ventana o tronera de ninguna clase en una pared medianera, sin consentimiento del condueño."
En la que no lo es, o en su parte no medianera, el dueño las abre "en el número y de las dimensiones que quiera." -/
def puedeAbrirVentana (esaParteEsMedianera consienteElCondueño : Bool) : Bool :=
  !esaParteEsMedianera || consienteElCondueño

/-- Art. 921: "Si la pared divisoria llega a ser medianera, cesa la servidumbre legal de luz, y sólo tiene cabida la
voluntaria, determinada por mutuo consentimiento de ambos dueños." -/
theorem medianera_cierra_la_ventana (c : Bool) : puedeAbrirVentana true c = c := rfl

/-- Una ventana de luz. Medidas en milímetros la malla y en centímetros la altura. -/
structure Ventana where
  rejasDeHierro : Bool
  /-- Abertura de la malla, en milímetros. -/
  malla : Nat
  /-- De la parte inferior de la ventana al suelo de la vivienda, en centímetros. -/
  alturaDesdeElSuelo : Nat
  deriving DecidableEq, Repr

/-- Art. 919: rejas de hierro, red "cuyas mallas tengan tres centímetros de abertura o menos" y la parte inferior a "tres
metros a lo menos" del suelo de la vivienda. -/
def ventanaDeLuzLegal (v : Ventana) : Bool :=
  v.rejasDeHierro && decide (v.malla ≤ 30) && decide (300 ≤ v.alturaDesdeElSuelo)

example : ventanaDeLuzLegal ⟨true, 30, 300⟩ = true ∧ ventanaDeLuzLegal ⟨true, 31, 300⟩ = false ∧
    ventanaDeLuzLegal ⟨true, 30, 299⟩ = false := by decide

/-- Art. 922: no se tienen ventanas o balcones con vista al predio vecino "a menos que se interponga una distancia de tres
metros." "No siendo paralelos los dos planos, se aplicará la misma medida a la menor distancia entre ellos." Distancias
en centímetros entre la línea más sobresaliente y la divisoria. -/
def vistaPermitida (distancias : List Nat) : Bool := distancias.all fun d => decide (300 ≤ d)

/-- El balcón oblicuo se mide por su punto más cercano. -/
example : vistaPermitida [300] = true ∧ vistaPermitida [420, 290] = false := by decide

/-! ## Art. 923: aguas lluvias -/

/-- A dónde vierte el techo. -/
inductive Vertido where
  | predioPropio
  | calleOCamino
  | predioAjeno (conVoluntadDeSuDueño : Bool)
  deriving DecidableEq, Repr

/-- Art. 923: "No hay servidumbre legal de aguas lluvias." Los techos vierten sobre el predio propio, "o sobre la calle o
camino público o vecinal, y no sobre otro predio, sino con voluntad de su dueño." -/
def vertidoPermitido : Vertido → Bool
  | .predioAjeno v => v
  | _ => true

end LeyesEcuador.CodigoCivil.Acueducto
