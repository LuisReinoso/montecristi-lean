import LeyesEcuador.CodigoCivil.Prescripcion
import LeyesEcuador.CodigoCivil.CivilPrescripcionReglas

/-!
# Servidumbres: reglas generales, tránsito, medianería, adquisición y extinción (Código Civil, Arts. 865 a 896 y 925 a 932)

Autor: Daniel Sánchez

> Las servidumbres continuas y aparentes pueden adquirirse por título, o por prescripción de cinco años,
> contados como para la adquisición del dominio de los fundos.

Los montos están en centavos y se redondean hacia abajo (I-01). El tiempo se cuenta en meses completos
(I-1505) y las distancias en centímetros. El acueducto, la luz, la vista y las aguas lluvias (Arts. 898 a 923)
están en el módulo siguiente.

Lean prueba que ninguna posesión, por larga que sea, da una servidumbre de tránsito sin título (Art. 926),
que las cuotas de los dueños de pisos no pasan del gasto común (Art. 895), que quien compra la medianería
paga la mitad (Arts. 890 y 893) y que la servidumbre que dejó de poder usarse revive solo antes de los diez
años que la extinguen (Arts. 929 y 931).
-/

namespace LeyesEcuador.CodigoCivil.Servidumbres

open LeyesEcuador.CodigoCivil

/-! ## Arts. 865 a 869: división, obras y variación -/

/-- Art. 865: "Dividido el predio sirviente no varía la servidumbre que estaba constituida en él, y deben sufrirla
aquel o aquellos a quienes toque la parte en que se ejercía." Una marca por lote: si se ejercía en él. -/
def lotesGravados (seEjerciaEn : List Bool) : Nat := seEjerciaEn.countP id

/-- Art. 866: dividido el dominante, cada nuevo dueño goza de la servidumbre "pero sin aumentar el gravamen del predio
sirviente." Anchura de la senda que se puede exigir. -/
def anchuraExigible (anchuraOriginal _nuevosDueños : Nat) : Nat := anchuraOriginal

/-- Tres lotes, y el camino pasaba por dos. -/
example : lotesGravados [true, false, true] = 2 := by decide

/-- Quién costea las obras de la servidumbre. -/
inductive Costea where
  | dueñoDelDominante
  | dueñoDelSirviente
  deriving DecidableEq, Repr

/-- Art. 868: las obras indispensables "serán a su costa, si no se ha establecido lo contrario; y aún cuando el dueño del
predio sirviente se haya obligado a hacerlas o repararlas, le será lícito exonerarse de la obligación, abandonando la
parte del predio en que deban hacerse". -/
def costeaLasObras (seObligoElSirviente abandonaLaParte : Bool) : Costea :=
  if seObligoElSirviente && !abandonaLaParte then .dueñoDelSirviente else .dueñoDelDominante

/-- Art. 869: si el modo primitivo le resulta más oneroso, el dueño del sirviente "podrá proponer que se varíe a su costa;
y si las variaciones no perjudican al predio dominante, deberán ser aceptadas." -/
def debeAceptarLaVariacion (masOnerosoPorElTiempo aCostaDelSirviente perjudicaAlDominante : Bool) : Bool :=
  masOnerosoPorElTiempo && aCostaDelSirviente && !perjudicaAlDominante

/-! ## Arts. 872 y 876: aguas que bajan y riberas -/

/-- Art. 872: el predio inferior recibe las aguas que descienden "naturalmente, esto es, sin que la mano del hombre
contribuya a ello." No se puede "dirigir un albañal o acequia sobre el predio vecino, si no se ha constituido esta
servidumbre especial." -/
def debeRecibirLasAguas (bajanNaturalmente servidumbreEspecial : Bool) : Bool :=
  bajanNaturalmente || servidumbreEspecial

/-- Art. 876: los navegantes venden sus efectos a los ribereños, "pero, sin permiso del respectivo ribereño y de la
autoridad local, no podrán establecer ventas públicas." Hacen falta los dos permisos. -/
def puedeVenderEnPublico (permisoDelRibereño permisoDeLaAutoridad : Bool) : Bool :=
  permisoDelRibereño && permisoDeLaAutoridad

/-! ## Art. 881: servirse del cerramiento ajeno -/

/-- Art. 881: el vecino no se sirve del cerramiento ajeno "a no ser que haya adquirido este derecho por título o por
prescripción de diez años, contados como para la adquisición del dominio." Los meses entre ausentes cuentan la mitad
(Art. 2408). -/
def puedeServirseDelCerramiento (titulo : Bool) (mesesPresente mesesAusente : Nat) : Bool :=
  titulo || decide (120 ≤ mesesComputados mesesPresente mesesAusente)

example : puedeServirseDelCerramiento false 120 0 = true ∧ puedeServirseDelCerramiento false 60 60 = false := by
  decide

/-! ## Arts. 883, 885 y 886: tránsito -/

/-- Cómo quedó el predio sin salida al camino público. -/
inductive Encierro where
  /-- Tiene salida. -/
  | conSalida
  /-- Art. 883: encerrado por la interposición de otros predios. -/
  | porOtrosPredios
  /-- Art. 886: separado del camino por venta, permuta o adjudicación de una parte. -/
  | porDivisionDelPredio
  deriving DecidableEq, Repr

/-- Art. 883: si un predio "carece de toda comunicación con el camino público", su dueño impone la servidumbre "pagando
el valor del terreno necesario para la servidumbre, y resarciendo cualquier otro perjuicio." Art. 886: si la parte
vendida o adjudicada queda separada del camino, "se entenderá concedida a favor de ella una servidumbre de tránsito, sin
indemnización alguna." Lo que se paga, si hay derecho. -/
def pagoPorTransito (e : Encierro) (valorDelTerreno perjuicios : Nat) : Option Nat :=
  match e with
  | .conSalida => none
  | .porOtrosPredios => some (valorDelTerreno + perjuicios)
  | .porDivisionDelPredio => some 0

example : pagoPorTransito .porOtrosPredios (usd 900) (usd 100) = some (usd 1000) ∧
    pagoPorTransito .porDivisionDelPredio (usd 900) (usd 100) = some 0 := by decide

/-- Art. 885: si la servidumbre "llega a no ser indispensable para el predio dominante", el dueño del sirviente se exonera
"restituyendo lo que, al establecerse ésta, se le hubiere pagado por el valor del terreno." No restituye lo que se le pagó
por perjuicios. -/
def restituyeAlExonerarse (e : Encierro) (valorDelTerreno : Nat) : Nat :=
  match e with
  | .porOtrosPredios => valorDelTerreno
  | _ => 0

/-- Nunca se restituye más de lo que se pagó. -/
theorem no_restituye_de_mas (e : Encierro) (v p q : Nat) (h : pagoPorTransito e v p = some q) :
    restituyeAlExonerarse e v ≤ q := by
  cases e <;> simp_all [pagoPorTransito, restituyeAlExonerarse]
  omega

/-! ## Arts. 888 a 894 y 896: medianería -/

/-- Qué separa a dos predios. -/
inductive Cerramiento where
  /-- Pared entre dos edificios; dice si la parte es común a ambos. -/
  | paredEntreEdificios (parteComunALosDos : Bool)
  /-- Entre corrales, jardines o campos: si cada superficie está cerrada por todos lados. -/
  | entreCampos (cerradoUno cerradoOtro : Bool)
  deriving DecidableEq, Repr

/-- Art. 889: "Toda pared de separación entre dos edificios se presume medianera, pero sólo en la parte en que fuere común
a los edificios mismos." Entre campos, el cerramiento se presume medianero "cuando cada una de las superficies contiguas
está cerrada por todos lados." -/
def sePresumeMedianero : Cerramiento → Bool
  | .paredEntreEdificios comun => comun
  | .entreCampos a b => a && b

/-- Art. 888: hay medianería "cuando consta o por alguna señal aparece que han hecho el cerramiento de acuerdo y a expensas
comunes." La constancia (medianero o exclusivo) vale más que la presunción. -/
def esMedianero (c : Cerramiento) (consta : Option Bool) : Bool := consta.getD (sePresumeMedianero c)

example : esMedianero (.entreCampos true false) none = false ∧ esMedianero (.entreCampos true true) none = true ∧
    esMedianero (.entreCampos true true) (some false) = false := by decide

/-- Art. 890: el vecino hace medianera la cerca o pared exclusiva "pagándole la mitad del valor del terreno en que está
hecho el cerramiento y la mitad del valor actual de la porción de cerramiento cuya medianería pretende." -/
def precioDeLaMedianeria (terreno porcionDeCerramiento : Nat) : Nat := terreno / 2 + porcionDeCerramiento / 2

example : precioDeLaMedianeria (usd 200) (usd 1000) = usd 600 := by decide

/-- Art. 891: el condueño introduce maderos "hasta la distancia de un decímetro de la superficie opuesta". Hasta dónde
entran, según el espesor de la pared en centímetros. -/
def maderoHasta (espesor : Nat) : Nat := espesor - 10

/-- Art. 891: el vecino que introduce los suyos en el mismo paraje tiene "el derecho de recortar los maderos de su vecino
hasta el medio de la pared, sin dislocarlos." Lo que recorta de cada madero. -/
def recorte (espesor : Nat) : Nat := maderoHasta espesor - espesor / 2

/-- En una pared de 40 cm el madero entra 30 y se recorta 10. En una de 20 cm no hay qué recortar. -/
example : maderoHasta 40 = 30 ∧ recorte 40 = 10 ∧ recorte 20 = 0 := by decide

/-- Art. 893: elevar la pared medianera es "enteramente a su costa": numeral 2, indemnización por peritos "por el aumento
de peso"; numeral 3, "Pagará la misma indemnización cuantas veces se trate de reconstruir la pared medianera"; numeral 4,
elevar a su costa las chimeneas del vecino; numeral 5, reconstruir si no es bastante sólida, indemnizando la remoción. -/
def costoDeElevar (obra indemnizacionPorPeso reconstrucciones chimeneas remocion : Nat) : Nat :=
  obra + indemnizacionPorPeso * (1 + reconstrucciones) + chimeneas + remocion

/-- Art. 893, numeral 7: el vecino adquiere la medianería de lo levantado "pagando la mitad del costo total de ésta y el
valor de la mitad del terreno sobre el que se haya extendido la pared medianera". Es la misma cuenta del Art. 890. -/
def precioDeLaParteElevada (costoTotal terrenoExtendido : Nat) : Nat :=
  precioDeLaMedianeria terrenoExtendido costoTotal

/-- Quien compra la medianería nunca paga más de la mitad del total. -/
theorem paga_a_lo_mas_la_mitad (t c : Nat) : 2 * precioDeLaMedianeria t c ≤ t + c := by
  simp only [precioDeLaMedianeria]
  omega

/-- Art. 894: las expensas del cerramiento son de todos los dueños "a prorrata de los respectivos derechos." Uno se exonera
"abandonando el derecho de medianería, pero sólo cuando el cerramiento no consista en una pared que sostenga un edificio de
su pertenencia." -/
def expensaDelCerramiento (gasto derecho totalDeDerechos : Nat) (abandona sostieneSuEdificio : Bool) : Nat :=
  if abandona && !sostieneSuEdificio then 0 else gasto * derecho / totalDeDerechos

/-- Abandonar no sirve si la pared sostiene el edificio propio. -/
example : expensaDelCerramiento (usd 600) 1 2 true true = usd 300 ∧ expensaDelCerramiento (usd 600) 1 2 true false = 0 := by
  decide

/-- Art. 896: los árboles de la cerca medianera, y los de "tronco" en la línea divisoria "aunque no haya cerramiento
intermedio", son medianeros. "Cualquiera de los dos condueños puede exigir que se derriben dichos árboles, probando que de
algún modo le dañan". -/
def puedeExigirQueSeDerribe (enCercaMedianera troncoEnLaLinea pruebaElDaño : Bool) : Bool :=
  (enCercaMedianera || troncoEnLaLinea) && pruebaElDaño

/-! ## Art. 895: pisos de distintos dueños -/

/-- Art. 895, numeral 1: a falta de regla en los títulos, todos contribuyen a las paredes maestras, el techo y lo común
"cada uno en proporción del valor del piso o vivienda que le pertenece." Sótanos y buhardillas de otro dueño entran con su
propio valor. Numeral 5: los gravámenes sobre toda la casa se pagan "en la misma forma y proporción"; los de una parte, solo
por su dueño. -/
def contribuciones (gastoComun : Nat) (valoresDeLosPisos : List Nat) : List Nat := repartir gastoComun valoresDeLosPisos

theorem contribuciones_no_pasan_del_gasto (g : Nat) (v : List Nat) : (contribuciones g v).sum ≤ g :=
  repartir_sum_le g v

/-- Un techo de US$ 3.000 entre pisos de 60.000, 30.000 y un sótano de 10.000. -/
example : contribuciones (usd 3000) [60000, 30000, 10000] = [usd 1800, usd 900, usd 300] := by decide

/-- A cargo de quién está cada parte. -/
inductive Parte where
  /-- Numeral 2: suelo o pavimento de una vivienda. -/
  | sueloDeLaVivienda
  /-- Numeral 4: escalera; cuántos pisos la usan. -/
  | escalera (pisosQueLaUsan : Nat)
  /-- Numeral 1: paredes maestras y techo. -/
  | paredesMaestrasYTecho
  deriving DecidableEq, Repr

/-- Art. 895: numeral 2, el dueño de cada piso se encarga "del suelo o pavimento de su vivienda"; numeral 4, las escaleras de
"uso" común las pagan todos los dueños que las usan "y las demás lo serán por sólo el dueño del piso a quien sirvan
exclusivamente". ¿Es gasto compartido? -/
def esGastoCompartido : Parte → Bool
  | .sueloDeLaVivienda => false
  | .escalera n => decide (1 < n)
  | .paredesMaestrasYTecho => true

/-! ## Arts. 925 a 927: adquirir una servidumbre -/

/-- Clase de servidumbre según los Arts. 861 y 863. -/
structure Clase where
  continua : Bool
  aparente : Bool
  deriving DecidableEq, Repr

/-- Art. 861: discontinua es la que "supone un hecho actual del hombre, como la servidumbre de tránsito." Art. 863: es
aparente si va "por una senda o por una puerta especialmente destinada a él". -/
def transitoPorSenda : Clase := ⟨false, true⟩

/-- Art. 861: "la servidumbre de acueducto por un canal artificial que pertenece al predio dominante". Es continua, y
aparente si el canal está a la vista. -/
def acueductoALaVista : Clase := ⟨true, true⟩

/-- Lo que hace las veces de título. -/
structure Titulo where
  tituloConstitutivo : Bool := false
  /-- Art. 927: "reconocimiento expreso del dueño del predio sirviente." -/
  reconocimientoExpreso : Bool := false
  /-- Art. 925: el dueño de ambos predios estableció el servicio y luego pasaron a distintos dueños. -/
  destinacionAnterior : Bool := false
  /-- Art. 925: en el título de la enajenación o partición "se haya establecido expresamente otra cosa". -/
  pactoEnContrario : Bool := false
  deriving DecidableEq, Repr

/-- Art. 925: subsiste como servidumbre "un servicio continuo y aparente a favor de otro predio que también le pertenece",
salvo pacto expreso. Art. 927: "La destinación anterior, según el Art. 925, puede también servir de título." -/
def hayTitulo (c : Clase) (t : Titulo) : Bool :=
  t.tituloConstitutivo || t.reconocimientoExpreso ||
    (t.destinacionAnterior && c.continua && c.aparente && !t.pactoEnContrario)

/-- Art. 926: "Las servidumbres discontinuas de todas clases y las servidumbres continuas no aparentes sólo pueden adquirirse
por medio de un título; ni aún el goce inmemorial bastará para constituirlas." Las continuas y aparentes, además, "por
prescripción de cinco años". Art. 932: "un modo particular de ejercer la servidumbre" se adquiere "de la misma manera". -/
def seAdquiere (c : Clase) (t : Titulo) (mesesPresente mesesAusente : Nat) : Bool :=
  hayTitulo c t || (c.continua && c.aparente && decide (60 ≤ mesesComputados mesesPresente mesesAusente))

/-- El goce inmemorial no da una servidumbre de tránsito, ni con destinación anterior. -/
theorem el_transito_pide_titulo (m a : Nat) (d p : Bool) :
    seAdquiere transitoPorSenda { destinacionAnterior := d, pactoEnContrario := p } m a = false := by
  simp [seAdquiere, hayTitulo, transitoPorSenda]

/-- Son los cinco años de la prescripción ordinaria de los fundos (Art. 2408). -/
theorem cinco_anios_como_los_fundos (p a : Nat) :
    seAdquiere acueductoALaVista {} p a = prescripcionGanada .ordinariaRaiz p a 0 := by
  simp [seAdquiere, hayTitulo, acueductoALaVista, prescripcionGanada, mesesNecesarios, admiteSuspension]

example : seAdquiere acueductoALaVista {} 59 0 = false ∧ seAdquiere acueductoALaVista {} 60 0 = true ∧
    seAdquiere acueductoALaVista { destinacionAnterior := true } 0 0 = true := by decide

/-! ## Arts. 929 a 931: extinción -/

/-- Estado de la servidumbre. -/
structure Vigencia where
  resueltoElDerechoDelConstituyente : Bool := false
  llegoElDiaOLaCondicion : Bool := false
  /-- Ambos predios en un solo dueño, de modo perfecto e irrevocable. -/
  confusion : Bool := false
  renunciaDelDominante : Bool := false
  /-- Meses sin gozarla: desde el último goce si es discontinua; desde el acto contrario si es continua. -/
  mesesSinGozar : Nat := 0
  deriving DecidableEq, Repr

/-- Desde cuándo corre el tiempo. Art. 929: "En las servidumbres discontinuas corre el tiempo desde que han dejado de
gozarse; en las continuas, desde que se haya ejecutado un acto contrario a la servidumbre." Sin acto contrario, la continua
no pierde tiempo. -/
def mesesSinGozar (c : Clase) (hoy ultimoGoce : Nat) (actoContrario : Option Nat) : Nat :=
  if c.continua then
    match actoContrario with
    | none => 0
    | some d => hoy - d
  else hoy - ultimoGoce

/-- Art. 929: se extingue por la resolución del derecho del que la constituyó, "Por la llegada del día o el cumplimiento de
la condición", "Por la confusión, o sea la reunión perfecta e irrevocable de ambos predios en manos de un mismo dueño", "Por
la renuncia del dueño del predio dominante" y "Por haberse dejado de gozar diez años." A las de agua se
les aplica la Ley de Recursos Hídricos (`Acueducto.extinguidaPorLaLeyDeAguas`, I-1543). -/
def extinguida (v : Vigencia) : Bool :=
  v.resueltoElDerechoDelConstituyente || v.llegoElDiaOLaCondicion || v.confusion || v.renunciaDelDominante ||
    decide (120 ≤ v.mesesSinGozar)

/-- Diez años sin pasar extinguen el tránsito; diez años sin usar el canal, sin un acto contrario, no extinguen nada. -/
example : extinguida { mesesSinGozar := mesesSinGozar transitoPorSenda 120 0 none } = true ∧
    extinguida { mesesSinGozar := mesesSinGozar acueductoALaVista 120 0 none } = false ∧
    extinguida { mesesSinGozar := mesesSinGozar acueductoALaVista 200 0 (some 100) } = false := by decide

/-- Art. 929, numeral 3: tras la confusión, "si por una nueva venta se separan, no revive, salvo el caso del Art. 925."
Revive solo como servicio continuo y aparente sin pacto en contrario. -/
def reviveTrasSepararse (c : Clase) (pactoEnContrario : Bool) : Bool :=
  hayTitulo c { destinacionAnterior := true, pactoEnContrario }

example : reviveTrasSepararse transitoPorSenda false = false ∧ reviveTrasSepararse acueductoALaVista false = true := by
  decide

/-- Art. 930: si el dominante es de muchos proindiviso, "el goce de uno de ellos interrumpe la prescripción respecto de
todos; y si contra uno de ellos no puede correr la prescripción, no puede correr contra ninguno." Dos marcas por comunero:
si gozó y si contra él no corre. -/
def correContraLosComuneros (comuneros : List (Bool × Bool)) : Bool :=
  !comuneros.any fun c => c.1 || c.2

/-- La primera parte es la regla de la propiedad común del Art. 2404. -/
theorem el_goce_de_uno_como_el_art_2404 (l : List Bool) :
    correContraLosComuneros (l.map (·, false)) = !PrescripcionReglas.interrumpidaParaTodos l := by
  simp [correContraLosComuneros, PrescripcionReglas.interrumpidaParaTodos, List.any_map, Function.comp_def]
  rfl

/-- Art. 931: si las cosas están de modo "que no sea posible usar de ellas, revivirá desde que deje de existir la
imposibilidad, con tal que esto suceda antes de haber transcurrido diez años." -/
def reviveTrasLaImposibilidad (mesesDeImposibilidad : Nat) : Bool := decide (mesesDeImposibilidad < 120)

/-- Los diez años del Art. 931 son los mismos del Art. 929. -/
theorem revive_o_se_extingue (m : Nat) :
    reviveTrasLaImposibilidad m = !extinguida { mesesSinGozar := m } := by
  simp only [reviveTrasLaImposibilidad, extinguida, Bool.false_or]
  by_cases h : m < 120 <;> simp [h] <;> omega

end LeyesEcuador.CodigoCivil.Servidumbres
