import LeyesEcuador.CodigoDemocracia.GastoElectoral
import LeyesEcuador.CodigoDemocracia.OrganizacionesPoliticas
import LeyesEcuador.CodigoDemocracia.SufragioYPosesion

/-!
# Infracciones electorales y multas (Código de la Democracia, Arts. 274, 277 a 279, 281 a 283, 290 a 292, 295 y 299 a 301 y 304)

Autor: Daniel Sánchez

Qué multa corresponde a cada clase de infracción electoral, cuánto paga quien
no vota y cuándo prescriben la acción y la sanción.

Las multas de los Arts. 277 a 283 se cuentan en salarios básicos unificados;
las de los Arts. 290 a 292, en remuneraciones. El valor de esa unidad no está en
el Código, así que entra como dato.
-/

namespace LeyesEcuador.CodigoDemocracia

open Constitucion

/-! ## Escala de multas en salarios básicos unificados -/

/-- Clases de infracción con su propio rango de multa. -/
inductive Infraccion where
  | leve
  | grave
  | muyGrave
  | financiamiento
  | medios
  | encuestas
  deriving Repr, DecidableEq

/-- Rango de la multa, en salarios básicos unificados.

* Art. 277: las leves "serán sancionadas con multas de entre uno hasta cinco
  salarios básicos unificados".
* Art. 278: las graves, con "multas entre seis hasta diez salarios básicos
  unificados".
* Art. 279: las muy graves, con "multa desde once salarios básicos unificados
  hasta cincuenta salarios básicos unificados".
* Art. 281: las de financiamiento, con "una multa de veinte a setenta salarios
  básicos unificados".
* Art. 282: los medios de comunicación, con "una multa entre diez y cincuenta
  salarios básicos unificados".
* Art. 283: las empresas de encuestas, con "multa desde veinticinco salarios
  básicos unificados hasta cien salarios básicos unificados". -/
def rangoMulta : Infraccion → Nat × Nat
  | .leve => (1, 5)
  | .grave => (6, 10)
  | .muyGrave => (11, 50)
  | .financiamiento => (20, 70)
  | .medios => (10, 50)
  | .encuestas => (25, 100)

def multaValida (i : Infraccion) (salarios : Nat) : Bool :=
  (rangoMulta i).1 ≤ salarios && salarios ≤ (rangoMulta i).2

/-- Leves, graves y muy graves forman una escala sin huecos ni cruces: cada
rango empieza donde terminó el anterior. -/
theorem escala_sin_huecos :
    (rangoMulta .leve).2 + 1 = (rangoMulta .grave).1 ∧
      (rangoMulta .grave).2 + 1 = (rangoMulta .muyGrave).1 := by decide

/-- La misma multa vale para una infracción muy grave y para una de
financiamiento: los dos rangos se cruzan entre 20 y 50. -/
theorem financiamiento_se_cruza_con_muy_grave :
    multaValida .muyGrave 30 = true ∧ multaValida .financiamiento 30 = true := by decide

/-- Una multa válida para una clase nunca vale para otra de la escala de los
Arts. 277 a 279. -/
theorem escala_excluyente (n : Nat) (h : multaValida .grave n = true) :
    multaValida .leve n = false ∧ multaValida .muyGrave n = false := by
  unfold multaValida rangoMulta at *
  dsimp only at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Suspensión máxima de los derechos de participación, en meses.

* Art. 278: "suspensión de derechos de participación hasta seis meses".
* Art. 279: "suspensión de derechos de participación hasta 1 año".
* Art. 281: "la suspensión de los derechos políticos de 2 a 4 años". -/
def suspensionMaximaMeses : Infraccion → Nat
  | .grave => 6
  | .muyGrave => 12
  | .financiamiento => 48
  | _ => 0

/-- Art. 281: la suspensión por financiamiento es de al menos dos años. -/
def suspensionFinanciamientoValida (meses : Nat) : Bool := 24 ≤ meses && meses ≤ 48

/-- Art. 282: si un medio niega la réplica, "será sancionada con una multa
entre 11 y veinte salarios básicos unificados"; si en la segunda vuelta no da
igual tiempo a las dos candidaturas, se "impondrá una multa entre veinticinco y
doscientos cincuenta y cinco salarios básicos unificados". -/
def rangoReplica : Nat × Nat := (11, 20)

def rangoSegundaVueltaMedios : Nat × Nat := (25, 255)

/-- El tope por no dar igual espacio en la segunda vuelta es más de cinco veces
el tope general de los medios. -/
theorem segunda_vuelta_pesa_mas : 5 * (rangoMulta .medios).2 < rangoSegundaVueltaMedios.2 := by
  decide

/-- Art. 282, numeral 6: es infracción publicar encuestas "en los diez días
anteriores al día de los comicios". `diasAntes` cuenta desde el día de los
comicios (I-1015). -/
def encuestaEnVeda (diasAntes : Nat) : Bool := 1 ≤ diasAntes && diasAntes ≤ 10

example : encuestaEnVeda 10 = true := by decide
example : encuestaEnVeda 11 = false := by decide

/-! ## Gasto en exceso y aportes prohibidos -/

/-- Art. 281, numeral 6: quien gasta de más paga "una multa equivalente al
doble del total de los gastos realizados en exceso". "Si el exceso supera el
treinta por ciento del total permitido, la multa será equivalente al cuádruple
del total de los gastos electorales efectuados en exceso." El gasto que se compara no incluye publicidad ni
IVA (Art. 209). -/
def multaExcesoGasto (permitido gastado : Centavos) : Centavos :=
  let exceso := gastado - permitido
  if permitido * 30 < exceso * 100 then 4 * exceso else 2 * exceso

/-- Quien no pasa del límite no paga nada. -/
theorem sin_exceso_sin_multa (p g : Nat) (h : dentroDelLimite g p = true) :
    multaExcesoGasto p g = 0 := by
  simp only [dentroDelLimite, decide_eq_true_eq] at h
  have h0 : g - p = 0 := Nat.sub_eq_zero_of_le h
  simp [multaExcesoGasto, h0]

/-- La multa salta al pasar el 30 %: con un límite de US$ 100.000, un exceso de
US$ 30.000 paga US$ 60.000, y uno de US$ 30.000,01 paga US$ 120.000,04. -/
example : multaExcesoGasto (usd 100000) (usd 130000) = usd 60000 := by decide
example : multaExcesoGasto (usd 100000) (usd 130000 + 1) = usd 120000 + 4 := by decide

/-- La multa nunca baja del doble del exceso. -/
theorem multa_al_menos_doble (p g : Nat) : 2 * (g - p) ≤ multaExcesoGasto p g := by
  show 2 * (g - p) ≤ (if p * 30 < (g - p) * 100 then 4 * (g - p) else 2 * (g - p))
  split <;> omega

/-- Art. 295: el Consejo Nacional Electoral "podrá ordenar la inmovilización de
la cuenta bancaria única electoral de los sujetos políticos que se excedieren de
los montos de financiamiento y gasto permitidos en esta Ley". El gasto que se compara no
incluye publicidad ni IVA (Art. 209). -/
def puedeInmovilizarCuenta (gasto limite : Centavos) : Bool := !dentroDelLimite gasto limite

/-- Art. 281, numeral 7, literal b: a la candidata o candidato "se le multará
con el doble del aporte ilícito recibido". Numeral 8: quien aporta pese a las
prohibiciones paga "una multa equivalente al triple del aporte", e "Igual
sanción se impondrá a las organizaciones políticas y responsables económicos que
recepten dichos aportes". -/
def multaCandidatoAporteIlicito (aporte : Centavos) : Centavos := 2 * aporte

def multaAporteProhibido (aporte : Centavos) : Centavos := 3 * aporte

/-- El Art. 376 pide a quien acepta un aporte ilegal el doble; el Art. 281,
numeral 8, el triple a la organización que lo recepta (I-1016). -/
theorem art281_pide_mas_que_art376 (a : Nat) (h : 0 < a) :
    multaPorAporteIlegal a < multaAporteProhibido a := by
  show 2 * a < 3 * a
  omega

/-- El candidato paga lo mismo que el Art. 376 pide a quien acepta un aporte
ilegal. -/
theorem candidato_como_art376 (a : Nat) :
    multaCandidatoAporteIlicito a = multaPorAporteIlegal a := rfl

/-- A la organización que recibe un aporte prohibido se le aplica la multa
menos rigurosa, el doble del Art. 376, como manda el Art. 76, numeral 5, de la
Constitución cuando dos normas sancionan distinto un mismo hecho (I-1016). -/
def multaAplicableOrganizacion (aporte : Centavos) : Centavos :=
  min (multaPorAporteIlegal aporte) (multaAporteProhibido aporte)

theorem multa_aplicable_es_el_doble (a : Nat) :
    multaAplicableOrganizacion a = multaPorAporteIlegal a := by
  show min (2 * a) (3 * a) = 2 * a
  omega

/-! ## Multas impagas y cuentas no presentadas -/

/-- Art. 299: no se acredita valor alguno del fondo estatal "cuando ellas o sus
candidatos estén en mora del pago de multas o hayan sufrido sanciones por
recibir aportaciones de origen ilícito". El Art. 281, numeral 10, dice lo
mismo. -/
def acreditaFondoEstatal (enMora sancionadaPorAporteIlicito : Bool) : Bool :=
  !(enMora || sancionadaPorAporteIlicito)

/-- Art. 300: quien no paga las multas en firme "no recibirán las franjas
publicitarias a que tuvieran derecho en las siguientes elecciones". -/
def recibeFranjas (multasImpagas : Bool) : Bool := !multasImpagas

/-- Art. 301: si las organizaciones se niegan a presentar sus cuentas de
campaña "serán suspendidas del registro nacional de organizaciones políticas por
un período electoral"; si reiteran la negativa, "serán eliminadas de forma
definitiva de dicho registro". `negativas` cuenta los procesos seguidos en que
se negó. -/
def estadoPorNegativaDeCuentas (negativas : Nat) : EstadoRegistro :=
  if negativas = 0 then .vigente else if negativas = 1 then .suspendido else .cancelado

example : estadoPorNegativaDeCuentas 1 = .suspendido := by decide
example : estadoPorNegativaDeCuentas 2 = .cancelado := by decide

/-! ## Multas en remuneraciones -/

/-- Art. 290: multa "de tres remuneraciones mensuales básicas unificadas". Art.
291: multa "equivalente al cincuenta por ciento de una remuneración mensual
básica unificada". Art. 292: quien no vota paga "el equivalente al diez por
ciento de una remuneración mensual unificada"; quien no integra la junta
receptora, "el equivalente al quince por ciento de una remuneración mensual
básica unificada". Se toma la misma remuneración para las cuatro (I-1017). -/
def multaArt290 (remuneracion : Centavos) : Centavos := 3 * remuneracion

def multaArt291 (remuneracion : Centavos) : Centavos := porcentaje 50 remuneracion

def multaNoVotar (remuneracion : Centavos) : Centavos := porcentaje 10 remuneracion

def multaNoIntegrarJunta (remuneracion : Centavos) : Centavos := porcentaje 15 remuneracion

/-- Con una remuneración de US$ 470 (cifra de ejemplo), no votar cuesta
US$ 47 y no integrar la junta US$ 70,50. -/
example : multaNoVotar (usd 470) = usd 47 := by decide
example : multaNoIntegrarJunta (usd 470) = 7050 := by decide

/-- Las cuatro multas van en orden: no votar, no integrar la junta, propaganda
del Art. 291 y faltas del Art. 290. -/
theorem multas_en_orden (r : Nat) :
    multaNoVotar r ≤ multaNoIntegrarJunta r ∧ multaNoIntegrarJunta r ≤ multaArt291 r ∧
      multaArt291 r ≤ multaArt290 r := by
  simp only [multaNoVotar, multaNoIntegrarJunta, multaArt291, multaArt290, porcentaje]
  refine ⟨Nat.div_le_div_right (Nat.mul_le_mul_left r (by decide)),
    Nat.div_le_div_right (Nat.mul_le_mul_left r (by decide)), ?_⟩
  have : r * 50 / 100 ≤ r := Nat.div_le_of_le_mul (by omega)
  exact Nat.le_trans this (Nat.le_mul_of_pos_left r (by decide))

/-- Las excusas del Art. 292 que dependen de la persona. Los numerales 1 y 5
(no poder votar y voto facultativo) salen del Art. 62 de la Constitución. -/
structure ExcusaVoto where
  /-- Art. 292, numeral 2: "motivo de salud o por impedimento físico". -/
  salud : Bool := false
  /-- Numeral 3: calamidad doméstica grave, días antes de la elección en que
  ocurrió (0 es el mismo día). -/
  calamidadDiasAntes : Option Nat := none
  /-- Numeral 4: se ausentan o llegan al país ese día, o están fuera de él. -/
  fueraDelPais : Bool := false
  deriving Repr

/-- Art. 292, numeral 3: "calamidad doméstica grave ocurrida en el día de las
elecciones o hasta ocho días antes". -/
def excusaValida (x : ExcusaVoto) : Bool :=
  x.salud || x.fueraDelPais
    || (match x.calamidadDiasAntes with
        | some d => d ≤ 8
        | none => false)

/-- Art. 292: paga la multa quien "teniendo la obligación de votar no hubieren
sufragado", salvo las excusas. La obligación es la del Art. 11, que hace
facultativo el voto de las personas analfabetas (I-1020). -/
def pagaMultaPorNoVotar (e : Elector) (analfabeta voto_ : Bool) (x : ExcusaVoto) : Bool :=
  votoArt11 e analfabeta == .obligatorio && !voto_ && !excusaValida x

/-- Numeral 5: quien tiene voto facultativo nunca paga, aunque no vote y no
tenga excusa. -/
theorem facultativo_no_paga (e : Elector) (a : Bool) (h : votoArt11 e a = .facultativo)
    (x : ExcusaVoto) : pagaMultaPorNoVotar e a false x = false := by
  simp [pagaMultaPorNoVotar, h]

example : pagaMultaPorNoVotar { edad := 30 } false false {} = true := by decide
example : pagaMultaPorNoVotar { edad := 30 } true false {} = false := by decide
example : pagaMultaPorNoVotar { edad := 30 } false false { calamidadDiasAntes := some 8 } = false := by
  decide
example : pagaMultaPorNoVotar { edad := 30 } false false { calamidadDiasAntes := some 9 } = true := by
  decide

/-! ## Plazos y prescripción -/

/-- Art. 274: para la aclaración o ampliación, el juez o el Tribunal "tienen
dos días plazo para pronunciarse". -/
def aclaracionATiempo (dias : Nat) : Bool := dias ≤ 2

/-- Art. 304: "La acción para denunciar las infracciones previstas en esta ley
prescribirá en dos años." El proceso prescribe a los "dos años desde la
denuncia". "La sanción prescribirá luego de cuatro años de ejecutoriado el
fallo." `anios` son años cumplidos. -/
def accionPrescrita (aniosDesdeInfraccion : Nat) : Bool := 2 ≤ aniosDesdeInfraccion

def procesoPrescrito (aniosDesdeDenuncia : Nat) : Bool := 2 ≤ aniosDesdeDenuncia

def sancionPrescrita (aniosDesdeEjecutoria : Nat) : Bool := 4 ≤ aniosDesdeEjecutoria

/-- La sanción dura el doble que la acción. -/
theorem sancion_dura_el_doble (a : Nat) : sancionPrescrita (2 * a) = accionPrescrita a := by
  simp only [sancionPrescrita, accionPrescrita]
  by_cases h : 2 ≤ a
  · have : 4 ≤ 2 * a := by omega
    simp [h, this]
  · have : ¬ 4 ≤ 2 * a := by omega
    simp [h, this]

end LeyesEcuador.CodigoDemocracia
