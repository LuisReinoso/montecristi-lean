import LeyesEcuador.CodigoCivil.CivilObligaciones

/-!
# Transacción (Código Civil, Arts. 2348 a 2366)

Autor: Daniel Sánchez

> Art. 2360: "El error de cálculo no anula la transacción; sólo da derecho a que se rectifique el cálculo."

Los montos están en centavos.

Lean prueba que nunca vale transigir sobre el estado civil, sea cual sea el resto del contrato (Art. 2352), y
comprueba en ejemplos que transigir sobre todo el pleito protege de los títulos que aparecen después, salvo
dolo (Art. 2361), y que la pena pactada se suma a lo transigido (Art. 2365).
-/

namespace LeyesEcuador.CodigoCivil.Transaccion

open LeyesEcuador.CodigoCivil

/-! ## Arts. 2348 a 2354: sobre qué y quién -/

/-- Sobre qué se transige. -/
inductive Materia where
  /-- Derecho patrimonial en disputa. -/
  | derechoDisputado
  /-- Art. 2348: renuncia de un derecho que no se disputa. -/
  | renunciaSinDisputa
  /-- Art. 2351: acción civil que nace de un delito. -/
  | accionCivilDeUnDelito
  /-- Art. 2352. -/
  | estadoCivil
  /-- Art. 2353: alimentos futuros debidos por ley; si el juez aprobó y si se contravienen los Arts. 362 y 363. -/
  | alimentosFuturos (aprobacionJudicial contravieneLosArts362Y363 : Bool)
  /-- Art. 2354. -/
  | derechoAjenoOInexistente
  deriving DecidableEq, Repr

/-- Art. 2348: "No es transacción el acto que sólo consiste en la renuncia de un derecho que no se disputa." Art. 2351: puede recaer sobre la
acción civil que nace de delito, "pero sin perjuicio de la acción penal." Art. 2352: "No se puede transigir sobre el estado civil de las
personas." Art. 2353: la de alimentos futuros debidos por ley "no valdrá sin aprobación judicial; ni podrá el juez aprobarla, si en ella se
contraviene a lo dispuesto en los Arts. 362 y 363." Art. 2354: "No vale la transacción sobre derechos ajenos o sobre derechos que no
existen." -/
def materiaTransigible : Materia → Bool
  | .derechoDisputado | .accionCivilDeUnDelito => true
  | .alimentosFuturos aprobada contraviene => aprobada && !contraviene
  | _ => false

/-- Quién firma. -/
inductive Firmante where
  /-- Art. 2349: si puede disponer de los objetos comprendidos. -/
  | parte (puedeDisponer : Bool)
  /-- Art. 2350: mandatario; si tiene poder especial y si en él se especifican los bienes, derechos y acciones. -/
  | mandatario (poderEspecial especificaLosBienes : Bool)
  deriving DecidableEq, Repr

/-- Art. 2349: "No puede transigir sino la persona capaz de disponer de los objetos comprendidos en la transacción." Art. 2350: "Todo mandatario
necesitará de poder especial para transigir. En este poder se especificarán los bienes, derechos y acciones". -/
def puedeTransigir : Firmante → Bool
  | .parte d => d
  | .mandatario p e => p && e

/-! ## Arts. 2355 a 2361: nulidad y rescisión -/

/-- Lo que le pasa a la transacción. -/
inductive Efecto where
  | nula
  | rescindible
  /-- Solo se corrige la cuenta. -/
  | seRectifica
  /-- Vale, pero se restituye el derecho sobre uno de los objetos. -/
  | restitucionDeUnObjeto
  | firme
  deriving DecidableEq, Repr

/-- Los vicios. -/
inductive Vicio where
  /-- Art. 2355: "títulos falsificados, y en general, por dolo o violencia." -/
  | titulosFalsosDoloOViolencia
  /-- Art. 2356: título nulo; si se trató expresamente sobre su nulidad. -/
  | tituloNulo (trataronDeLaNulidad : Bool)
  /-- Art. 2357: el litigio ya terminó por sentencia firme; si las dos partes lo sabían. -/
  | litigioYaTerminado (todasLoSabian : Bool)
  /-- Art. 2358: se transigió con otra persona. -/
  | errorEnLaPersona
  /-- Art. 2359. -/
  | errorEnElObjeto
  /-- Art. 2360. -/
  | errorDeCalculo
  /-- Art. 2361: títulos auténticos, antes desconocidos, prueban que una parte no tenía derecho. Si se transigió sobre toda la controversia, si
  la otra parte los extravió u ocultó con dolo, y si el dolo tocó solo uno de los objetos. -/
  | titulosDescubiertos (sobreTodaLaControversia ocultadosConDolo soloUnObjeto : Bool)
  | ninguno
  deriving DecidableEq, Repr

/-- Art. 2355: "Es nula en todas sus partes la transacción obtenida por títulos falsificados". Art. 2356: es nula la celebrada en consideración a un
título nulo, "a menos que las partes hayan tratado expresamente sobre la nulidad del título." Art. 2357: es nula si el litigio ya terminó y "las
partes o alguna de ellas no hayan tenido conocimiento al tiempo de transigir." Art. 2358: "si se cree transigir con una persona y se transige con
otra, podrá rescindirse la transacción." Art. 2359: "El error acerca de la identidad del objeto sobre que se quiere transigir anula la
transacción." Art. 2360: el de cálculo solo se rectifica. Art. 2361: por títulos descubiertos "podrá la transacción rescindirse", salvo que
recayera "sobre toda la controversia entre las partes, habiendo varios objetos de desavenencia"; entonces solo si fueron "extraviados u ocultados
dolosamente por la parte contraria", y si el dolo tocó un solo objeto se restituye el derecho "sobre dicho objeto." -/
def efectoDelVicio : Vicio → Efecto
  | .titulosFalsosDoloOViolencia | .errorEnElObjeto => .nula
  | .tituloNulo trataron => if trataron then .firme else .nula
  | .litigioYaTerminado sabian => if sabian then .firme else .nula
  | .errorEnLaPersona => .rescindible
  | .errorDeCalculo => .seRectifica
  | .titulosDescubiertos false _ _ => .rescindible
  | .titulosDescubiertos true false _ => .firme
  | .titulosDescubiertos true true soloUno => if soloUno then .restitucionDeUnObjeto else .rescindible
  | .ninguno => .firme

/-- Transigir sobre todo el pleito protege del título que aparece después, salvo dolo. -/
example : efectoDelVicio (.titulosDescubiertos true false false) = .firme ∧
    efectoDelVicio (.titulosDescubiertos false false false) = .rescindible ∧
    efectoDelVicio (.titulosDescubiertos true true true) = .restitucionDeUnObjeto := by decide

/-- Art. 2362: "La transacción surte el efecto de cosa juzgada en última instancia; pero podrá pedirse la declaración de nulidad o la rescisión, en
conformidad a los artículos precedentes." -/
def cosaJuzgada (m : Materia) (firmantes : List Firmante) (v : Vicio) : Bool :=
  materiaTransigible m && firmantes.all puedeTransigir &&
    (efectoDelVicio v == .firme || efectoDelVicio v == .seRectifica || efectoDelVicio v == .restitucionDeUnObjeto)

theorem nunca_sobre_el_estado_civil (f : List Firmante) (v : Vicio) : cosaJuzgada .estadoCivil f v = false := rfl

example : cosaJuzgada .derechoDisputado [.parte true, .mandatario true false] .ninguno = false ∧
    cosaJuzgada .derechoDisputado [.parte true, .mandatario true true] .errorDeCalculo = true := by decide

/-! ## Arts. 2363 a 2366: a quién y a qué alcanza -/

/-- Art. 2363: si son muchos los interesados, la consentida por uno "no perjudica ni aprovecha a los otros; salvo, empero, los efectos de la
novación, en el caso de solidaridad." -/
def alcanzaAOtroInteresado (haySolidaridad transaccionConNovacion : Bool) : Bool := haySolidaridad && transaccionConNovacion

/-- Un derecho del que renunció. -/
structure Renuncia where
  /-- El derecho se refiere al objeto sobre que se transige. -/
  relativaAlObjeto : Bool
  /-- Lo adquirió después, por otro título (Art. 2366). -/
  adquiridoDespues : Bool
  deriving DecidableEq, Repr

/-- Art. 2364: la renuncia general "deberá sólo entenderse de los derechos, acciones o pretensiones relativas al objeto u objetos sobre que se
transige." Art. 2366: al que "después adquiere otro título sobre el mismo objeto, la transacción no le priva del derecho posteriormente
adquirido." ¿Se perdió el derecho? -/
def pierdeElDerecho (r : Renuncia) : Bool := r.relativaAlObjeto && !r.adquiridoDespues

/-- Art. 2365: pactada una pena contra el que no ejecuta la transacción, "habrá lugar a la pena, sin perjuicio de llevarse a efecto la transacción
en todas sus partes." -/
def exigibleAlQueIncumple (transigido pena : Nat) : Nat := transigido + pena

example : exigibleAlQueIncumple (usd 5000) (usd 500) = usd 5500 := by decide

end LeyesEcuador.CodigoCivil.Transaccion
