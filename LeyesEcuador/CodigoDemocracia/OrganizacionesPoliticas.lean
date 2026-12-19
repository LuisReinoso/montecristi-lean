import LeyesEcuador.Constitucion.Elecciones

/-!
# Organizaciones políticas: inscripción, permanencia y Fondo Partidario Permanente (Código de la Democracia, Arts. 314, 319, 320, 322, 324, 327, 327.1, 328, 338, 341, 349, 355, 357 y 374 a 378)

Autor: Daniel Sánchez

Cuántos afiliados o adherentes necesita un partido o movimiento para
inscribirse, qué votación necesita para no perder la inscripción y para recibir
el Fondo Partidario Permanente, cómo se reparte ese fondo y qué sanciones
tiene.

Las exigencias de inscripción repiten las de los Arts. 109, 110 y 112 de la
Constitución; el módulo prueba que son las mismas. Los porcentajes se comparan
en cruz, sin redondeo, con `alMenos` de `Asamblea.lean`.

La reforma del R.O.-2S. 88, 24-VII-2025, fijó el umbral de permanencia del
Art. 327 en el 5 % de los votos válidos de una elección. El del Fondo
Partidario (Art. 355) sigue en el 5 % en dos elecciones consecutivas: una
organización puede conservar la inscripción sin recibir el fondo.
-/

namespace LeyesEcuador.CodigoDemocracia

open Constitucion

/-! ## Arts. 314 y 328: plazos de inscripción -/

/-- Art. 314: "Solo podrán presentar candidaturas las organizaciones políticas
que hayan sido legalmente registradas hasta noventa días antes de la respectiva
convocatoria a elecciones." -/
def puedePresentarCandidaturas (diasAntesDeLaConvocatoria : Nat) : Bool :=
  90 ≤ diasAntesDeLaConvocatoria

/-- Art. 328: "Las organizaciones políticas podrán inscribirse hasta noventa
días antes de la convocatoria a elecciones, para participar en el proceso
electoral inmediato." Es el mismo plazo del Art. 314. -/
theorem art328_es_art314 (d : Nat) : puedePresentarCandidaturas d = decide (90 ≤ d) := rfl

/-- Como la convocatoria es al menos 120 días antes de votar (Art. 85), una
organización que participa estaba registrada al menos 210 días antes de la
elección. -/
theorem registrada_210_dias_antes (antesDeConvocatoria convocatoriaAntesDeEleccion : Nat)
    (h1 : puedePresentarCandidaturas antesDeConvocatoria = true)
    (h2 : 120 ≤ convocatoriaAntesDeEleccion) :
    210 ≤ antesDeConvocatoria + convocatoriaAntesDeEleccion := by
  simp only [puedePresentarCandidaturas, decide_eq_true_eq] at h1
  omega

/-- Art. 328: el Consejo Nacional Electoral "en el plazo de diez días,
admitirá o negará la solicitud presentada de inscripción". Si la niega, la
organización "podrá subsanarlos dentro del año siguiente de la notificación del
Consejo Nacional Electoral". Meses desde la notificación. -/
def puedeSubsanar (mesesDesdeLaNotificacion : Nat) : Bool := mesesDesdeLaNotificacion ≤ 12

/-! ## Arts. 319, 320 y 322: afiliados, adherentes y directivas -/

/-- Art. 319: los partidos acompañarán "las actas de constitución de un número
de directivas provinciales que corresponda, al menos, a la mitad de las
provincias del país, debiendo incluir a dos de las tres con mayor población".
-/
def directivasArt319 (provinciasConDirectiva provincias : Nat) (dosDeLasTresMayores : Bool) :
    Bool :=
  alMenos 1 2 provinciasConDirectiva provincias && dosDeLasTresMayores

/-- El Art. 319 es la regla de organización nacional del Art. 109 de la
Constitución. -/
theorem art319_es_art109 (p t : Nat) (c : Bool) :
    directivasArt319 p t c = organizacionNacional p t c := rfl

/-- Con 24 provincias hacen falta doce directivas. -/
example : directivasArt319 12 24 true = true := by decide
example : directivasArt319 11 24 true = false := by decide

/-- Art. 320: el registro de afiliados se compone de fichas "correspondientes
al menos al uno punto cinco por ciento del registro electoral utilizado en la
última elección pluripersonal de carácter nacional". -/
def afiliadosArt320 (afiliados registroElectoral : Nat) : Bool :=
  alMenos 3 200 afiliados registroElectoral

/-- Es el mismo 1,5 % del Art. 109 de la Constitución. -/
theorem art320_es_art109 (a r : Nat) : afiliadosArt320 a r = registroAfiliadosPartido a r := rfl

/-- Art. 320: "Del total de afiliados y afiliadas únicamente el sesenta por
ciento deberá provenir de las provincias de mayor población y el cuarenta por
ciento, obligatoriamente provendrán de las provincias restantes." Se lee como
un máximo de 60 % de las provincias más pobladas y un mínimo de 40 % del resto
(I-1008). -/
def distribucionArt320 (deLasMayores deLasRestantes : Nat) : Bool :=
  alMenos 2 5 deLasRestantes (deLasMayores + deLasRestantes)

/-- Con un registro de 13 millones (cifra de ejemplo), un partido necesita
195.000 afiliados, y al menos 78.000 de las provincias que no son las más
pobladas. -/
example : afiliadosArt320 195000 13000000 = true ∧ afiliadosArt320 194999 13000000 = false := by
  decide

example : distribucionArt320 117000 78000 = true ∧ distribucionArt320 117001 77999 = false := by
  decide

/-- Art. 322: los movimientos acompañarán adherentes "en un número equivalente
a, por lo menos, el uno punto cinco por ciento el registro electoral utilizado
en la última elección de la jurisdicción". -/
def adherentesArt322 (adherentes registroJurisdiccion : Nat) : Bool :=
  alMenos 3 200 adherentes registroJurisdiccion

/-- Es el 1,5 % del Art. 112 de la Constitución. -/
theorem art322_es_art112 (a r : Nat) : adherentesArt322 a r = firmasMovimiento a r := rfl

/-- Art. 322: el registro de adherentes permanentes "no será inferior al diez
por ciento del total de sus adherentes". -/
def adherentesPermanentes (permanentes adherentes : Nat) : Bool :=
  alMenos 1 10 permanentes adherentes

/-! ## Arts. 324 y 357: movimientos con derechos de partido -/

/-- Art. 324: los movimientos "que obtuvieren el equivalente al cinco por
ciento de los votos válidos a nivel nacional en dos elecciones pluripersonales
consecutivas, adquirirán iguales derechos" que los partidos. Es la regla del
Art. 110 de la Constitución (`adquiereDerechosDePartido`), con el porcentaje. `resultados` son
los votos y los válidos de las elecciones pluripersonales nacionales, de la
más antigua a la más reciente. -/
def cincoPorCientoEnLasDosUltimas : List (Nat × Nat) → Bool
  | a :: b :: r =>
    match r with
    | [] => alMenos 1 20 a.1 a.2 && alMenos 1 20 b.1 b.2
    | _ => cincoPorCientoEnLasDosUltimas (b :: r)
  | _ => false

example : cincoPorCientoEnLasDosUltimas [(6, 100), (5, 100)] = true := by decide
example : cincoPorCientoEnLasDosUltimas [(6, 100), (4, 100)] = false := by decide
example : cincoPorCientoEnLasDosUltimas [(1, 100), (6, 100), (5, 100)] = true := by decide

/-- Art. 357: los movimientos con ese resultado "tendrán un año para completar
los requisitos establecidos en esta ley para los partidos políticos". Meses
desde la segunda elección. -/
def enPlazoParaSerPartido (meses : Nat) : Bool := meses ≤ 12

/-! ## Art. 327: cancelación de la inscripción -/

/-- Resultado de una organización nacional en una elección general. Si fue en
alianza, son los de toda la alianza y `organizacionesEnAlianza` cuenta cuántas
la formaron (1 si fue sola). -/
structure ResultadoNacional where
  votos : Nat
  validos : Nat
  asambleistas : Nat
  alcaldias : Nat
  totalAlcaldias : Nat
  cantonesConConcejal : Nat
  totalCantones : Nat
  organizacionesEnAlianza : Nat := 1
  deriving Repr

/-- Art. 327, numeral 3: se cancela la inscripción "Si las organizaciones
políticas de ámbito nacional no obtienen el cinco por ciento (5%) de los votos
válidos en una elección pluripersonal a nivel nacional; o, al menos tres
representantes a la Asamblea Nacional; o, al menos el ocho por ciento (8%) de
alcaldías; o, por lo menos un concejal o concejala en cada uno de, al menos, el
diez por ciento (10%) de los cantones del país."

En alianza, "se tomará la totalidad de dignidades electas o el porcentaje de
votación obtenida por la alianza, para ser dividida en partes iguales para cada
una de las organizaciones políticas participantes en la alianza". Dividir para
`n` se compara multiplicando el umbral por `n`, sin redondeo (I-1009). -/
def conservaInscripcionNacional (r : ResultadoNacional) : Bool :=
  let n := r.organizacionesEnAlianza
  r.validos * 5 * n ≤ r.votos * 100
    || 3 * n ≤ r.asambleistas
    || r.totalAlcaldias * 8 * n ≤ r.alcaldias * 100
    || r.totalCantones * 10 * n ≤ r.cantonesConConcejal * 100

/-- Art. 327, numeral 4: se cancela el movimiento local "que no obtenga al
menos el cinco por ciento (5%) en una elección, en su jurisdicción". -/
def conservaInscripcionLocal (votos validos organizacionesEnAlianza : Nat) : Bool :=
  validos * 5 * organizacionesEnAlianza ≤ votos * 100

/-- Sola, una organización con el 5 % exacto se mantiene. -/
example : conservaInscripcionNacional ⟨5, 100, 0, 0, 221, 0, 221, 1⟩ = true := by decide

/-- Una alianza de dos con el 8 % y nada más: a cada una le toca el 4 % y las
dos pierden la inscripción. -/
example : conservaInscripcionNacional ⟨8, 100, 0, 0, 221, 0, 221, 2⟩ = false := by decide

/-- Tres asambleístas bastan aunque los votos no lleguen al 5 %. -/
example : conservaInscripcionNacional ⟨1, 100, 3, 0, 221, 0, 221, 1⟩ = true := by decide

/-- Ir en alianza nunca facilita conservar la inscripción: lo que alcanza a
una organización dentro de una alianza de `n` le alcanzaría sola con los mismos
resultados. -/
theorem alianza_no_facilita (r : ResultadoNacional) (h1 : 1 ≤ r.organizacionesEnAlianza)
    (h : conservaInscripcionNacional r = true) :
    conservaInscripcionNacional { r with organizacionesEnAlianza := 1 } = true := by
  simp only [conservaInscripcionNacional, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  have m1 : r.validos * 5 * 1 ≤ r.validos * 5 * r.organizacionesEnAlianza :=
    Nat.mul_le_mul_left _ h1
  have m2 : 3 * 1 ≤ 3 * r.organizacionesEnAlianza := Nat.mul_le_mul_left _ h1
  have m3 : r.totalAlcaldias * 8 * 1 ≤ r.totalAlcaldias * 8 * r.organizacionesEnAlianza :=
    Nat.mul_le_mul_left _ h1
  have m4 : r.totalCantones * 10 * 1 ≤ r.totalCantones * 10 * r.organizacionesEnAlianza :=
    Nat.mul_le_mul_left _ h1
  rcases h with ((h | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Nat.le_trans m1 h)))
  · exact Or.inl (Or.inl (Or.inr (Nat.le_trans m2 h)))
  · exact Or.inl (Or.inr (Nat.le_trans m3 h))
  · exact Or.inr (Nat.le_trans m4 h)

/-- Art. 327, numeral 5: la alianza puede ampliar su vigencia si lo comunica
"a más tardar dentro de los ciento ochenta (180) días posteriores a la
conclusión del proceso electoral". -/
def ampliacionDeAlianzaATiempo (dias : Nat) : Bool := dias ≤ 180

/-- Art. 327, numeral 7: se cancela "Por haber disminuido el total de sus
afiliados o adherentes permanentes a una cifra inferior al 50% del número
exigido por la ley para su inscripción". -/
def cancelaPorAfiliados (afiliados exigidos : Nat) : Bool := afiliados * 2 < exigidos

/-- Art. 327: "La cancelación de una organización política podrá ser resuelta
por el Consejo Nacional Electoral hasta ciento veinte días antes de la
convocatoria a elecciones." -/
def cancelacionATiempo (diasAntesDeLaConvocatoria : Nat) : Bool :=
  120 ≤ diasAntesDeLaConvocatoria

/-- El Consejo puede cancelar una organización solo antes de que venza el
plazo para inscribir nuevas (Art. 314): 120 días antes de la convocatoria es
antes de 90 días antes. -/
theorem cancelar_antes_del_cierre (d : Nat) (h : cancelacionATiempo d = true) :
    puedePresentarCandidaturas d = true := by
  simp only [cancelacionATiempo, puedePresentarCandidaturas, decide_eq_true_eq] at *
  omega

/-! ## Arts. 327 y 327.1: quién designa al liquidador -/

/-- Causales del Art. 327 por las que el Consejo designa al liquidador, según
el último inciso del Art. 327: "las causales de los numerales 3, 4, 5, 6, 7 y 8
de este artículo". -/
def liquidadorPorElConsejoArt327 : List Nat := [3, 4, 5, 6, 7, 8]

/-- Según el Art. 327.1: "las causales de los numerales 3, 4, 6 , 7 y 8 del
artículo 327". -/
def liquidadorPorElConsejoArt3271 : List Nat := [3, 4, 6, 7, 8]

/-- Los dos artículos no coinciden en el numeral 5 (alianza que concluye): el
Art. 327 deja su liquidación al Consejo y el Art. 327.1 no. Las causales 1 y 2
las liquida la propia organización según los dos. -/
theorem liquidador_numeral_5_en_conflicto :
    liquidadorPorElConsejoArt327.contains 5 = true ∧
      liquidadorPorElConsejoArt3271.contains 5 = false ∧
      liquidadorPorElConsejoArt327.erase 5 = liquidadorPorElConsejoArt3271 := by decide

/-- La lista que se aplica es la del Art. 327, sustituido en 2025 (R.O.-S. 88,
24-VII-2025), posterior al Art. 327.1 de 2020 (I-1010). -/
def liquidadorPorElConsejo : List Nat := liquidadorPorElConsejoArt327

theorem alianza_liquidada_por_el_consejo : liquidadorPorElConsejo.contains 5 = true := by decide

/-! ## Arts. 338, 341 y 349: vida interna -/

/-- Art. 338: los afiliados o adherentes "con el apoyo del diez por ciento del
total de los registrados dentro de la organización política, tendrán derecho a
proponer una consulta interna para revocar el mandato". La revocatoria
"podrá ser realizada por una sola vez, transcurrida por lo menos la mitad del
período de desempeño de las funciones". -/
def puedeProponerRevocatoriaInterna (apoyos registrados transcurrido periodo : Nat)
    (yaSePropuso : Bool) : Bool :=
  alMenos 1 10 apoyos registrados && periodo ≤ 2 * transcurrido && !yaSePropuso

/-- Art. 338: "Para la aprobación de la consulta interna, se requerirá la
mayoría absoluta de los votos válidos emitidos." Es la regla de la revocatoria
de las autoridades que no son el Presidente (Art. 106 de la Constitución). -/
def apruebaConsultaInterna (si validos : Nat) : Bool := mayoriaAbsoluta si validos

theorem consulta_interna_como_revocatoria (si validos sufragantes : Nat) :
    apruebaConsultaInterna si validos = apruebaRevocatoria false ⟨si, validos, sufragantes⟩ :=
  rfl

/-- Art. 341: "Ningún ciudadano podrá estar afiliado o ser adherente permanente
a más de una organización política." -/
def afiliacionValida (organizaciones : Nat) : Bool := organizaciones ≤ 1

/-- Art. 349: las autoridades se eligen "al menos cada cuatro años" y "podrán
ser reelectos consecutivamente, por una sola vez". `periodosConsecutivos`
cuenta los períodos seguidos ya ejercidos. -/
def puedeReelegirseInterna (periodosConsecutivos : Nat) : Bool := periodosConsecutivos ≤ 1

/-- La regla interna repite el límite del Art. 114 de la Constitución. -/
theorem reeleccion_interna_como_art114 (n : Nat) :
    puedeReelegirseInterna n = puedeReelegirseArt114 n := rfl

/-! ## Arts. 355 y 357: Fondo Partidario Permanente -/

/-- Lo que el Art. 355 necesita saber de una organización. -/
structure DerechoAlFondo where
  cincoPorCientoEnDosElecciones : Bool
  asambleistas : Nat
  alcaldias : Nat
  totalAlcaldias : Nat
  cantonesConConcejal : Nat
  totalCantones : Nat
  deriving Repr

/-- Art. 355: reciben asignaciones del Estado cuando obtengan "1. Al menos el
cinco por ciento de los votos válidos en dos elecciones pluripersonales
consecutivas a nivel nacional; o, 2. Al menos tres representantes a la Asamblea
Nacional; o, 3. El ocho por ciento de alcaldías; o, 4. Por lo menos un concejal
o concejala en cada uno de, al menos, el diez por ciento de los cantones del
país." -/
def recibeFondo (d : DerechoAlFondo) : Bool :=
  d.cincoPorCientoEnDosElecciones || 3 ≤ d.asambleistas
    || alMenos 8 100 d.alcaldias d.totalAlcaldias
    || alMenos 10 100 d.cantonesConConcejal d.totalCantones

/-- Una organización sola con el 6 % de los válidos en su primera elección, sin
asambleístas, alcaldías ni concejales: conserva la inscripción (Art. 327) pero
no recibe el fondo (Art. 355). -/
theorem permanece_sin_fondo :
    conservaInscripcionNacional ⟨6, 100, 0, 0, 221, 0, 221, 1⟩ = true ∧
      recibeFondo ⟨false, 0, 0, 221, 0, 221⟩ = false := by decide

/-- Art. 355: el fondo es "una partida cuyo monto será equivalente al cero coma
tres por mil de los egresos fiscales constantes del mismo". -/
def montoFondoPartidario (egresosFiscales : Centavos) : Centavos := egresosFiscales * 3 / 10000

/-- Con egresos fiscales de US$ 30.000 millones (cifra de ejemplo), el fondo es
de US$ 9 millones. -/
example : montoFondoPartidario (usd 30000000000) = usd 9000000 := by decide

/-- Art. 355: "El cincuenta por ciento en partes iguales a cada una de las
organizaciones políticas que tengan este derecho; el treinta y cinco por ciento
en forma proporcional al número de votos obtenidos por cada una en las últimas
elecciones pluripersonales; y, el quince por ciento para el Instituto de
Investigación y Análisis Político Electoral". Lo que recibe cada organización,
según sus votos. Los centavos se redondean hacia abajo (I-01). -/
def repartoFondo (fondo : Centavos) (votos : List Nat) : List Centavos :=
  (repartir (fondo * 35 / 100) votos).map (· + fondo * 50 / 100 / votos.length)

/-- La parte del Instituto. -/
def parteInstituto (fondo : Centavos) : Centavos := fondo * 15 / 100

/-- Las organizaciones nunca reciben más del 85 % del fondo. -/
theorem reparto_no_pasa_del_85 (fondo : Centavos) (votos : List Nat) :
    (repartoFondo fondo votos).sum ≤ fondo * 85 / 100 := by
  have hr := repartir_sum_le (fondo * 35 / 100) votos
  have hlen : (repartir (fondo * 35 / 100) votos).length = votos.length := by
    simp [repartir]
  have hmap : ∀ (l : List Nat) (k : Nat),
      (l.map (· + k)).sum = l.sum + l.length * k := by
    intro l k
    induction l with
    | nil => simp
    | cons a as ih => simp [ih, Nat.succ_mul]; omega
  have heq : votos.length * (fondo * 50 / 100 / votos.length) ≤ fondo * 50 / 100 := by
    rcases Nat.eq_zero_or_pos votos.length with h0 | hp
    · simp [h0]
    · exact Nat.mul_div_le _ _
  have hd := div_add_div_le (fondo * 35) (fondo * 50) 100
  have h85 : fondo * 35 + fondo * 50 = fondo * 85 := (Nat.mul_add fondo 35 50).symm
  rw [h85] at hd
  calc (repartoFondo fondo votos).sum
      = (repartir (fondo * 35 / 100) votos).sum
          + votos.length * (fondo * 50 / 100 / votos.length) := by
        simp only [repartoFondo, hmap, hlen]
    _ ≤ fondo * 35 / 100 + fondo * 50 / 100 := Nat.add_le_add hr heq
    _ ≤ fondo * 85 / 100 := hd

/-- Dos organizaciones con 600 y 400 mil votos y un fondo de US$ 1.000: cada
una recibe US$ 250 por partes iguales, y US$ 210 y US$ 140 por votos. -/
example : repartoFondo (usd 1000) [600000, 400000] = [usd 460, usd 390] := by decide

/-- Art. 355: "Al menos el cincuenta por ciento de los recursos recibidos será
para la formación y capacitación de nuevos líderes" y "Las organizaciones
políticas no destinarán más del treinta por ciento de los recursos recibidos
para funcionamiento institucional." -/
def usoDelFondoValido (recibido formacion funcionamiento : Centavos) : Bool :=
  alMenos 1 2 formacion recibido && funcionamiento * 10 ≤ recibido * 3
    && formacion + funcionamiento ≤ recibido

/-- Art. 355: "Cuando alguno o varios de sus integrantes alcancen por separado
uno de estos requisitos, la alianza recibirá un porcentaje adicional del 20% de
los recursos que le corresponde a cada una de ellas." -/
def fondoAlianza (asignaciones : List Centavos) : Centavos :=
  (asignaciones.map fun a => a + a * 20 / 100).sum

example : fondoAlianza [usd 100, usd 50] = usd 180 := by decide

/-! ## Arts. 374 a 378: sanciones a las organizaciones -/

/-- Art. 374: multas "desde diez hasta cien remuneraciones mensuales
unificadas" y suspensión "de hasta veinte y cuatro meses". La multa en
remuneraciones y la suspensión en meses están en rango. -/
def sancionArt374Valida (remuneraciones mesesSuspension : Nat) : Bool :=
  (remuneraciones == 0 || (10 ≤ remuneraciones && remuneraciones ≤ 100))
    && mesesSuspension ≤ 24

/-- Art. 374: "Cuando un partido político se encuentre en mora por más de dos
años con el Servicio de Rentas Internas, no podrá recibir recursos del Estado
para su financiamiento." Meses de mora. -/
def bloqueadoPorMoraSRI (mesesDeMora : Nat) : Bool := 24 < mesesDeMora

/-- Art. 375: el Consejo "suspenderá hasta por doce meses el registro a la
organización política que omita entregar el informe económico financiero, en
las condiciones establecidas en esta ley, por dos años consecutivos". Si a los
doce meses no regulariza, "el Consejo Nacional Electoral cancelará su
registro". -/
inductive EstadoRegistro where
  | vigente
  | suspendido
  | cancelado
  deriving Repr, DecidableEq

def estadoPorInformes (aniosSinInforme mesesDeSuspension : Nat) (regularizo : Bool) :
    EstadoRegistro :=
  if aniosSinInforme < 2 || regularizo then .vigente
  else if mesesDeSuspension < 12 then .suspendido
  else .cancelado

example : estadoPorInformes 2 6 false = .suspendido := by decide
example : estadoPorInformes 2 12 false = .cancelado := by decide
example : estadoPorInformes 2 6 true = .vigente := by decide

/-- Art. 376: quien acepta financiamiento contrario a la ley paga "una multa
equivalente al doble del monto de la contribución ilegal"; quien omite declarar
un ingreso, "un monto que va de dos hasta cinco veces del valor del ingreso
omitido". -/
def multaPorAporteIlegal (contribucion : Centavos) : Centavos := 2 * contribucion

def multaPorOmisionValida (omitido multa : Centavos) : Bool :=
  2 * omitido ≤ multa && multa ≤ 5 * omitido

/-- La multa por aceptar un aporte ilegal es la mínima de las que puede tener
un ingreso omitido del mismo valor. -/
theorem aporte_ilegal_es_minimo_por_omision (x : Centavos) :
    multaPorOmisionValida x (multaPorAporteIlegal x) = true := by
  have h : 2 * x ≤ 5 * x := Nat.mul_le_mul_right x (by decide)
  simp [multaPorOmisionValida, multaPorAporteIlegal, h]

/-- Art. 377: "Se suspenderá el derecho a recibir financiamiento público anual
hasta por dos años". Art. 378: los responsables "no podrán volver a ser
elegidos ni podrán ser candidatos hasta por cinco años". -/
def aniosMaximosSinFinanciamiento : Nat := 2

def aniosMaximosSinCandidatura : Nat := 5

end LeyesEcuador.CodigoDemocracia
