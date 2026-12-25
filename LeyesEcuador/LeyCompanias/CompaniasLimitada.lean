import LeyesEcuador.LeyCompanias.CompaniasJuntasGenerales
import LeyesEcuador.LeyCompanias.CompaniasParticipacionesYAcciones

/-!
# Compañía de responsabilidad limitada (Ley de Compañías, Arts. 42, 94, 96, 98, 99, 100, 108.1, 108.2, 108.3, 110, 111, 112, 114, 115, 118, 124, 129, 131, 133, 136, 137, 137.1, 137.2, 138, 140, 145 y 146)

Autor: Daniel Sánchez

Quién puede ser socio de cada especie, las obligaciones adicionales, el
aumento y la reducción del capital, los derechos y deberes de los socios
(incluida la sociedad extranjera), los administradores y los plazos de la
constitución.

La inscripción, la capacidad y los pactos arbitrales de la anónima (Arts. 145,
146 y 146.1) tienen la misma regla y van aquí junto a la limitada.
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Quién puede ser socio (Arts. 42, 98, 99, 100 y 145) -/

/-- Quien quiere entrar en una compañía. -/
inductive Aspirante where
  | naturalCapaz
  | menorEmancipadoAutorizado
  | juridicaNacional
  | bancoOSeguros
  | extranjeraNominativa
  | extranjeraConTitulosAlPortador
  deriving Repr, DecidableEq

/-- Art. 42: "Las personas jurídicas no podrán asociarse a una compañía en nombre
colectivo." El menor "aunque tenga autorización general para comerciar, necesita
de autorización especial" para la colectiva; `autorizacionEspecial` dice si la
tiene. -/
def puedeSerSocioDeColectiva (a : Aspirante) (autorizacionEspecial : Bool) : Bool :=
  match a with
  | .naturalCapaz => true
  | .menorEmancipadoAutorizado => autorizacionEspecial
  | _ => false

/-- Art. 98: "El menor emancipado, autorizado para comerciar, no necesitará
autorización especial para participar en la formación de esta especie de
compañías." Art. 100: "Las personas jurídicas, con excepción de los bancos,
compañías de seguro, capitalización y ahorros, pueden ser socias de las compañías
de responsabilidad limitada". Las sociedades extranjeras pueden si su capital
está representado solo por títulos nominativos "y de ninguna manera al
portador." -/
def puedeSerSocioDeLimitada : Aspirante → Bool
  | .bancoOSeguros => false
  | .extranjeraConTitulosAlPortador => false
  | _ => true

/-- Art. 145, anónima: "Las personas jurídicas nacionales pueden ser fundadoras o
accionistas en general de las compañías anónimas, pero las compañías extranjeras
solamente podrán serlo si sus capitales estuvieren representados únicamente por
acciones, participaciones o partes sociales nominativas". Los bancos y seguros no
están excluidos por esta ley. -/
def puedeSerAccionistaDeAnonima : Aspirante → Bool
  | .extranjeraConTitulosAlPortador => false
  | _ => true

/-- Quien cabe en la colectiva cabe en la limitada, y quien cabe en la limitada
cabe en la anónima. -/
theorem de_colectiva_a_limitada (a : Aspirante) (e : Bool)
    (h : puedeSerSocioDeColectiva a e = true) : puedeSerSocioDeLimitada a = true := by
  cases a <;> simp_all [puedeSerSocioDeColectiva, puedeSerSocioDeLimitada]

theorem de_limitada_a_anonima (a : Aspirante) (h : puedeSerSocioDeLimitada a = true) :
    puedeSerAccionistaDeAnonima a = true := by
  cases a <;> simp_all [puedeSerAccionistaDeAnonima, puedeSerSocioDeLimitada]

/-- Parentesco entre dos fundadores de una limitada. -/
inductive Vinculo where
  | ninguno
  | conyuges
  | padreEHijoNoEmancipado
  | padreEHijoEmancipado
  deriving Repr, DecidableEq

/-- Art. 99: no pueden constituir una limitada "entre padres e hijos no emancipados
ni entre cónyuges." -/
def puedenConstituirLimitada : Vinculo → Bool
  | .conyuges => false
  | .padreEHijoNoEmancipado => false
  | _ => true

/-! ## Objeto, existencia y operación (Arts. 94, 96, 136, 137, 138 y 146) -/

/-- Operaciones que puede proponerse una limitada. -/
inductive Operacion where
  | civil
  | mercantil
  | banco
  | seguros
  | capitalizacion
  | ahorro
  deriving Repr, DecidableEq

/-- Art. 94: la limitada puede realizar "toda clase de actos civiles o de comercio y
operaciones mercantiles permitidos por la Ley, excepción hecha de operaciones de
banco, seguros, capitalización y ahorro." -/
def operacionPermitidaALimitada : Operacion → Bool
  | .civil => true
  | .mercantil => true
  | _ => false

/-- Art. 96: "El principio de existencia de esta especie de compañía es la fecha de
inscripción del contrato social en el Registro Mercantil." Arts. 136 y 146, para
la limitada y la anónima: "La compañía existirá y adquirirá personalidad jurídica
desde el momento de dicha inscripción." `hoy` y la inscripción son días. -/
def companiaExiste (diaDeInscripcion : Option Nat) (hoy : Nat) : Bool :=
  match diaDeInscripcion with
  | some d => decide (d ≤ hoy)
  | none => false

/-- Arts. 136 y 146: "La compañía solo podrá operar a partir de la obtención del
Registro Único de Contribuyentes". -/
def companiaPuedeOperar (diaDeInscripcion diaDelRuc : Option Nat) (hoy : Nat) : Bool :=
  companiaExiste diaDeInscripcion hoy &&
    match diaDelRuc with
    | some r => decide (r ≤ hoy)
    | none => false

/-- Inscrita y sin RUC, la compañía existe pero no opera. -/
theorem sin_ruc_no_opera (i : Option Nat) (h : Nat) : companiaPuedeOperar i none h = false := by
  simp [companiaPuedeOperar]

example : companiaExiste (some 10) 12 = true ∧ companiaPuedeOperar (some 10) (some 15) 12 = false
    := by decide

/-- Art. 137, numeral 4: la escritura dice la duración, si no es indefinida. "Si nada
se expresa en el estatuto, se entenderá que la sociedad se ha constituido por
término indefinido". Es el dato `plazoIndefinido` de la causal de disolución del
Art. 360. -/
def duracionIndefinida (aniosEnElEstatuto : Option Nat) : Bool := aniosEnElEstatuto.isNone

/-- Art. 138: la inscripción la piden los administradores "dentro de los treinta días
de otorgada la escritura. Si éstos no lo hicieren dentro del plazo indicado,
podrá hacerlo cualquiera de los socios a costa del responsable de la omisión." -/
def socioPuedePedirLaInscripcion (diasDesdeLaEscritura : Nat) : Bool :=
  decide (30 < diasDesdeLaEscritura)

/-! ## Obligaciones adicionales (Arts. 108.1 a 108.3) -/

/-- Lo que un socio promete a la limitada además de su aporte. -/
inductive Promesa where
  | darDinero (monto : Nat)
  | darBienes (valor : Nat)
  | serviciosProfesionales
  | trabajoPersonal
  | noHacer
  deriving Repr, DecidableEq

inductive ObligacionAdicional where
  | prestacionAccesoria
  | aportacionSuplementaria
  deriving Repr, DecidableEq

/-- Art. 108.1: "Las prestaciones accesorias consisten en obligaciones de dar bienes que
no sean dinero; en obligaciones de hacer que constituyan únicamente servicios
profesionales prestados por los socios a favor de la compañía de que formen
parte; o, en obligaciones de no hacer." Y "Las aportaciones suplementarias
consisten exclusivamente en obligaciones de dar dinero." El trabajo en
dependencia no cabe en ninguna de las dos (Art. 115, literal e; I-1229). -/
def claseDeObligacion : Promesa → Option ObligacionAdicional
  | .darDinero _ => some .aportacionSuplementaria
  | .darBienes _ => some .prestacionAccesoria
  | .serviciosProfesionales => some .prestacionAccesoria
  | .noHacer => some .prestacionAccesoria
  | .trabajoPersonal => none

/-- Art. 115, literal e): "Queda prohibido pactar prestaciones accesorias consistentes
en trabajo o en servicio personal de los socios". -/
theorem trabajo_personal_prohibido : claseDeObligacion .trabajoPersonal = none := rfl

/-- Art. 108.3: la responsabilidad del obligado a dar bienes o dinero "no se limitará al
valor de su aporte sino al de éste incrementado en el importe de la obligación
adicional que hubiera contraído." En cambio "Las prestaciones accesorias de hacer
o de no hacer no alteran la responsabilidad que, de acuerdo con las reglas
generales, es inherente al socio de esta compañía." -/
def responsabilidadDelSocio (aporte : Nat) : Promesa → Nat
  | .darDinero m => aporte + m
  | .darBienes v => aporte + v
  | _ => aporte

theorem responsabilidad_al_menos_el_aporte (a : Nat) (p : Promesa) :
    a ≤ responsabilidadDelSocio a p := by
  cases p <;> simp [responsabilidadDelSocio]

example : responsabilidadDelSocio (usd 400) (.darDinero (usd 100)) = usd 500 := by decide
example : responsabilidadDelSocio (usd 400) .serviciosProfesionales = usd 400 := by decide

/-- Art. 108.2: incluir una obligación adicional "requerirá del consentimiento unánime
de los socios, a no ser que el estatuto hubiere establecido, previamente, un quórum
diferente para este efecto." Art. 108.3: modificarla o extinguirla "requerirá del
consentimiento unánime del capital social expresado en junta general, a no ser que
el estatuto estableciere otro quórum decisorio al respecto." `quorumEstatutario`
es el porcentaje del capital que fijó el estatuto. -/
def acuerdoSobreObligacionesValido (quorumEstatutario : Option Nat) (capitalAFavor
    capitalSocial : Nat) : Bool :=
  decide (capitalSocial * quorumEstatutario.getD 100 ≤ capitalAFavor * 100)

example : acuerdoSobreObligacionesValido none 99 100 = false := by decide
example : acuerdoSobreObligacionesValido (some 75) 75 100 = true := by decide

/-! ## Unanimidad del capital para pactos estatutarios (Arts. 137.1, 137.2 y 146.1) -/

/-- Art. 137.1: para incluir, cambiar o quitar causas de separación voluntaria "será
necesario el consentimiento del 100% del capital social." Art. 137.2, y Art. 146.1
para la anónima: las cláusulas de mediación o arbitraje "sólo podrán ser incluidas,
modificadas o suprimidas mediante la resolución unánime de los titulares del cien
por ciento (100 %) del capital social." -/
def pactoEstatutarioUnanime (capitalQueConsiente capitalSocial : Nat) : Bool :=
  decide (capitalSocial ≤ capitalQueConsiente)

/-- El mismo consentimiento que pide el Art. 113 para ceder a un tercero. -/
theorem pacto_como_cesion_a_tercero (c k : Nat) :
    pactoEstatutarioUnanime c k = cesionPermitida false c k := by
  simp [pactoEstatutarioUnanime, cesionPermitida]

/-! ## Aumento y reducción del capital (Arts. 110, 111, 112 y 140) -/

/-- Art. 110: "Si se acordare el aumento del capital social, los socios tendrán derecho
de preferencia para suscribirlo en proporción a sus aportes sociales, a no ser que
conste lo contrario del contrato social." Es la misma cuenta que la de la anónima
(`accionesPreferentes`). -/
def participacionesPreferentes (excluidaEnElContrato : Bool) (delSocio emitidas nuevas : Nat) :
    Nat :=
  if excluidaEnElContrato then 0 else accionesPreferentes delSocio emitidas nuevas

/-- Art. 140: las participaciones que nadie tomó se ofrecen a los socios que ejercieron
la preferencia "durante un plazo no superior a quince días desde la conclusión de
la junta general que acordó el aumento de capital social." Si son varios, "éstas se
adjudicarán en proporción a las que cada uno de ellos ya tuviere en la sociedad".
Después "las participaciones podrán ser asumidas por terceras personas." -/
def adjudicacionDeSobrantes (sobrantes : Nat) (deLosInteresados : List Nat) : List Nat :=
  repartir sobrantes deLosInteresados

def terceroPuedeSuscribir (diasDesdeLaJunta : Nat) : Bool := decide (15 < diasDesdeLaJunta)

example : adjudicacionDeSobrantes 30 [40, 20] = [20, 10] := by decide
example : terceroPuedeSuscribir 15 = false := by decide

theorem adjudicacion_no_excede (s : Nat) (l : List Nat) :
    (adjudicacionDeSobrantes s l).sum ≤ s := repartir_sum_le s l

/-- Art. 111: el capital de la limitada se reduce "solamente en los siguientes casos". -/
inductive CausaDeReduccion where
  | exclusionDeSocio
  | absorcionDePerdidas
  | amortizacion
  | condonacionDeLoNoPagado
  | excedenteInnecesario
  | otra
  deriving Repr, DecidableEq

/-- Art. 111: "a) Por exclusión de uno o más de sus socios, situación en la cual la
porción reducida será devuelta al socio, previa la liquidación de su aporte; b) Por
absorción de pérdidas con cargo al capital; c) Por amortización de las
participaciones sociales, de acuerdo con el artículo siguiente; d) Por condonación
del capital suscrito y no pagado; y, e) Por eliminación del excedente de capital
que, por no utilizarse en el giro de la compañía, resulte innecesario." Art. 112:
"La amortización de las participaciones no podrá exceder del cincuenta por ciento
del capital social." -/
def reduccionPermitida (c : CausaDeReduccion) (monto capitalSocial : Nat) : Bool :=
  match c with
  | .otra => false
  | .amortizacion => decide (monto * 2 ≤ capitalSocial)
  | _ => decide (monto ≤ capitalSocial)

example : reduccionPermitida .amortizacion 50 100 = true := by decide
example : reduccionPermitida .amortizacion 51 100 = false := by decide
example : reduccionPermitida .absorcionDePerdidas 51 100 = true := by decide

/-! ## Derechos de los socios (Art. 114) -/

/-- Art. 114, literal a): "Para efectos de la votación, cada participación dará al socio
el derecho a un voto". -/
def votosDelSocio (participaciones : Nat) : Nat := participaciones

/-- Art. 114, literal b): los beneficios se perciben "a prorrata de la participación
social pagada, siempre que en el contrato social no se hubiere dispuesto otra cosa
en cuanto a la distribución de las ganancias". -/
def beneficiosDeLimitada (utilidad : Nat) (pagadoPorSocio : List Nat)
    (repartoPactado : Option (List Nat)) : List Nat :=
  repartoPactado.getD (repartir utilidad pagadoPorSocio)

example : beneficiosDeLimitada (usd 900) [200, 100] none = [usd 600, usd 300] := by decide

/-- Art. 114, literal i): se puede pedir la junta "cuando las aportaciones de los
solicitantes representen no menos de la décima parte del capital social". Es el
diez por ciento del Art. 120. -/
theorem decima_parte_es_el_diez_por_ciento (a c : Nat) :
    puedePedirConvocatoria a c = decide (c ≤ a * 10) := by
  simp [puedePedirConvocatoria, alMenos]

/-- Art. 114, literal d): el socio no devuelve las ganancias recibidas de buena fe,
"pero, si las cantidades percibidas en este concepto no correspondieren a beneficios
realmente obtenidos, estarán obligados a reintegrarlas a la compañía". -/
def gananciaPorReintegrar (percibido beneficioReal : Nat) : Nat := percibido - beneficioReal

/-- Art. 114, literal j): la acción de reintegro contra los administradores "no podrá
ejercitarla si la junta general aprobó las cuentas de los gerentes o
administradores." -/
def accionDeReintegroPermitida (juntaAproboLasCuentas : Bool) : Bool := !juntaAproboLasCuentas

/-! ## Socia extranjera (Arts. 115, literal h, y 131) -/

/-- Art. 115, literal h): la sociedad extranjera presenta su certificación "durante el
mes de diciembre de cada año". Si no la presenta "antes de la instalación de la
próxima junta general de socios del año siguiente que deberá conocer los estados
financieros e informes de ejercicio, la sociedad o persona jurídica extranjera no
podrá concurrir, ni intervenir ni votar en dicha junta general." -/
def sociaExtranjeraPuedeVotar (presentoAntesDeLaJunta : Bool) : Bool := presentoAntesDeLaJunta

/-- Art. 115, literal h): "La sociedad o persona jurídica extranjera que incumpliere
esta obligación por dos o más años consecutivos podrá ser excluida de la compañía". -/
def sociaExtranjeraExcluible (aniosConsecutivosSinPresentar : Nat) : Bool :=
  decide (2 ≤ aniosConsecutivosSinPresentar)

/-- Art. 131: el incumplimiento obliga a "suspender la distribución de dividendos,
beneficios, utilidades, rendimientos o similares de los derechos representativos de
capital, únicamente respecto de la socia remisa." Dividendo que se le paga y el que
queda retenido. -/
def dividendoDeSociaExtranjera (alDia : Bool) (dividendo : Nat) : Nat × Nat :=
  if alDia then (dividendo, 0) else (0, dividendo)

/-- La suspensión no hace perder el dividendo: lo pagado y lo retenido suman lo mismo. -/
theorem suspension_no_quita_el_dividendo (a : Bool) (d : Nat) :
    (dividendoDeSociaExtranjera a d).1 + (dividendoDeSociaExtranjera a d).2 = d := by
  cases a <;> simp [dividendoDeSociaExtranjera]

example : sociaExtranjeraExcluible 1 = false ∧ sociaExtranjeraExcluible 2 = true := by decide

/-- Art. 131: el representante legal informa la nómina de socias extranjeras "en el mes
de febrero del siguiente ejercicio económico al que corresponda dicha información".
Mes del año siguiente (1 = enero). -/
def nominaDeExtranjerasATiempo (mesDelAnioSiguiente : Nat) : Bool := mesDelAnioSiguiente == 2

/-- Art. 131: los registros se conservan "por un plazo de 7 años contados a partir de la
fecha de generación de la información." Años completos. -/
def debeConservarRegistros (aniosDesdeLaGeneracion : Nat) : Bool :=
  decide (aniosDesdeLaGeneracion < 7)

example : debeConservarRegistros 6 = true ∧ debeConservarRegistros 7 = false := by decide

/-! ## Exclusión y acción contra administradores (Art. 118) -/

/-- Art. 118, literal j): el excluido puede apelar "dentro del año siguiente a la fecha en
que la junta general acordó la exclusión. A este plazo de caducidad no estará sujeta
la acción de nulidad que se pretendiera ejercer contra el acuerdo de exclusión." -/
def puedeAccionarElExcluido (esAccionDeNulidad : Bool) (aniosCompletos : Nat) : Bool :=
  esAccionDeNulidad || decide (aniosCompletos < 1)

/-- Art. 118, literal j): inscrita la sentencia de exclusión, "la compañía deberá
instrumentar la correspondiente reducción de capital en el plazo de 90 días". -/
def reduccionPorExclusionATiempo (diasDesdeLaInscripcion : Nat) : Bool :=
  decide (diasDesdeLaInscripcion ≤ 90)

/-- Art. 118, literal k): si la junta se niega a demandar a los administradores, "una
minoría representativa de por lo menos un veinte por ciento del capital social,
podrá recurrir al juez para entablar las acciones indicadas en esta letra". -/
def minoriaPuedeDemandar (juntaSeNego : Bool) (capitalDeLaMinoria capitalSocial : Nat) : Bool :=
  juntaSeNego && alMenos 1 5 capitalDeLaMinoria capitalSocial

example : minoriaPuedeDemandar true 20 100 = true ∧ minoriaPuedeDemandar true 19 100 = false := by
  decide

/-- Quien puede demandar a los administradores puede también pedir la junta. -/
theorem minoria_del_veinte_convoca (a c : Nat) (h : minoriaPuedeDemandar true a c = true) :
    puedePedirConvocatoria a c = true := by
  simp only [minoriaPuedeDemandar, puedePedirConvocatoria, alMenos, Bool.true_and,
    decide_eq_true_eq] at *
  omega

/-! ## Administradores (Arts. 124, 129 y 133) -/

/-- Art. 124: el balance, la cuenta de resultados y la propuesta de reparto se presentan
"en el plazo de sesenta días a contarse de la terminación del respectivo ejercicio
económico". -/
def balanceAnualATiempo (diasDesdeElCierre : Nat) : Bool := decide (diasDesdeElCierre ≤ 60)

/-- Con cierre el 31 de diciembre, sesenta días vencen el 1 de marzo en un año no
bisiesto (31 de enero más 28 de febrero más uno): el balance llega antes que la
junta ordinaria, que puede reunirse hasta el 31 de marzo (día 90). -/
example : 31 + 28 + 1 = 60 ∧ 31 + 28 + 31 = 90 := ⟨rfl, rfl⟩

/-- Art. 129: "Si hubiere más de dos gerentes o administradores, las resoluciones de
éstos se tomarán por mayoría de votos, a no ser que en el contrato social se
establezca obligatoriedad de obrar conjuntamente, en cuyo caso se requerirá
unanimidad para las resoluciones." Con dos que deban obrar de consuno, el Art. 142
remite a la regla de la anónima. Art. 267: "la oposición de uno de ellos impedirá la
consumación de los actos o contratos". Con uno, o con dos que no obran conjuntamente, la
ley no fija regla. -/
def resolucionDeAdministradores (obrarConjuntamente : Bool) (aFavor administradores : Nat) :
    Option Bool :=
  if 2 < administradores then
    some (if obrarConjuntamente then decide (administradores ≤ aFavor)
      else mayoriaAbsoluta aFavor administradores)
  else if administradores = 2 && obrarConjuntamente then some (decide (2 ≤ aFavor))
  else none

example : resolucionDeAdministradores false 2 3 = some true := by decide
example : resolucionDeAdministradores true 2 3 = some false := by decide
example : resolucionDeAdministradores false 1 2 = none := by decide
example : resolucionDeAdministradores true 1 2 = some false := by decide

/-- Art. 133: si presentada la renuncia "no se reúna la junta de socios dentro de 15 días,
el administrador renunciante podrá presentar una constancia de recepción de su
renuncia a cualquier socio". -/
def renunciaBastaConConstancia (diasSinJunta : Nat) : Bool := decide (15 < diasSinJunta)

/-- Art. 133: la remoción se decide "por una mayoría que represente, por lo menos, las dos
terceras partes del capital social concurrente a la sesión." -/
def remocionAprobada (capitalAFavor capitalConcurrente : Nat) : Bool :=
  alMenos 2 3 capitalAFavor capitalConcurrente

/-- Art. 133: si la compañía no corrige la mala administración, "el socio o socios que
representen por lo menos el diez por ciento del capital social podrán, libremente,
solicitar la remoción del administrador o de los gerentes a un juez de lo civil o a
un árbitro, si procede." -/
def puedePedirRemocionJudicial (companiaNoTomoMedidas : Bool) (capital capitalSocial : Nat) :
    Bool :=
  companiaNoTomoMedidas && alMenos 1 10 capital capitalSocial

/-- Art. 133: con administrador único, "Para efectos de la prórroga de funciones del
respectivo administrador, se establecerá un plazo de 30 días bajo apercibimiento de
imponer una multa en caso de retardo." -/
def multaPorNoReemplazar (diasDeProrroga : Nat) : Bool := decide (30 < diasDeProrroga)

/-- Remover pide más que una resolución ordinaria: con 60 a favor y 40 en contra se
resuelve, pero no se remueve. -/
example : resolucionAprobada 60 40 = true ∧ remocionAprobada 60 100 = false := by decide

/-- Toda remoción aprobada tendría también la mayoría ordinaria. -/
theorem remocion_supera_la_mayoria (f c : Nat) (hc : 0 < f + c)
    (h : remocionAprobada f (f + c) = true) : resolucionAprobada f c = true := by
  simp only [remocionAprobada, resolucionAprobada, alMenos, decide_eq_true_eq] at *
  omega

end LeyesEcuador.LeyCompanias
