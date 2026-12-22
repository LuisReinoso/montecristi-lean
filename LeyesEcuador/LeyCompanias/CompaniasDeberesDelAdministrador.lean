import LeyesEcuador.LeyCompanias.CompaniasNulidadYApelacion

/-!
# Administradores de la anónima: contratos con la compañía y conflictos de interés (Ley de Compañías, Arts. 253, 256, 258 a 261.2, 262.1, 262.3, 262.5, 262.6, 262.8, 263, 264, 265, 267, 269, 271.2 y 271.3)

Autor: Daniel Sánchez

Quién puede administrar, por qué responde, qué contratos le están vedados con la compañía y con
qué mayoría los autoriza la junta, los conflictos de interés, la renuncia y la elección de los
directores independientes.

El 75 % de los "accionistas concurrentes" se cuenta por capital presente y habilitado (I-1236).
Los plazos llegan ya contados (I-1227).
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Facultades, requisitos y duración (Arts. 253, 258, 259 y 260) -/

/-- Art. 253: "Se necesitará autorización de la junta general para enajenar o hipotecar los bienes sociales,
salvo el caso en que ello constituya uno de los objetos sociales principales o conste expresamente en los
estatutos." -/
def enajenarRequiereJunta (esObjetoPrincipal constaEnEstatutos : Bool) : Bool :=
  !esObjetoPrincipal && !constaEnEstatutos

/-- Relación comercial o legal de quien aspira a administrar la compañía. -/
inductive AspiranteAAdministrar where
  | banquero
  | arrendatario
  | constructor
  | suministradorDeMateriales
  | sinCapacidadParaElComercio
  | impedidoPorElCodigoDeComercio
  | otro
  deriving Repr, DecidableEq

/-- Art. 258: "No pueden ser administradores de la compañía sus banqueros, arrendatarios, constructores o
suministradores de materiales por cuenta de la misma." Hace falta "la capacidad necesaria para el
ejercicio del comercio". -/
def puedeSerAdministrador : AspiranteAAdministrar → Bool
  | .otro => true
  | _ => false

/-- Art. 260: "si el poder tiene carácter de general con respecto a dichos actos, o para la designación de
factores, será necesaria la autorización del órgano por el cual fue elegido." -/
def poderRequiereAutorizacion (esGeneral esParaDesignarFactores : Bool) : Bool :=
  esGeneral || esParaDesignarFactores

/-- Art. 260: responden solidariamente por perjuicios "en las que medie dolo, mala fe o violación de sus
deberes", y "Estarán exentos de responsabilidad aquellos administradores que no hubieren participado en la
acción de la que surgiere el perjuicio." El suplente responde solo si actuó: "mientras no actúen, estarán
exentos de responsabilidad." -/
def administradorResponde (participo doloMalaFeOViolacion : Bool) : Bool :=
  participo && doloMalaFeOViolacion

example : administradorResponde false true = false := by decide

/-! ## Responsabilidad solidaria (Arts. 256, 264 y 265) -/

/-- De qué responden los administradores según el Art. 256. -/
inductive MateriaDelArt256 where
  | capitalYAportes
  | dividendosDeclarados
  | libros
  | acuerdosDeLaJunta
  | formalidadesDeExistencia
  deriving Repr, DecidableEq

/-- Art. 256: responden "De la existencia real de los dividendos declarados" y de otras cuatro materias. "La
responsabilidad establecida en los cuatro primeros numerales que preceden se limita a los administradores en
sus respectivos períodos." La del quinto numeral no tiene ese límite. -/
def respondeSolidariamente (m : MateriaDelArt256) (ocurrioEnSuPeriodo : Bool) : Bool :=
  match m with
  | .formalidadesDeExistencia => true
  | _ => ocurrioEnSuPeriodo

example : respondeSolidariamente .libros false = false := by decide
example : respondeSolidariamente .formalidadesDeExistencia false = true := by decide

/-- Art. 264: no responden quienes, "estando exentos de culpa, hubieren hecho constar su inconformidad, en el
plazo de diez días a contarse de la fecha en que conocieron de la resolución y dieron noticia inmediata a los
comisarios." -/
def seSalvaPorInconformidad (exentoDeCulpa avisoALosComisarios : Bool) (diasHastaLaConstancia : Nat) :
    Bool :=
  exentoDeCulpa && avisoALosComisarios && decide (diasHastaLaConstancia ≤ 10)

/-- Hechos que extinguen la responsabilidad frente a la compañía. -/
structure HechosArt265 where
  balanceAprobado : Bool := false
  datosNoVeridicos : Bool := false
  reservaDeLaAccion : Bool := false
  cumplioAcuerdoDeLaJunta : Bool := false
  acuerdoNotoriamenteIlegal : Bool := false
  gestionAprobadaRenunciaOTransaccion : Bool := false
  constanciaDeOposicion : Bool := false

/-- Art. 265: "La responsabilidad de los administradores frente a la compañía quedará extinguida" al aprobarse el
balance, salvo que "Se lo hubiere aprobado en virtud de datos no verídicos" o se reserve la acción; al cumplir
acuerdos de la junta, "a menos que tales acuerdos fueren notoriamente ilegales"; al aprobarse la gestión,
renunciar a la acción o transigir; y cuando dejaron "constancia de su oposición conforme a lo indicado en el
artículo anterior." -/
def responsabilidadExtinguida (h : HechosArt265) : Bool :=
  (h.balanceAprobado && !h.datosNoVeridicos && !h.reservaDeLaAccion) ||
    (h.cumplioAcuerdoDeLaJunta && !h.acuerdoNotoriamenteIlegal) ||
    h.gestionAprobadaRenunciaOTransaccion || h.constanciaDeOposicion

example : responsabilidadExtinguida { balanceAprobado := true } = true := by decide
example : responsabilidadExtinguida { balanceAprobado := true, datosNoVeridicos := true } = false := by
  decide

/-! ## Contratos con la compañía (Art. 261) -/

/-- Relación entre dos personas. El número es el grado civil. -/
inductive Parentesco where
  | conyuge
  | convivienteReconocido
  | consanguinidad (grado : Nat)
  | afinidad (grado : Nat)
  | ninguno
  deriving Repr, DecidableEq

/-- Cónyuge, conviviente o pariente hasta el cuarto grado de consanguinidad o segundo de afinidad. -/
def parienteCercano : Parentesco → Bool
  | .conyuge => true
  | .convivienteReconocido => true
  | .consanguinidad g => decide (g ≤ 4)
  | .afinidad g => decide (g ≤ 2)
  | .ninguno => false

/-- La otra parte de un contrato con la compañía. -/
inductive Contraparte where
  | elAdministrador
  | persona (p : Parentesco)
  /-- Porcentaje que tienen en ella el administrador y sus parientes cercanos, juntos, y si alguno
  tiene facultades administrativas decisorias. -/
  | juridica (porcentajeDelGrupo : Nat) (administracionDecisoria : Bool)
  deriving Repr, DecidableEq

/-- Art. 261: hay contratación indirecta si la operación se hace "con el cónyuge, conviviente legalmente reconocido
o cualquier pariente dentro del cuarto grado de consanguinidad o segundo de afinidad", o con una persona jurídica
en la que ellos administran o "de manera individual o conjunta, fueren propietarios del cincuenta y uno por
ciento o más de las participaciones". -/
def contrataConElAdministrador : Contraparte → Bool
  | .elAdministrador => true
  | .persona p => parienteCercano p
  | .juridica pct adm => decide (51 ≤ pct) || adm

example : contrataConElAdministrador (.persona (.consanguinidad 4)) = true := by decide
example : contrataConElAdministrador (.persona (.afinidad 3)) = false := by decide
example : contrataConElAdministrador (.juridica 50 false) = false := by decide

/-- Clases de contrato que distingue el Art. 261. -/
inductive ContratoConLaCompania where
  | nuevaSociedadATituloIndividual
  | mutuoSinInteresesODeposito
  | suscripcionDeAcciones
  | readquisicionDeAcciones
  | gratuitoEnBeneficioDeLaCompania
  | honorariosServiciosOSuministro
  | compraDeProductosDeLaCompania
  | enajenacionGravamenOCompraDeBienes
  | aporteParaFuturaCapitalizacion
  | otro
  deriving Repr, DecidableEq

/-- Art. 261, literales h) e i): la aprobación "requerirá el voto favorable del 75% de los accionistas concurrentes a la
reunión habilitados para votar", y "los accionistas que no tuvieren prohibición de votar constituirán el cien por
ciento del capital habilitado para tomar la decisión." Se cuenta por capital (I-1236). -/
def autorizadaPorLaJunta (capitalAFavor capitalHabilitadoPresente : Nat) : Bool :=
  decide (0 < capitalHabilitadoPresente) && alMenos 3 4 capitalAFavor capitalHabilitadoPresente

/-- Art. 261: se exceptúan "Las entregas de dinero hechas por los administradores a favor de las sociedades anónimas
que administren, a título de mutuo sin intereses o de simple depósito", la suscripción de acciones, los contratos
gratuitos en favor de la compañía y otros; los honorarios, servicios y compras de productos valen "siempre que se
pacten en condiciones normales de mercado y sin beneficios especiales para el administrador". Los demás contratos
piden la autorización de la junta. -/
def contratoPermitido (parte : Contraparte) (c : ContratoConLaCompania)
    (condicionesDeMercadoSinBeneficio autorizado : Bool) : Bool :=
  !contrataConElAdministrador parte ||
    match c with
    | .nuevaSociedadATituloIndividual | .mutuoSinInteresesODeposito | .suscripcionDeAcciones
    | .readquisicionDeAcciones | .gratuitoEnBeneficioDeLaCompania => true
    | .honorariosServiciosOSuministro | .compraDeProductosDeLaCompania =>
        condicionesDeMercadoSinBeneficio || autorizado
    | _ => autorizado

/-- Vender un inmueble a la hija del administrador pide el 75 % de los demás accionistas. -/
example : contratoPermitido (.persona (.consanguinidad 1)) .enajenacionGravamenOCompraDeBienes true
    (autorizadaPorLaJunta 74 100) = false := by decide
example : contratoPermitido (.persona (.consanguinidad 1)) .enajenacionGravamenOCompraDeBienes true
    (autorizadaPorLaJunta 75 100) = true := by decide

/-- Art. 261, literal h): la aprobación no hace falta para operaciones "celebradas en ejecución del objeto social de la
compañía, siempre y cuando hubieren sido efectuadas en condiciones normales de mercado", para las "que reporten
ventajas o beneficios a la compañía", ni para las hechas con subsidiarias "íntegramente de su propiedad" en las que
ninguna otra parte vinculada tenga intereses. -/
def exentaDeAprobacion (objetoSocialEnMercado ventajosaParaLaCompania subsidiariaIntegra : Bool) : Bool :=
  objetoSocialEnMercado || ventajosaParaLaCompania || subsidiariaIntegra

/-- La venta al administrador es válida si la junta la autoriza o si está exenta. La misma regla rige cuando el
favorecido es un accionista. -/
def enajenacionAParteVinculadaValida (capitalAFavor capitalHabilitadoPresente : Nat) (exenta : Bool) : Bool :=
  contratoPermitido .elAdministrador .enajenacionGravamenOCompraDeBienes false
    (autorizadaPorLaJunta capitalAFavor capitalHabilitadoPresente || exenta)

example : enajenacionAParteVinculadaValida 0 100 (exentaDeAprobacion true false false) = true := by decide
example : enajenacionAParteVinculadaValida 74 100 (exentaDeAprobacion false false false) = false := by decide

/-- Lo que autoriza el 75 % tendría también la mayoría ordinaria. -/
theorem autorizacion_supera_la_mayoria (f c : Nat) (h : autorizadaPorLaJunta f (f + c) = true) :
    resolucionAprobada f c = true := by
  simp only [autorizadaPorLaJunta, resolucionAprobada, alMenos, Bool.and_eq_true,
    decide_eq_true_eq] at *
  omega

/-! ## Activos de las compañías en bolsa (Arts. 261.1 y 261.2) -/

/-- Art. 261.1: "la enajenación o gravamen del 10% o más de los activos sociales de las compañías que cotizan sus
acciones en bolsa en favor de los administradores o accionistas o sus partes vinculadas" pide un perito externo. -/
def requierePeritoExterno (cotizaEnBolsa conParteVinculada : Bool) (monto activos : Nat) : Bool :=
  cotizaEnBolsa && conParteVinculada && alMenos 1 10 monto activos

/-- Art. 261.1: el informe del perito se pone en conocimiento de los accionistas "por lo menos quince días antes de la
fecha de reunión de la junta general que deba conocerlo." -/
def informeDelPeritoATiempo (diasAntesDeLaJunta : Nat) : Bool := decide (15 ≤ diasAntesDeLaJunta)

example : requierePeritoExterno true true 10 100 = true ∧ requierePeritoExterno true true 9 100 = false := by
  decide

/-- Art. 261.2: "La acción rescisoria de dichas operaciones prescribirá en cuatro años a partir de su aprobación." -/
def accionRescisoriaPrescrita (aniosDesdeLaAprobacion : Nat) : Bool := decide (4 ≤ aniosDesdeLaAprobacion)

/-! ## Secreto y competencia (Arts. 262.1 y 262.3) -/

/-- Art. 262.1, literal b): guardar secreto "incluso cuando haya cesado en él y hasta por un año contado a partir de su
desvinculación, salvo en los casos en que la ley lo permita o requiera." `none`: sigue en el cargo. -/
def debeGuardarSecreto (aniosDesdeQueCeso : Option Nat) (laLeyLoPermite : Bool) : Bool :=
  !laLeyLoPermite && match aniosDesdeQueCeso with
    | none => true
    | some a => decide (a < 1)

example : debeGuardarSecreto (some 0) false = true ∧ debeGuardarSecreto (some 1) false = false := by decide

/-- Art. 262.3: la dispensa de no competir se da "con el voto favorable del 75% de los accionistas concurrentes a la
reunión que carezcan de un interés directo o indirecto en el negocio respectivo", y solo si "no quepa esperar daño
para la sociedad o el que se esperare sea compensado por los beneficios que prevén obtenerse de la dispensa." -/
def dispensaDeNoCompetir (danioEsperado beneficioEsperado capitalAFavor capitalHabilitadoPresente : Nat) :
    Bool :=
  decide (danioEsperado ≤ beneficioEsperado) && autorizadaPorLaJunta capitalAFavor capitalHabilitadoPresente

/-- Art. 262.3: "Quedarán excluidas del deber de no competencia las oportunidades de negocio que previamente hubieren
sido rechazadas por la compañía, siempre que ello no hubiere sido decidido por el administrador que tome la
oportunidad". -/
def puedeTomarLaOportunidad (rechazadaPorLaCompania laRechazoElMismo dispensado : Bool) : Bool :=
  (rechazadaPorLaCompania && !laRechazoElMismo) || dispensado

example : dispensaDeNoCompetir 10 5 100 100 = false := by decide
example : puedeTomarLaOportunidad true true false = false := by decide

/-! ## Conflicto de interés (Arts. 262.5, 262.6 y 262.8) -/

/-- Accionista en la junta que trata un conflicto de interés. -/
structure VotoConInteres where
  capital : Nat
  /-- Es el administrador, está relacionado con él o tiene otro interés en la operación. -/
  interesado : Bool
  aFavor : Bool

/-- Art. 262.5: la autorización se da "mediante acuerdo expreso y separado de la junta general de accionistas, con el voto
favorable del 75% de los accionistas concurrentes a la reunión habilitados para votar." No cuentan los votos del
administrador ni de "los accionistas directa o indirectamente relacionados con el administrador." Art. 262.6: "Para
efectos de calcular esta mayoría, deberán restarse los votos correspondientes a los accionistas que tengan algún
interés en el acto u operación diferente a aquel que deriva de su calidad de socio". -/
def conflictoAutorizado (votos : List VotoConInteres) : Bool :=
  let libres := votos.filter (!·.interesado)
  autorizadaPorLaJunta ((libres.filter (·.aFavor)).map (·.capital)).sum (libres.map (·.capital)).sum

/-- El 90 % del capital interesado no autoriza su propio negocio. -/
example : conflictoAutorizado [⟨90, true, true⟩, ⟨10, false, false⟩] = false := by decide
example : conflictoAutorizado [⟨90, true, false⟩, ⟨9, false, true⟩, ⟨1, false, false⟩] = true := by decide

/-- Si todos los presentes tienen interés, no hay quien autorice. -/
theorem todos_interesados_no_autorizan (v : List VotoConInteres)
    (h : ∀ x ∈ v, x.interesado = true) : conflictoAutorizado v = false := by
  have hf : v.filter (fun x => !x.interesado) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [h x hx]
  simp [conflictoAutorizado, hf, autorizadaPorLaJunta]

/-- Art. 262.6: "El administrador quedará exento de responsabilidad si obtiene la autorización de la junta general con los
votos del 75% del capital concurrente, siempre que el acto o contrato hubiere sido realizado en condiciones normales
de mercado". -/
def exentoPorAutorizacion (votos : List VotoConInteres) (condicionesDeMercado : Bool) : Bool :=
  conflictoAutorizado votos && condicionesDeMercado

/-- Operación entre dos sociedades de un grupo empresarial inscrito. -/
structure OperacionDeGrupo where
  giroOrdinario : Bool
  onerosa : Bool
  /-- Después de la operación: lo que cada una debe a la otra y su pasivo total. -/
  deudaDeAConB : Nat
  pasivoDeA : Nat
  deudaDeBConA : Nat
  pasivoDeB : Nat
  arriesgaElPagoCorriente : Bool

/-- Art. 262.8: hay desequilibrio financiero cuando "luego de efectuada la operación, la mayoría del pasivo de una de las
entidades esté conformado por obligaciones con la otra entidad que participa en la operación". -/
def desequilibrioFinanciero (o : OperacionDeGrupo) : Bool :=
  mayoriaAbsoluta o.deudaDeAConB o.pasivoDeA || mayoriaAbsoluta o.deudaDeBConA o.pasivoDeB

/-- Art. 262.8: valen sin autorización si están "dentro del giro ordinario de los negocios de la sociedad", son onerosas,
no hay desequilibrio y "no pongan en riesgo la capacidad de la sociedad para cumplir de manera oportuna con el pago
corriente de sus obligaciones." -/
def operacionDeGrupoLibre (o : OperacionDeGrupo) : Bool :=
  o.giroOrdinario && o.onerosa && !desequilibrioFinanciero o && !o.arriesgaElPagoCorriente

example : operacionDeGrupoLibre ⟨true, true, 50, 100, 0, 100, false⟩ = true := by decide
example : operacionDeGrupoLibre ⟨true, true, 51, 100, 0, 100, false⟩ = false := by decide

/-! ## Obligaciones y entrega del cargo (Art. 263) -/

/-- Art. 263, numeral 7: si los administradores salientes se niegan a entregar los libros "o retardaren dicha entrega por
más de cinco días, desde que fueron notificados por escrito por el nuevo administrador o liquidador", el
Superintendente puede multarlos con "hasta doce salarios básicos unificados del trabajador en general". -/
def multaPorNoEntregarLosLibros (seNego causaJustificada : Bool) (diasDesdeLaNotificacion : Nat) : Bool :=
  !causaJustificada && (seNego || decide (5 < diasDesdeLaNotificacion))

example : multaPorNoEntregarLosLibros false false 5 = false := by decide
example : multaPorNoEntregarLosLibros false false 6 = true := by decide

/-- Art. 263, numeral 8: la nómina de accionistas extranjeras se presenta "en el mes de febrero del siguiente ejercicio
económico al que corresponda dicha información", y la compañía debe "suspender la distribución de dividendos,
beneficios, utilidades, rendimientos o similares de los derechos representativos de capital, únicamente respecto de
la accionista remisa." Son las reglas del Art. 131 para la limitada. -/
def nominaDeLaAnonima (mes : Nat) (accionistaAlDia : Bool) (dividendo : Nat) : Bool × (Nat × Nat) :=
  (nominaDeExtranjerasATiempo mes, dividendoDeSociaExtranjera accionistaAlDia dividendo)

example : nominaDeLaAnonima 2 false (usd 100) = (true, (0, usd 100)) := by decide

/-! ## Administradores conjuntos (Art. 267) -/

/-- Art. 267: con dos administradores, "la oposición de uno de ellos impedirá la consumación de los actos o contratos
proyectados por el otro. Si los administradores conjuntos fueren tres o más, deberán obrar de acuerdo con el voto de
la mayoría". -/
def administradoresConjuntosDeciden (aFavor administradores : Nat) : Bool :=
  if administradores ≤ 2 then decide (administradores ≤ aFavor) else mayoriaAbsoluta aFavor administradores

/-- Las dos reglas son la misma: con dos administradores, la mayoría es la unanimidad. -/
theorem dos_conjuntos_es_mayoria (f : Nat) :
    administradoresConjuntosDeciden f 2 = mayoriaAbsoluta f 2 := by
  simp only [administradoresConjuntosDeciden, mayoriaAbsoluta]
  exact decide_eq_decide.mpr (by omega)

example : administradoresConjuntosDeciden 2 4 = false ∧ administradoresConjuntosDeciden 3 4 = true := by
  decide

/-! ## Renuncia y reemplazo (Arts. 259 y 269) -/

/-- Art. 269: si "dentro de los quince días siguientes a la entrega de la renuncia, la junta general de accionistas o el
órgano que correspondiere no se instalaren para conocerla", basta una constancia de recepción. Es el plazo del Art.
133 para la limitada. -/
def renunciaBastaConConstanciaEnAnonima (diasSinJunta : Nat) : Bool := renunciaBastaConConstancia diasSinJunta

/-- Art. 269: "La renuncia surtirá efectos a partir de la fecha de su inscripción, siempre que existan otros
administradores." El único sigue "hasta ser legalmente reemplazado, a menos que hubieren transcurrido treinta días
desde aquel en que se efectuó la inscripción de su renuncia en el Registro Mercantil." -/
def renuncianteSigueEnElCargo (hayOtros reemplazado : Bool) (diasDesdeLaInscripcion : Nat) : Bool :=
  !hayOtros && !reemplazado && decide (diasDesdeLaInscripcion < 30)

example : renuncianteSigueEnElCargo false false 29 = true := by decide
example : renuncianteSigueEnElCargo false false 30 = false := by decide

/-- Art. 259: "El administrador continuará en el desempeño de sus funciones, aún cuando hubiere concluido el plazo para el
que fue designado, mientras el sucesor tome posesión de su cargo." El vencimiento del plazo no tiene el límite de
treinta días que tiene la renuncia. -/
def vencidoSigueEnElCargo (sucesorPosesionado : Bool) : Bool := !sucesorPosesionado

/-- Art. 269: el reemplazo del administrador único "no podrá tardar por más de 30 días desde que se acordó la referida
separación, remoción o reemplazo", y la tardanza se sanciona con "una multa de hasta tres salarios básicos unificados
por cada mes de retardo." Tope en centavos; meses completos de retardo. -/
def topePorRetardoDelReemplazo (mesesDeRetardo sbu : Nat) : Nat := 3 * sbu * mesesDeRetardo

example : topePorRetardoDelReemplazo 2 (usd 482) = usd 2892 := by decide

/-! ## Directores independientes (Arts. 271.2 y 271.3) -/

/-- Art. 271.2: con doble votación, además de la resolución de la junta "se requerirá una aprobación de la mayoría de la
minoría de los accionistas"; en segunda convocatoria, "una aprobación de la minoría de los accionistas que represente
el 15% de los accionistas minoritarios presentes o representados". Los votos de la minoría se cuentan por capital
(I-1237). -/
def directorIndependienteElegido (c : Convocatoria) (juntaAprueba : Bool)
    (minoriaAFavor minoriaPresente : Nat) : Bool :=
  juntaAprueba && match c with
    | .primera => mayoriaAbsoluta minoriaAFavor minoriaPresente
    | _ => decide (0 < minoriaAFavor) && alMenos 3 20 minoriaAFavor minoriaPresente

example : directorIndependienteElegido .primera true 50 100 = false := by decide
example : directorIndependienteElegido .segunda true 15 100 = true := by decide
/-- La junta sola no elige: hace falta la minoría en las dos convocatorias. -/
example : directorIndependienteElegido .segunda true 0 100 = false := by decide

/-- Lo que la minoría aprueba en primera lo aprobaría también en segunda. -/
theorem segunda_no_es_mas_exigente (j : Bool) (f p : Nat)
    (h : directorIndependienteElegido .primera j f p = true) :
    directorIndependienteElegido .segunda j f p = true := by
  simp only [directorIndependienteElegido, mayoriaAbsoluta, alMenos, Bool.and_eq_true,
    decide_eq_true_eq] at *
  exact ⟨h.1, by omega, by omega⟩

/-- Art. 271.3: el informe anual detalla la participación de los directores en otras compañías, "siempre y cuando
representen el 5% o más del capital social de las mismas". Solo en las que cotizan en bolsa y tienen directorio. -/
def participacionSeInforma (cotizaConDirectorio : Bool) (participacion capital : Nat) : Bool :=
  cotizaConDirectorio && alMenos 1 20 participacion capital

example : participacionSeInforma true 5 100 = true ∧ participacionSeInforma true 4 100 = false := by decide

end LeyesEcuador.LeyCompanias
