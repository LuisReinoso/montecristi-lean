import LeyesEcuador.CodigoTributario.PlazosTributarios

/-!
# Responsables, exenciones, pago, compensación y transacción (Código Tributario, Arts. 27, 30, 30.3, 30.5, 30.7, 33, 34, 36, 41, 43, 51, 52, 56.3, 56.8, 56.10, 56.15 y 60)

Autor: Daniel Sánchez

Hasta dónde responden quien representa a otro (Arts. 27 y 30.7, I-421) y el agente de
retención (Art. 30, I-413); a qué contratos y hechos alcanza un cambio de norma o
de criterio (Arts. 30.3 y 30.5); qué tributos alcanza una exención y hasta cuándo
dura (Arts. 33, 34 y 36); cuándo se paga y a qué valor se reciben los títulos
(Arts. 41 y 43, I-414); qué créditos se compensan con la deuda tributaria
(Arts. 51 y 52); y quién puede transigir y con qué efectos (Arts. 56.3 a
56.15). Lo que en la compensación o en la transacción es valoración de la
autoridad entra como dato.
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Arts. 27 y 30.7: responsables por representación -/

/-- Art. 27: "La responsabilidad establecida en este artículo se limita al
valor de los bienes administrados y al de las rentas que se hayan producido
durante su gestión."

Monto por el que responde el representante. -/
def responsabilidadPorRepresentacion (deuda bienesAdministrados rentas : Nat) : Nat :=
  min deuda (bienesAdministrados + rentas)

theorem representante_no_responde_de_mas (d b r : Nat) :
    responsabilidadPorRepresentacion d b r ≤ b + r := Nat.min_le_right _ _

/-- Quien administró bienes por US$ 10.000 que rindieron US$ 1.000 responde por
US$ 11.000 de una deuda de US$ 15.000. -/
example : responsabilidadPorRepresentacion (usd 15000) (usd 10000) (usd 1000) = usd 11000 := by
  decide

/-- Art. 30.7: "El representante legal de una persona jurídica no será
responsable solidario de las obligaciones que se deriven de su gestión, en el
ámbito tributario, salvo dolo o culpa grave."

Monto por el que responde un representante: el de una persona jurídica, solo si
hubo dolo o culpa grave; los demás del Art. 27, siempre (I-421). -/
def responsabilidadDelRepresentante (dePersonaJuridica doloOCulpaGrave : Bool)
    (deuda bienesAdministrados rentas : Nat) : Nat :=
  if dePersonaJuridica && !doloOCulpaGrave then 0
  else responsabilidadPorRepresentacion deuda bienesAdministrados rentas

/-- Un gerente sin dolo ni culpa grave no responde por la deuda de la
compañía. -/
theorem gerente_diligente_no_responde (d b r : Nat) :
    responsabilidadDelRepresentante true false d b r = 0 := rfl

/-- El tutor responde aunque no haya dolo. -/
example : responsabilidadDelRepresentante false false 500 300 100 = 400 := by decide

/-! ## Art. 30: agentes de retención y percepción -/

/-- Lo que puede cobrar el sujeto activo a cada uno. -/
structure ObligadosPorRetencion where
  /-- Al agente de retención o percepción. -/
  alAgente : Nat
  /-- Al contribuyente. -/
  alContribuyente : Nat
  deriving Repr, DecidableEq

/-- Art. 30: "son los únicos obligados ante éste en la medida en que se haya
verificado la retención o percepción de los tributos; y es solidaria con el
contribuyente frente al mismo sujeto activo, cuando no se haya efectuado total
o parcialmente la retención o percepción."

Con una retención parcial, lo retenido se cobra solo al agente y lo no
retenido a cualquiera de los dos (I-413). `debido` es lo que debía retenerse. -/
def obligadosPorRetencion (debido retenido : Nat) : ObligadosPorRetencion :=
  ⟨debido, debido - retenido⟩

/-- Si se retuvo todo, al contribuyente no se le puede cobrar nada. -/
theorem retencion_total_libera (d : Nat) : (obligadosPorRetencion d d).alContribuyente = 0 := by
  simp [obligadosPorRetencion]

/-- El agente responde siempre por el total: solo o con el contribuyente. -/
theorem agente_siempre_obligado (d r : Nat) : (obligadosPorRetencion d r).alAgente = d := rfl

/-! ## Art. 30.3: contratos con forma jurídica aceptada -/

/-- Art. 30.3: "el cumplimiento de uno o varios los criterios previstos en este
artículo, la Autoridad Tributaria aplicará el tratamiento tributario
correspondiente a la forma jurídica adoptada por las partes, durante el plazo de
vigencia del respectivo acto o contrato".

Basta uno de los tres criterios: modalidad usual del sector, resultado neutro
para la recaudación o precedente jurisprudencial obligatorio. -/
def seRespetaLaForma (modalidadUsual resultadoNeutro precedenteObligatorio : Bool) : Bool :=
  modalidadUsual || resultadoNeutro || precedenteObligatorio

/-- Art. 30.3: "Las modificaciones normativas únicamente aplicarán para contratos
celebrados a partir de la entrada en vigor de la modificación." -/
def modificacionAlcanzaAlContrato (vigencia celebracion : Fecha) : Bool :=
  vigencia.noDespues celebracion

example : modificacionAlcanzaAlContrato ⟨2026, 1, 1⟩ ⟨2025, 12, 31⟩ = false := by decide

/-! ## Art. 30.5: revocatoria de una consulta absuelta -/

/-- Art. 30.5: "los efectos del nuevo pronunciamiento serán aplicados por la
Autoridad Tributaria exclusivamente a los actos y hechos efectuados con
posterioridad a la revocatoria." -/
def rigeElNuevoCriterio (revocatoria hecho : Fecha) : Bool := !(hecho.noDespues revocatoria)

/-- Un hecho del mismo día de la revocatoria sigue bajo el criterio anterior. -/
theorem criterio_anterior_el_mismo_dia (f : Fecha) : rigeElNuevoCriterio f f = false := by
  simp [rigeElNuevoCriterio, Fecha.noDespues]

/-! ## Arts. 33, 34 y 36: alcance de las exenciones -/

/-- Art. 33: "La exención sólo comprenderá los tributos que estuvieren vigentes
a la fecha de la expedición de la ley."

Art. 33: "no se extenderá a los tributos que se instituyan con posterioridad a
ella, salvo disposición expresa en contrario." -/
def exencionComprende (leyDeExencion vigenciaDelTributo : Fecha) (disposicionExpresa : Bool) :
    Bool :=
  vigenciaDelTributo.noDespues leyDeExencion || disposicionExpresa

example : exencionComprende ⟨2024, 1, 10⟩ ⟨2026, 1, 1⟩ false = false := by decide

example : exencionComprende ⟨2024, 1, 10⟩ ⟨2007, 12, 29⟩ false = true := by decide

/-- Art. 34: "podrá ser modificada o derogada por ley posterior. Sin embargo, la
concedida por determinado plazo, subsistirá hasta su expiración."

La exención rige el día `hoy`, si una ley posterior la derogó desde el día
`derogatoria`. `expiracion` es el último día del plazo, si se concedió con
plazo. -/
def exencionVigente (expiracion derogatoria : Option Fecha) (hoy : Fecha) : Bool :=
  match expiracion, derogatoria with
  | some e, _ => hoy.noDespues e
  | none, some d => !(d.noDespues hoy)
  | none, none => true

/-- La derogatoria no toca una exención concedida con plazo. -/
theorem plazo_resiste_derogatoria (e d h : Fecha) :
    exencionVigente (some e) (some d) h = exencionVigente (some e) none h := rfl

/-- Art. 36: "la obligación tributaria se causará únicamente en proporción a la
parte o partes que no gozan de exención."

`parteNoExenta` de `partes` iguales no goza de exención. -/
def tributoConParteExenta (tributo parteNoExenta partes : Nat) : Nat :=
  tributo * parteNoExenta / partes

/-- Entre un exento y un no exento por mitades se causa la mitad. -/
example : tributoConParteExenta (usd 1000) 1 2 = usd 500 := by decide

/-- Si nadie goza de exención se causa todo el tributo. -/
theorem sin_exentos_tributo_completo (t n : Nat) (h : 0 < n) :
    tributoConParteExenta t n n = t := by
  simp only [tributoConParteExenta]
  exact Nat.mul_div_cancel t h

/-! ## Arts. 41 y 43: cuándo y cómo se paga -/

/-- Art. 41: "deberá satisfacerse en el tiempo que señale la ley tributaria
respectiva o su reglamento, y a falta de tal señalamiento, en la fecha en que
hubiere nacido la obligación."

Art. 41: "Podrá también cumplirse en las fechas que se fijen en los convenios
de pago que se celebren de acuerdo con la ley." -/
def fechaDePago (convenio fechaLegal : Option Fecha) (nacimiento : Fecha) : Fecha :=
  match convenio, fechaLegal with
  | some c, _ => c
  | none, some f => f
  | none, none => nacimiento

example : fechaDePago none none ⟨2026, 5, 4⟩ = ⟨2026, 5, 4⟩ := by decide

/-- Medios de pago con efecto distinto en el tiempo (Art. 43). -/
inductive MedioDePago where
  | efectivo
  | chequeCertificado
  | chequeNoCertificado
  deriving Repr, DecidableEq

/-- Art. 43: "Cuando el pago se efectúe mediante cheque no certificado, la
obligación tributaria se extinguirá únicamente al hacerse efectivo." `cobro` es
la fecha en que el cheque se hizo efectivo, si ocurrió. -/
def fechaDeExtincion (medio : MedioDePago) (entrega : Fecha) (cobro : Option Fecha) :
    Option Fecha :=
  match medio with
  | .chequeNoCertificado => cobro
  | .efectivo | .chequeCertificado => some entrega

/-- Un cheque no certificado que nunca se cobra no extingue nada. -/
theorem cheque_sin_fondos_no_extingue (e : Fecha) :
    fechaDeExtincion .chequeNoCertificado e none = none := rfl

/-- Art. 43: "los títulos valores de que trata esta norma se recibirán al valor
de su adquisición en las bolsas de valores más tres puntos porcentuales."

`precio` es el precio de adquisición en centésimas de punto porcentual del
valor nominal (85 % se escribe 8500); los tres puntos se suman a ese precio
(I-414). -/
def valorDelTituloEnPago (nominal precio : Nat) : Nat := nominal * (precio + 300) / 10000

/-- Un título de US$ 10.000 comprado al 85 % paga US$ 8.800 de tributo. -/
example : valorDelTituloEnPago (usd 10000) 8500 = usd 8800 := by decide

/-- Nunca se recibe por menos de lo que costó. -/
theorem titulo_no_pierde (n p : Nat) : n * p / 10000 ≤ valorDelTituloEnPago n p := by
  simp only [valorDelTituloEnPago]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

/-! ## Arts. 51 y 52: compensación -/

/-- Crédito que el contribuyente quiere compensar. -/
inductive CreditoCompensable where
  /-- Tributos pagados en exceso o indebidamente (Art. 51). -/
  | tributario (liquido reconocido mismoOrganismo : Bool)
  /-- Crédito por título distinto del tributario (Art. 52). -/
  | noTributario (mismoSujetoActivo reconocido : Bool)
  /-- Título de la deuda pública externa (Art. 52). -/
  | deudaPublicaExterna
  deriving Repr, DecidableEq

/-- Art. 51: "siempre que dichos créditos no se hallen prescritos y los tributos
respectivos sean administrados por el mismo organismo."

Art. 52: "se compensarán de igual manera con créditos, que no se hallen
prescritos, de un contribuyente contra el mismo sujeto activo".

Art. 52: "No se admitirá la compensación de créditos con el producto de
tributos recaudados por personas naturales o jurídicas, que actúen como agentes
de retención o de percepción." -/
def compensable (credito : CreditoCompensable) (prescrito deudaDeAgenteDeRetencion : Bool) :
    Bool :=
  !prescrito && !deudaDeAgenteDeRetencion &&
    match credito with
    | .tributario liquido reconocido mismoOrganismo => liquido && reconocido && mismoOrganismo
    | .noTributario mismoSujetoActivo reconocido => mismoSujetoActivo && reconocido
    | .deudaPublicaExterna => false

/-- Lo retenido a terceros no se compensa con ningún crédito. -/
theorem retenido_no_se_compensa (c : CreditoCompensable) (p : Bool) :
    compensable c p true = false := by
  cases p <;> rfl

/-- Un crédito prescrito no se compensa. -/
theorem prescrito_no_se_compensa (c : CreditoCompensable) (a : Bool) :
    compensable c true a = false := rfl

/-- Art. 51: "Las deudas tributarias se compensarán total o parcialmente". Lo
que queda de deuda después de compensar. -/
def deudaTrasCompensar (deuda credito : Nat) : Nat := deuda - credito

example : deudaTrasCompensar (usd 500) (usd 200) = usd 300 := by decide

/-! ## Arts. 56.3, 56.8, 56.10 y 56.15: transacción -/

/-- Art. 56.3: "siempre y cuando hubieren presentado las declaraciones
respectivas y realizado algún pago".

Art. 56.3: "los sujetos pasivos que no hubieren presentado las declaraciones de
impuestos, hasta la fecha en que se notifique la orden de determinación, no
podrán extinguir las obligaciones determinadas por el sujeto activo por
transacción." -/
def puedeTransigir (declaracion ordenDeDeterminacion : Option Fecha) (hizoAlgunPago : Bool) :
    Bool :=
  hizoAlgunPago &&
    match declaracion, ordenDeDeterminacion with
    | none, _ => false
    | some _, none => true
    | some d, some o => d.noDespues o

/-- Declarar después de notificada la orden de determinación ya no permite
transigir. -/
example : puedeTransigir (some ⟨2026, 6, 2⟩) (some ⟨2026, 6, 1⟩) true = false := by decide

example : puedeTransigir (some ⟨2026, 6, 1⟩) (some ⟨2026, 6, 1⟩) true = true := by decide

/-- Art. 56.8: "valdrá y surtirá efectos si y sólo si se instrumenta en un acta
de mediación suscrita por un mediador calificado". -/
def transaccionExtraprocesalValida (enActaDeMediacion mediadorCalificado : Bool) : Bool :=
  enActaDeMediacion && mediadorCalificado

/-- Con qué se inicia la coactiva si se incumple el acta (Art. 56.10). -/
inductive TituloTrasIncumplir where
  | tituloDeCreditoNuevo
  | laPropiaActa
  deriving Repr, DecidableEq

/-- Art. 56.10: "en caso de que la transacción fuese parcial, se emitirá el
respectivo título de crédito".

Art. 56.10: "Si el acta transaccional se refiere a la totalidad de las
obligaciones, la misma constituirá título de crédito suficiente." -/
def tituloTrasIncumplir (transaccionTotal : Bool) : TituloTrasIncumplir :=
  if transaccionTotal then .laPropiaActa else .tituloDeCreditoNuevo

example : tituloTrasIncumplir false = .tituloDeCreditoNuevo := by decide

/-- Art. 56.15: "Las Actas Transaccionales podrán ser ejecutadas desde el día
siguiente a su suscripción". -/
def actaEjecutable (suscripcion hoy : Fecha) : Bool := (diaSiguiente suscripcion).noDespues hoy

example : actaEjecutable ⟨2026, 12, 31⟩ ⟨2026, 12, 31⟩ = false := by decide

example : actaEjecutable ⟨2026, 12, 31⟩ ⟨2027, 1, 1⟩ = true := by decide

/-! ## Art. 60: domicilio de los extranjeros -/

/-- Lugar que se tiene por domicilio tributario del extranjero. -/
inductive DomicilioDelExtranjero where
  | dondeEjerceOPercibe
  | capitalDeLaRepublica
  deriving Repr, DecidableEq

/-- Art. 60: "se considerarán domiciliados en el Ecuador los extranjeros que,
aunque residan en el exterior, aparezcan percibiendo en el Ecuador cualquier
clase de remuneración".

Art. 60: "si no fuere posible precisar de este modo el domicilio, se tendrá como
tal la capital de la República."

`none` si no percibe remuneración ni ejerce funciones en el país. -/
def domicilioDelExtranjero (percibeOEjerceEnElPais lugarPreciso : Bool) :
    Option DomicilioDelExtranjero :=
  if !percibeOEjerceEnElPais then none
  else if lugarPreciso then some .dondeEjerceOPercibe
  else some .capitalDeLaRepublica

example : domicilioDelExtranjero true false = some .capitalDeLaRepublica := by decide

end LeyesEcuador.CodigoTributario
