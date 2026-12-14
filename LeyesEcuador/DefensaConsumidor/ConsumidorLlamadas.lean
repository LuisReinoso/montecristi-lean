import LeyesEcuador.Basico

/-!
# Llamadas comerciales y de cobranza (Ley Orgánica de Defensa del Consumidor, Arts. 6.1, 7, 49 y 55)

Autor: Daniel Sánchez

Las reglas que agregó en 2022 la ley para evitar cobros indebidos y servicios
no solicitados: la oposición a recibir llamadas comerciales (Art. 6.1), la
infracción de insistir tras el rechazo (Art. 7, numeral 5), los límites de la
cobranza (Art. 49) y los de las ofertas no solicitadas (Art. 55, numeral 9).

La hora se cuenta en minutos desde la medianoche; las 7h00 y las 20h00 están
dentro del horario permitido. Qué días son feriados llega como dato (I-1312).
-/

namespace LeyesEcuador.DefensaConsumidor

/-- El tipo de día. -/
inductive TipoDeDia where
  | lunesAViernes
  | finDeSemana
  | feriado
  deriving DecidableEq, Repr

/-- Minutos desde la medianoche de una hora en punto. -/
def hora (h : Nat) : Nat := h * 60

/-! ## Arts. 6.1 y 7: oposición a la comunicación comercial -/

/-- Art. 6.1: "El proveedor en llamadas telefónicas comerciales permitirá al
consumidor dejar constancia de su oposición a seguir recibiendo propuestas
comerciales de dicho proveedor." Art. 7, numeral 5: comete infracción el
proveedor que llegue a "Proporcionar información o comunicación comercial vía
telefónica, mediante mensajes o correo electrónico luego de haber sido
rechazada previamente por el cliente." -/
def infraccionPorComunicacionRechazada (rechazadaPreviamente envia : Bool) : Bool :=
  rechazadaPreviamente && envia

/-! ## Art. 49: cobranza -/

/-- Por qué medio se cobra. -/
inductive Mecanismo where
  | llamada
  | mensaje
  | correoElectronico
  deriving DecidableEq, Repr

/-- A quién se dirige el cobro. -/
inductive Destinatario where
  | deudor
  | codeudor
  | garante
  | tercero
  deriving DecidableEq, Repr

/-- Un contacto de cobranza. -/
structure ContactoDeCobranza where
  mecanismo : Mecanismo
  dia : TipoDeDia
  minutoDelDia : Nat
  /-- Contactos anteriores el mismo día por el mismo mecanismo. -/
  contactosPreviosHoy : Nat
  numeroIdentificable : Bool
  destinatario : Destinatario
  deriving DecidableEq, Repr

/-- Art. 49: las empresas de cobranza "no podrán hacerlo más de una vez al
día, mediante el mismo mecanismo, ni en un horario previo a las 7h00 o
posterior a las 20h00, ni en fines de semana o feriados, ni desde un número
de teléfono no identificable." Es hostigamiento, literal b): "La
comunicación con objeto de cobro a personas distintas al deudor, codeudor o
garantes." -/
def cobranzaPermitida (c : ContactoDeCobranza) : Bool :=
  c.contactosPreviosHoy == 0 && decide (hora 7 ≤ c.minutoDelDia) &&
    decide (c.minutoDelDia ≤ hora 20) && c.dia == .lunesAViernes && c.numeroIdentificable &&
    c.destinatario != .tercero

/-- Un segundo mensaje el mismo día no está permitido; una llamada después
de un mensaje sí. -/
example : cobranzaPermitida ⟨.mensaje, .lunesAViernes, hora 10, 1, true, .deudor⟩ = false := by
  decide

example : cobranzaPermitida ⟨.llamada, .lunesAViernes, hora 10, 0, true, .deudor⟩ = true := by
  decide

/-- Nunca se cobra un sábado, un domingo ni un feriado. -/
theorem sin_cobranza_fuera_de_dias_habiles (c : ContactoDeCobranza)
    (h : c.dia ≠ .lunesAViernes) : cobranzaPermitida c = false := by
  simp [cobranzaPermitida, h]

/-- Nunca se cobra a un tercero. -/
theorem sin_cobranza_a_terceros (c : ContactoDeCobranza) (h : c.destinatario = .tercero) :
    cobranzaPermitida c = false := by
  simp [cobranzaPermitida, h]

/-- A las 20h01 ya no se puede cobrar. -/
example : cobranzaPermitida ⟨.llamada, .lunesAViernes, hora 20 + 1, 0, true, .garante⟩ = false := by
  decide

/-! ## Art. 55, numeral 9: ofertas no solicitadas -/

/-- Una llamada o visita comercial no solicitada. -/
structure ContactoComercial where
  dia : TipoDeDia
  minutoDelDia : Nat
  numeroIdentificable : Bool
  /-- Autorización expresa, previa u obtenida al iniciar la llamada. -/
  autorizacionExpresa : Bool
  consumidorPidioQueCese : Bool
  pedidoExpresoDelCliente : Bool
  prevencionDeFraudeOValidacionDeDatos : Bool
  deriving DecidableEq, Repr

/-- Dentro de los días laborables y del horario: lunes a viernes, de 8h00 a
20h00. -/
def enHorarioComercial (dia : TipoDeDia) (minuto : Nat) : Bool :=
  dia == .lunesAViernes && decide (hora 8 ≤ minuto) && decide (minuto ≤ hora 20)

/-- Art. 55, numeral 9: es práctica prohibida "Realizar llamadas telefónicas,
visitas en persona al domicilio del consumidor, proposiciones u ofertas no
solicitadas, vía telefónica, correo electrónico, mensajes de texto, o
cualquier otro medio de comunicación de manera persistente, ignorado la
petición del consumidor para que cese ese tipo de actividad o fuera de los
días laborables, esto es de lunes a viernes en horario de 8h00 a 20h00, salvo
pedido expreso del cliente." Además: "Toda llamada telefónica deberá proceder
de un número identificable, requiriéndose en todos los casos la autorización
expresa de la o el cliente, abonado, usuario o posible consumidor". Y:
"Cuando se trate de temas relacionados a la prevención de fraude o validación
de datos en servicios solicitados o contratados, no se aplicarán las
limitaciones de días y horario aquí indicadas." -/
def contactoComercialPermitido (c : ContactoComercial) : Bool :=
  c.numeroIdentificable && c.autorizacionExpresa && !c.consumidorPidioQueCese &&
    (c.prevencionDeFraudeOValidacionDeDatos || c.pedidoExpresoDelCliente ||
      enHorarioComercial c.dia c.minutoDelDia)

/-- Tras el pedido de que cese, ninguna llamada comercial está permitida, ni
siquiera en horario: es la misma conducta que el Art. 7, numeral 5, sanciona
como infracción. -/
theorem tras_el_rechazo_nada (c : ContactoComercial) (h : c.consumidorPidioQueCese = true) :
    contactoComercialPermitido c = false ∧ infraccionPorComunicacionRechazada true true = true := by
  simp [contactoComercialPermitido, h, infraccionPorComunicacionRechazada]

/-- La prevención de fraude levanta solo los límites de día y hora: no la
autorización ni el número identificable. -/
theorem fraude_no_exime_de_autorizacion (c : ContactoComercial) (h : c.autorizacionExpresa = false) :
    contactoComercialPermitido c = false := by
  simp [contactoComercialPermitido, h]

/-- El horario de las ofertas (8h00 a 20h00) cabe dentro del de la cobranza
(7h00 a 20h00). -/
theorem horario_comercial_dentro_del_de_cobranza (d : TipoDeDia) (m : Nat)
    (h : enHorarioComercial d m = true) : hora 7 ≤ m ∧ m ≤ hora 20 := by
  unfold enHorarioComercial at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, h1⟩, h2⟩ := h
  simp only [hora] at *
  omega

/-- Una oferta a las 7h30 de un martes no está permitida; una cobranza a esa
hora, sí. -/
example : enHorarioComercial .lunesAViernes (hora 7 + 30) = false := by decide

example : cobranzaPermitida ⟨.llamada, .lunesAViernes, hora 7 + 30, 0, true, .deudor⟩ = true := by
  decide

/-- Una llamada para validar datos un domingo está permitida si es
identificable y autorizada. -/
example : contactoComercialPermitido ⟨.finDeSemana, hora 9, true, true, false, false, true⟩ = true :=
  by decide

end LeyesEcuador.DefensaConsumidor
