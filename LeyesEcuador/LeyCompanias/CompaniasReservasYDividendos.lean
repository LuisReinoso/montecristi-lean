import LeyesEcuador.CodigoTrabajo.Utilidades
import LeyesEcuador.LeyCompanias.CompaniasSociosYCapital

/-!
# Reserva legal y dividendos (Ley de Compañías, Arts. 109, 208, 297 y 298)

Autor: Daniel Sánchez

Cuánto de la utilidad de cada ejercicio va a la reserva legal en la limitada y
en la anónima, hasta qué tope, qué parte mínima se reparte como dividendos y
en qué plazo se pagan. También la reserva opcional y los anticipos de
dividendos de la sociedad por acciones simplificada.

La base de la reserva es la utilidad líquida menos el 15 % de los
trabajadores, como manda el Art. 99 del Código del Trabajo
(`CodigoTrabajo.baseParaReservas`), y menos el impuesto a la renta, que el
modelo recibe como dato (I-1206). Los porcentajes se redondean hacia abajo al
centavo (I-01).
-/

namespace LeyesEcuador.LeyCompanias

open CodigoTrabajo

/-! ## Reserva legal (Arts. 109 y 297) -/

/-- Base de las reservas: lo que queda de la utilidad líquida después del 15 %
de los trabajadores (Código del Trabajo, Art. 99) y del impuesto a la renta
(I-1206). -/
def baseDeReservas (utilidadLiquida impuestos : Nat) : Nat :=
  baseParaReservas utilidadLiquida - impuestos

/-- Lo que le falta a la reserva para llegar al tope, que es un porcentaje del
capital. Si la reserva ya llegó o pasó, no falta nada. -/
def faltanteDeReserva (topePorcentaje capital reservaActual : Nat) : Nat :=
  capital * topePorcentaje / 100 - reservaActual

/-- Lo que se segrega en el ejercicio: el porcentaje de la base, sin pasar de
lo que falta para el tope (I-1207). -/
def asignacionAReserva (porcentajeAnual topePorcentaje utilidadLiquida impuestos capital
    reservaActual : Nat) : Nat :=
  min (baseDeReservas utilidadLiquida impuestos * porcentajeAnual / 100)
    (faltanteDeReserva topePorcentaje capital reservaActual)

/-- Art. 109: "La compañía formará un fondo de reserva hasta que éste alcance
por lo menos al veinte por ciento del capital social. En cada anualidad la
compañía segregará, de las utilidades líquidas y realizadas, un cinco por
ciento para este objeto." -/
def reservaLegalLimitada (utilidadLiquida impuestos capital reservaActual : Nat) : Nat :=
  asignacionAReserva 5 20 utilidadLiquida impuestos capital reservaActual

/-- Art. 297: "De las utilidades liquidas que resulten de cada ejercicio se
tomará un porcentaje no menor de un diez por ciento, destinado o formar el
fondo de reserva legal, hasta que éste alcance por lo menos el cincuenta por
ciento del capital social." Y "En la misma forma debe ser reintegrado el fondo
de reserva si éste, después de constituido, resultare disminuido por cualquier
causa." Se calcula el mínimo obligatorio: el diez por ciento. Como la reserva
actual entra como dato, la misma cuenta sirve para reintegrarla. -/
def reservaLegalAnonima (utilidadLiquida impuestos capital reservaActual : Nat) : Nat :=
  asignacionAReserva 10 50 utilidadLiquida impuestos capital reservaActual

/-- La asignación nunca pasa del porcentaje de la base. -/
theorem asignacion_no_excede_porcentaje (p t u i c r : Nat) :
    asignacionAReserva p t u i c r ≤ baseDeReservas u i * p / 100 :=
  Nat.min_le_left _ _

/-- Sin impuestos, la reserva no pasa de la que calcula el Código del Trabajo
sobre la base del Art. 99 (`reservaSobreUtilidad`). -/
theorem asignacion_respeta_codigo_del_trabajo (p t u c r : Nat) :
    asignacionAReserva p t u 0 c r ≤ reservaSobreUtilidad p u := by
  have h := asignacion_no_excede_porcentaje p t u 0 c r
  simp only [baseDeReservas, Nat.sub_zero] at h
  exact h

/-- Si la reserva no pasaba del tope, después de la asignación tampoco. -/
theorem reserva_no_pasa_del_tope (p t u i c r : Nat) (h : r ≤ c * t / 100) :
    r + asignacionAReserva p t u i c r ≤ c * t / 100 := by
  have := Nat.min_le_right (baseDeReservas u i * p / 100) (faltanteDeReserva t c r)
  simp only [asignacionAReserva, faltanteDeReserva] at *
  omega

/-- Con la reserva en el tope, no se segrega nada. -/
theorem en_el_tope_no_se_segrega (p t u i c r : Nat) (h : c * t / 100 ≤ r) :
    asignacionAReserva p t u i c r = 0 := by
  have := Nat.min_le_right (baseDeReservas u i * p / 100) (faltanteDeReserva t c r)
  simp only [asignacionAReserva, faltanteDeReserva] at *
  omega

/-- Con la misma utilidad, capital y reserva, la anónima segrega al menos lo
mismo que la limitada: más porcentaje y tope más alto. -/
theorem anonima_segrega_al_menos_lo_de_la_limitada (u i c r : Nat) :
    reservaLegalLimitada u i c r ≤ reservaLegalAnonima u i c r := by
  simp only [reservaLegalLimitada, reservaLegalAnonima, asignacionAReserva,
    faltanteDeReserva]
  generalize baseDeReservas u i = b
  omega

/-- Una utilidad de US$ 10.000, sin impuestos, deja una base de US$ 8.500 tras
el 15 %. La limitada de capital US$ 10.000 sin reserva segrega US$ 425; la
anónima, US$ 850. -/
example : reservaLegalLimitada (usd 10000) 0 (usd 10000) 0 = usd 425 := by decide
example : reservaLegalAnonima (usd 10000) 0 (usd 10000) 0 = usd 850 := by decide

/-- A la limitada con US$ 1.900 de reserva y US$ 10.000 de capital solo le
faltan US$ 100 para el veinte por ciento. -/
example : reservaLegalLimitada (usd 10000) 0 (usd 10000) (usd 1900) = usd 100 := by decide

/-! ## Reserva opcional en la SAS -/

/-- Si la reserva legal es obligatoria para la especie. Art. 109 (limitada) y
Art. 297 (anónima). La comandita por acciones y la economía mixta siguen a la
anónima (Arts. 307 y 311); la ley no la exige a la colectiva ni a la
comandita simple (I-1209). -/
def reservaLegalObligatoria : Especie → Bool
  | .responsabilidadLimitada => true
  | .anonima => true
  | .comanditaPorAcciones => true
  | .economiaMixta => true
  | .accionesSimplificada => false
  | .nombreColectivo => false
  | .comanditaSimple => false

/- `innumerado-tras-317-68`: "En las sociedades por acciones simplificadas, la
constitución de reserva legal, en el documento constitutivo, no es
obligatoria." Y "No obstante, en dicha especie societaria la constitución de
reserva legal es obligatoria." (la anónima). -/
theorem sas_sin_reserva_obligatoria : reservaLegalObligatoria .accionesSimplificada = false :=
  rfl

theorem anonima_con_reserva_obligatoria : reservaLegalObligatoria .anonima = true := rfl

/-! ## Dividendos mínimos (Art. 297) -/

/-- Art. 297: "Salvo resolución unánime del capital concurrente a la junta
general de accionistas, de los beneficios líquidos anuales que resultaren de
cada ejercicio, luego de las deducciones que correspondieren, se deberá
asignar por lo menos un cincuenta por ciento para dividendos en favor de los
accionistas que así lo manifestaren expresamente en la junta general." Monto
mínimo que se asigna para dividendos; los beneficios ya vienen con las
deducciones hechas (I-1208). -/
def fondoMinimoDeDividendos (resolucionUnanimeEnContrario : Bool) (beneficioLiquido : Nat) :
    Nat :=
  if resolucionUnanimeEnContrario then 0 else beneficioLiquido * 50 / 100

/-- Art. 297: "Esta asignación se efectuará en proporción a su participación en
el capital social de la sociedad." La parte de cada accionista sobre el
capital total. Si no la pidió, ese valor se registra en su cuenta auxiliar
(Art. 297: "se registrará el valor que corresponda a cada accionista que no
hubiere hecho uso de ese derecho"; I-1208). -/
def parteDelAccionista (unanime : Bool) (beneficioLiquido acciones capitalTotal : Nat) : Nat :=
  fondoMinimoDeDividendos unanime beneficioLiquido * acciones / capitalTotal

/-- Lo que recibe en dividendos el accionista que lo pidió. -/
def dividendoMinimoEntregado (unanime solicito : Bool) (b acciones capitalTotal : Nat) : Nat :=
  if solicito then parteDelAccionista unanime b acciones capitalTotal else 0

/-- Lo que se registra en su cuenta auxiliar si no lo pidió. -/
def cuentaAuxiliar (unanime solicito : Bool) (b acciones capitalTotal : Nat) : Nat :=
  if solicito then 0 else parteDelAccionista unanime b acciones capitalTotal

/-- Pida o no, el valor del accionista es el mismo: o lo recibe o queda en su
cuenta auxiliar. -/
theorem entregado_mas_auxiliar (un s : Bool) (b a c : Nat) :
    dividendoMinimoEntregado un s b a c + cuentaAuxiliar un s b a c =
      parteDelAccionista un b a c := by
  cases s <;> simp [dividendoMinimoEntregado, cuentaAuxiliar]

/-- El fondo mínimo es la mitad del beneficio, redondeada hacia abajo. -/
theorem fondo_es_la_mitad (b : Nat) : fondoMinimoDeDividendos false b = b / 2 := by
  simp only [fondoMinimoDeDividendos, Bool.false_eq_true, ↓reduceIte]
  omega

/-- Repartidas entre todos los accionistas en proporción a sus acciones, las
partes no suman más que el fondo. -/
theorem partes_no_exceden_el_fondo (un : Bool) (b : Nat) (acciones : List Nat) :
    (repartir (fondoMinimoDeDividendos un b) acciones).sum ≤ fondoMinimoDeDividendos un b :=
  repartir_sum_le _ _

/-- Con US$ 10.000 de beneficio, un accionista con el 30 % del capital que pide
dividendos recibe al menos US$ 1.500. -/
example : dividendoMinimoEntregado false true (usd 10000) 30 100 = usd 1500 := by decide
example : cuentaAuxiliar false false (usd 10000) 30 100 = usd 1500 := by decide
example : dividendoMinimoEntregado true true (usd 10000) 30 100 = 0 := by decide

/-! ## Emisores inscritos en el Catastro Público del Mercado de Valores (Art. 297) -/

/-- Art. 297: "en las compañías emisoras cuyas acciones se encuentren inscritas
en el Catastro Público del Mercado de Valores, obligatoriamente se repartirá
como dividendos a favor de los accionistas por lo menos el 30% de las
utilidades líquidas y realizadas que obtuvieren en el respectivo ejercicio
económico." -/
def dividendoMinimoDeEmisor (utilidades : Nat) : Nat := utilidades * 30 / 100

/-- Art. 297: los emisores "no podrán destinar más del 30% de las utilidades
líquidas y realizadas que obtuvieren en el respectivo ejercicio económico, a
la constitución de reservas facultativas, salvo autorización de la Junta
General que permita superar dicho porcentaje. La autorización requerirá el
voto favorable de al menos el 70% del capital pagado concurrente a la
sesión." Y las reservas facultativas "no podrán exceder del 50% del capital
social", salvo el mismo voto del setenta por ciento. -/
def reservaFacultativaDeEmisorPermitida (utilidades asignacion reservasFacultativasTotales
    capitalSocial votoFavorable capitalPagadoConcurrente : Nat) : Bool :=
  let autorizada := decide (capitalPagadoConcurrente * 70 ≤ votoFavorable * 100)
  (decide (asignacion * 100 ≤ utilidades * 30) || autorizada) &&
    (decide (reservasFacultativasTotales * 2 ≤ capitalSocial) || autorizada)

/-- Sin autorización, el dividendo mínimo y el tope de reservas facultativas
dejan al menos el 40 % de la utilidad. -/
theorem emisor_deja_cuarenta (u a : Nat) (h : a * 100 ≤ u * 30) :
    dividendoMinimoDeEmisor u + a ≤ u * 60 / 100 := by
  simp only [dividendoMinimoDeEmisor]
  omega

example : reservaFacultativaDeEmisorPermitida (usd 1000) (usd 300) (usd 300) (usd 1000) 0 100 =
    true := by decide
example : reservaFacultativaDeEmisorPermitida (usd 1000) (usd 301) (usd 301) (usd 1000) 69 100 =
    false := by decide
example : reservaFacultativaDeEmisorPermitida (usd 1000) (usd 301) (usd 301) (usd 1000) 70 100 =
    true := by decide

/-! ## Pago de dividendos (Arts. 208 y 298) -/

/-- Art. 208: "La distribución de las utilidades al accionista se hará en
proporción al valor pagado de las acciones." El dividendo de cada accionista
según lo que pagó de sus acciones. -/
def repartoPorValorPagado (utilidadARepartir : Nat) (pagadoPorAccionista : List Nat) :
    List Nat :=
  repartir utilidadARepartir pagadoPorAccionista

theorem reparto_no_excede (u : Nat) (ps : List Nat) :
    (repartoPorValorPagado u ps).sum ≤ u :=
  repartir_sum_le u ps

/-- Quien pagó la mitad de sus acciones recibe la mitad que quien las pagó
enteras. -/
example : repartoPorValorPagado (usd 300) [usd 100, usd 50] = [usd 200, usd 100] := by decide

/-- Art. 298: la distribución se hará "dentro de los 90 días siguientes a la
fecha en que la Junta General acordó dicha distribución, salvo pacto en
contrario entre la compañía y el accionista solicitante de los dividendos que
acuerde un plazo distinto para dicha entrega." -/
def plazoDeEntregaDeDividendos (plazoPactado : Option Nat) : Nat :=
  plazoPactado.getD 90

def dividendosEntregadosATiempo (diasDesdeLaJunta : Nat) (plazoPactado : Option Nat) : Bool :=
  decide (diasDesdeLaJunta ≤ plazoDeEntregaDeDividendos plazoPactado)

example : dividendosEntregadosATiempo 90 none = true := by decide
example : dividendosEntregadosATiempo 91 none = false := by decide
example : dividendosEntregadosATiempo 120 (some 180) = true := by decide

/-- Art. 298: "La acción para solicitar el pago de dividendos vencidos
prescribe en cinco años." Años completos desde el vencimiento (I-1210). -/
def accionPorDividendosPrescrita (aniosDesdeElVencimiento : Nat) : Bool :=
  decide (5 ≤ aniosDesdeElVencimiento)

example : accionPorDividendosPrescrita 4 = false := by decide
example : accionPorDividendosPrescrita 5 = true := by decide

/-! ## Anticipos de dividendos en la SAS -/

/-- `innumerado-tras-317-69`: "Las sociedades por acciones simplificadas,
previa autorización unánime de los concurrentes a la asamblea de accionistas,
podrán entregar a sus accionistas anticipos de dividendos trimestrales o
semestrales, con cargo a los resultados del mismo ejercicio económico." Y si
el anticipo excedió las utilidades, "la sociedad no podrá volver a entregar al
accionista anticipos adicionales o repartir dividendo alguno en su favor hasta
no haber repuesto, en su totalidad, el anticipo previamente conferido." -/
def puedeRecibirAnticipoSAS (autorizacionUnanime : Bool) (anticipoPorReponer : Nat) : Bool :=
  autorizacionUnanime && anticipoPorReponer == 0

/-- `innumerado-tras-317-69`: lo que el accionista debe reponer, si al cierre
la sociedad "presentare pérdidas o utilidades menores que los anticipos
entregados por concepto de utilidades a sus accionistas". -/
def anticipoPorReponer (anticiposRecibidos utilidadQueLeCorresponde : Nat) : Nat :=
  anticiposRecibidos - utilidadQueLeCorresponde

example : puedeRecibirAnticipoSAS true (anticipoPorReponer (usd 500) (usd 300)) = false := by
  decide
example : puedeRecibirAnticipoSAS true (anticipoPorReponer (usd 300) (usd 500)) = true := by
  decide

end LeyesEcuador.LeyCompanias
