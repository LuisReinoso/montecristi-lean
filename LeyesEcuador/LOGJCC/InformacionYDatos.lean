import LeyesEcuador.LOGJCC.NormasComunes

/-!
# Acceso a la información pública y hábeas data (LOGJCC, Arts. 47, 49, 50 y 51)

Autor: Daniel Sánchez

Cuándo procede la acción de acceso a la información pública y qué información es pública
(Art. 47, sustituido en 2023), y el ámbito del hábeas data. Para el hábeas data se usa la
solicitud previa que ya modela `requisitoPrevioHabeasData` (Constitución, Art. 92; I-257): aquí
se formaliza el Art. 50 de la LOGJCC y se prueba su relación con ese requisito.
-/

namespace LeyesEcuador.LOGJCC

open Constitucion (PretensionDatos TramiteDatos RequisitoPrevioDatos requisitoPrevioHabeasData)

/-! ## Art. 47: acceso a la información pública -/

/-- Art. 47: "Se considerará información pública toda aquella que emane o que esté en poder de
entidades del sector público o entidades privadas que, para el tema materia de la información,
tengan participación del Estado o sean concesionarios de éste." -/
def informacionPublica (deEntidadPublica privadaConParticipacionEstatalOConcesionaria : Bool) :
    Bool :=
  deEntidadPublica || privadaConParticipacionEstatalOConcesionaria

/-- Lo que se sabe del pedido de información. -/
structure PedidoInformacion where
  denegadaExpresaOTacitamente : Bool
  incompletaOAlterada : Bool
  negadoAccesoALasFuentes : Bool
  /-- La entidad negó la información alegando que es secreta o reservada. -/
  negadaPorReserva : Bool
  deriving Repr

/-- Art. 47: la acción procede "cuando ha sido denegada expresa o tácitamente, cuando se crea
que la información proporcionada no es completa o ha sido alterada o cuando se ha negado al
acceso físico o digital a las fuentes de información." Además: "También procederá la acción
cuando la denegación de información se sustente en el carácter secreto o reservado de la
misma." -/
def procedeAccesoInformacion (p : PedidoInformacion) : Bool :=
  p.denegadaExpresaOTacitamente || p.incompletaOAlterada || p.negadoAccesoALasFuentes
    || p.negadaPorReserva

/-- Alegar la reserva no evita la acción: el juez revisa si la reserva vale. -/
theorem reserva_no_cierra_la_accion (a b c : Bool) :
    procedeAccesoInformacion ⟨a, b, c, true⟩ = true := by
  simp [procedeAccesoInformacion]

/-- Art. 47: "No se podrá acceder a información pública que tenga el carácter de confidencial o
reservada, declarada en los términos establecidos por la ley". Una reserva declarada en los
términos de la ley es la que la Constitución hace oponible: declarada antes de la petición,
por autoridad competente y de acuerdo con la ley (Art. 91; I-1108). -/
def accesoPermitido (reservadaOConfidencial declaradaAntesDeLaPeticion
    porAutoridadCompetente deAcuerdoConLaLey : Bool) : Bool :=
  !(reservadaOConfidencial && Constitucion.reservaOponible declaradaAntesDeLaPeticion
    porAutoridadCompetente deAcuerdoConLaLey)

/-- Una reserva declarada después de la petición no impide el acceso. -/
theorem reserva_tardia_no_impide (c l : Bool) : accesoPermitido true false c l = true := by
  cases c <;> rfl

example : accesoPermitido true true true true = false := rfl

/-! ## Art. 49: objeto del hábeas data -/

/-- Art. 49: el titular puede solicitar "el acceso sin costo a la información antes referida".
Lo que se le puede cobrar, en centavos. -/
def costoDelAccesoADatosPropios : Nat := 0

/-- Art. 49: "No podrá solicitarse la eliminación de datos personales que por disposición de la
ley deban mantenerse en archivos públicos." -/
def eliminacionSolicitable (laLeyObligaAConservarlos : Bool) : Bool := !laLeyObligaAConservarlos

/-- Art. 49: "Las personas responsables de los bancos o archivos de datos personales
únicamente podrán difundir la información archivada con autorización del titular o de la
ley." -/
def difusionPermitida (autorizacionDelTitular autorizacionDeLaLey : Bool) : Bool :=
  autorizacionDelTitular || autorizacionDeLaLey

/-- Es la misma regla del Art. 66, numeral 19, de la Constitución para la difusión de datos
personales. -/
theorem difusion_como_la_constitucion (t l : Bool) :
    difusionPermitida t l = Constitucion.tratamientoDeDatosPermitido t l := rfl

/-! ## Art. 50: ámbito del hábeas data -/

/-- Art. 50: "Se podrá interponer la acción de hábeas data en los siguientes casos": numeral 1,
"Cuando se niega el acceso a los documentos, datos genéticos, bancos o archivos de datos
personales e informes que consten en entidades públicas o estén en poder de personas naturales
o jurídicas privadas"; numeral 2, "Cuando se niega la solicitud de actualización,
rectificación, eliminación o anulación de datos que fueren erróneos o afecten sus derechos";
numeral 3, "Cuando se da un uso de la información personal que viole un derecho
constitucional, sin autorización expresa, salvo cuando exista orden de jueza o juez
competente."

En los numerales 1 y 2 la negativa, expresa o tácita, es la solicitud previa atendida en
contra (I-257). En el numeral 3 se comprueba el supuesto: uso que viola un derecho, sin
autorización expresa y sin orden judicial. -/
def ambitoHabeasData (p : PretensionDatos) (t : TramiteDatos)
    (violaUnDerecho sinAutorizacionExpresa ordenJudicial : Bool) : Bool :=
  match p with
  | .usoIndebidoArt50Num3 => violaUnDerecho && sinAutorizacionExpresa && !ordenJudicial
  | _ => t == .negativaExpresa || t == .negativaTacita

/-- En los numerales 1 y 2, el ámbito del Art. 50 coincide con la solicitud previa del Art. 92
de la Constitución: la acción cabe exactamente cuando el requisito está cumplido. -/
theorem ambito_igual_requisito_previo (p : PretensionDatos) (t : TramiteDatos)
    (hp : p ≠ .usoIndebidoArt50Num3) (v s o : Bool) :
    ambitoHabeasData p t v s o = true ↔ requisitoPrevioHabeasData p t = .cumplido := by
  cases p <;> cases t <;> simp_all [ambitoHabeasData, requisitoPrevioHabeasData]

/-- Siempre que la acción cabe según el Art. 50, el requisito previo no la detiene: o está
cumplido o no se exige. -/
theorem ambito_sin_obstaculo_previo (p : PretensionDatos) (t : TramiteDatos) (v s o : Bool)
    (h : ambitoHabeasData p t v s o = true) :
    requisitoPrevioHabeasData p t = .cumplido ∨ requisitoPrevioHabeasData p t = .noExigible := by
  cases p <;> cases t <;> simp_all [ambitoHabeasData, requisitoPrevioHabeasData]

/-- Con orden de juez competente, el uso de los datos no abre la acción del numeral 3. -/
theorem orden_judicial_excluye (t : TramiteDatos) (v s : Bool) :
    ambitoHabeasData .usoIndebidoArt50Num3 t v s true = false := by
  simp [ambitoHabeasData]

/-- Una solicitud pendiente no abre la acción de acceso: hay que esperar la negativa. -/
example : ambitoHabeasData .acceso .pendiente false false false = false := rfl

/-! ## Art. 51: legitimación activa -/

/-- Art. 51: "Toda persona, natural o jurídica, por sus propios derechos o como representante
legitimado para el efecto, podrá interponer una acción de hábeas data." -/
def legitimadoHabeasData (porSusPropiosDerechos representanteLegitimado : Bool) : Bool :=
  porSusPropiosDerechos || representanteLegitimado

/-- Un tercero sin representación no puede pedir los datos de otra persona. -/
theorem tercero_sin_representacion : legitimadoHabeasData false false = false := rfl

end LeyesEcuador.LOGJCC
