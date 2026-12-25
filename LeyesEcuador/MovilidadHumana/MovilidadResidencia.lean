import LeyesEcuador.MovilidadHumana.MovilidadRetornados

/-!
# Residencia temporal y permanente (Ley Orgánica de Movilidad Humana, Arts. 60 y 62 a 65A)

Autor: Daniel Sánchez

Cuánto dura una residencia, cuántas veces se renueva, cómo se llega a la permanente, qué requisitos se piden
y cuánto tiempo puede estar fuera del país quien ya la tiene.

Los días se cuentan a 365 por año (I-3101).

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025; sentencia 13-17-IN/24 para el Art. 64, numeral 4 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

/-! ## Arts. 60 y 62: residencia temporal -/

/-- Las quince categorías del Art. 60, en su orden. -/
inductive CategoriaTemporal where
  | trabajo | rentista | jubilado | inversionista | cientifico | deportistaOArtista | religioso
  | voluntarioMisionero | estudiante | profesional | cooperanteOPrensa | porConvenio | amparada
  | proteccionInternacional | tripulanteMarino
  deriving DecidableEq, Repr

/-- Lo que limita la duración de una visa temporal. -/
structure SolicitudTemporal where
  categoria : CategoriaTemporal
  dias : Nat
  /-- Cumple las condiciones de la residencia fiscal temporal de la Ley de Régimen Tributario Interno. -/
  residenciaFiscalTemporal : Bool := false
  /-- Días que le quedan a la visa del titular, si la persona es amparada. -/
  diasDelTitular : Nat := 0
  deriving DecidableEq, Repr

/-- Días máximos de una residencia temporal. Art. 60: autoriza "la estadía de hasta dos años en el territorio
ecuatoriano, renovable por múltiples ocasiones". A quien cumple las condiciones de la residencia fiscal
temporal "se les concederá una residencia temporal por cinco años". -/
def diasMaximosTemporal (fiscal : Bool) : Nat := if fiscal then diasDeAnios 5 else diasDeAnios 2

/-- Si la duración pedida es válida.

Art. 60, numeral 9: para estudiantes "La visa no podrá tener una duración menor a seis meses" (180 días,
I-3101). Art. 60, numeral 13: la persona amparada por el titular tiene una visa "cuya vigencia de la visa no
podrá exceder la del titular". -/
def duracionTemporalValida (s : SolicitudTemporal) : Bool :=
  decide (s.dias ≤ diasMaximosTemporal s.residenciaFiscalTemporal) &&
    match s.categoria with
    | .estudiante => decide (180 ≤ s.dias)
    | .amparada => decide (s.dias ≤ s.diasDelTitular)
    | _ => true

example : duracionTemporalValida { categoria := .trabajo, dias := 730 } = true ∧
    duracionTemporalValida { categoria := .trabajo, dias := 731 } = false ∧
    duracionTemporalValida { categoria := .estudiante, dias := 179 } = false ∧
    duracionTemporalValida { categoria := .amparada, dias := 400, diasDelTitular := 399 } = false := by
  decide

/-- La visa de la persona amparada nunca dura más que la del titular. -/
theorem amparada_no_excede (s : SolicitudTemporal) (hc : s.categoria = .amparada)
    (h : duracionTemporalValida s = true) : s.dias ≤ s.diasDelTitular := by
  simp only [duracionTemporalValida, hc, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Días máximos con `renovaciones` renovaciones. Art. 62: la residencia temporal de excepción autoriza la
estadía "hasta por dos años". Art. 62: "Esta residencia podrá ser renovada por una sola vez." `none` si la
renovación no cabe. -/
def diasDeExcepcion (renovaciones : Nat) : Option Nat :=
  if renovaciones ≤ 1 then some (diasDeAnios 2 * (renovaciones + 1)) else none

/-- La residencia de excepción no pasa de cuatro años. La ordinaria no tiene ese techo. -/
theorem excepcion_maximo_cuatro_anios (r d : Nat) (h : diasDeExcepcion r = some d) : d ≤ diasDeAnios 4 := by
  unfold diasDeExcepcion at h
  split at h
  · simp only [Option.some.injEq, diasDeAnios] at *
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl <;> omega
  · simp at h

/-! ## Art. 63: residencia permanente -/

/-- Situación de quien pide la residencia permanente. -/
structure CandidataAPermanente where
  mesesContinuosComoResidente : Nat := 0
  /-- La solicitud se presentó antes de que venza la residencia que tiene. -/
  antesDelVencimiento : Bool := false
  /-- Matrimonio o unión de hecho con persona ecuatoriana o con residencia permanente. -/
  matrimonioOUnion : Bool := false
  ninoOConDiscapacidad : Bool := false
  dependeDeEcuatorianaOPermanente : Bool := false
  /-- Grado de consanguinidad o afinidad con una persona ecuatoriana o con residencia permanente. -/
  gradoDeParentesco : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 63, numeral 1: "Cumplir al menos veintiún meses continuos de permanencia en el Ecuador, en calidad de
residente y presentar la solicitud correspondiente, previo al vencimiento de la residencia que ostente". -/
def porTiempo (c : CandidataAPermanente) : Bool :=
  decide (21 ≤ c.mesesContinuosComoResidente) && c.antesDelVencimiento

/-- Numerales 2, 3 y 4 del Art. 63, que no piden tiempo previo. Numeral 2: "Haber contraído matrimonio o
mantener unión de hecho legalmente reconocida con una persona ecuatoriana o extranjera con residencia
permanente". Numeral 4: "Ser pariente hasta el segundo grado de consanguinidad o afinidad de un ciudadano
ecuatoriano". -/
def porFamilia (c : CandidataAPermanente) : Bool :=
  c.matrimonioOUnion || (c.ninoOConDiscapacidad && c.dependeDeEcuatorianaOPermanente) ||
    (c.gradoDeParentesco.map (fun g => decide (g ≤ 2))).getD false

/-- Art. 63: la residencia permanente es para quienes "cumplan al menos una de las siguientes condiciones". -/
def accedeAPermanente (c : CandidataAPermanente) : Bool := porTiempo c || porFamilia c

/-- Una sola visa temporal de dos años (24 meses) alcanza para los veintiún meses: quedan tres meses para
presentar la solicitud antes del vencimiento, sin renovar. -/
theorem una_visa_alcanza (meses : Nat) (h : 21 ≤ meses) (h' : meses < 24) :
    accedeAPermanente { mesesContinuosComoResidente := meses, antesDelVencimiento := decide (meses < 24) } =
      true := by
  simp [accedeAPermanente, porTiempo, h, h']

/-- Vencida la residencia, los meses acumulados ya no sirven. -/
example : accedeAPermanente { mesesContinuosComoResidente := 40 } = false ∧
    accedeAPermanente { gradoDeParentesco := some 2 } = true ∧
    accedeAPermanente { gradoDeParentesco := some 3 } = false := by decide

/-! ## Art. 64: requisitos -/

/-- Los ocho requisitos del Art. 64, en su orden. -/
inductive RequisitoDeResidencia where
  | condicionDeLaLey | documentoDeViaje | noSerAmenaza | mediosDeVida | sinCondenaEnEcuador | pagoDeTarifa
  | antecedentesPenales | registroMigratorio
  deriving DecidableEq, Repr

/-- Lo que presenta quien pide una residencia. -/
structure ExpedienteDeResidencia where
  condicionDeLaLey : Bool := true
  documentoVigente : Bool := true
  amenaza : Bool := false
  mediosPropios : Bool := true
  /-- Pide la permanente por los numerales 2, 3 o 4 del Art. 63. -/
  permanentePorFamilia : Bool := false
  mediosDeQuienAmpara : Bool := false
  condenaEjecutoriadaEnEcuador : Bool := false
  tarifaPagada : Bool := true
  /-- Días desde la emisión del certificado de antecedentes; `none` si no lo hay o registra antecedentes. -/
  diasDelCertificado : Option Nat := some 0
  registroMigratorio : Bool := true
  /-- Reconocida como sujeta de protección internacional. -/
  protegida : Bool := false
  deriving DecidableEq, Repr

/-- Si se cumple cada requisito.

Art. 64, numeral 4: en las calidades 2, 3 y 4 de la residencia permanente, "la persona en quien se amparan para
su solicitud de residencia podrá acreditar los medios de vida necesarios para la subsistencia de los
amparados". La sentencia 13-17-IN/24 condiciona este numeral a la unidad familiar y al interés superior de
niñas, niños y adolescentes, caso por caso: esa valoración entra en el dato de los medios de vida.

Art. 64, numeral 5: "No haber obtenido sentencia condenatoria ejecutoriada en el Ecuador por delitos
sancionados con pena privativa de libertad". Art. 64, numeral 7: "El certificado tendrá una vigencia de ciento
ochenta (180) días desde la fecha de su emisión." -/
def cumpleRequisito (e : ExpedienteDeResidencia) : RequisitoDeResidencia → Bool
  | .condicionDeLaLey => e.condicionDeLaLey
  | .documentoDeViaje => e.documentoVigente
  | .noSerAmenaza => !e.amenaza
  | .mediosDeVida => e.mediosPropios || (e.permanentePorFamilia && e.mediosDeQuienAmpara)
  | .sinCondenaEnEcuador => !e.condenaEjecutoriadaEnEcuador
  | .pagoDeTarifa => e.tarifaPagada
  | .antecedentesPenales => match e.diasDelCertificado with
    | some d => decide (d ≤ 180)
    | none => false
  | .registroMigratorio => e.registroMigratorio

def requisitos : List RequisitoDeResidencia :=
  [.condicionDeLaLey, .documentoDeViaje, .noSerAmenaza, .mediosDeVida, .sinCondenaEnEcuador, .pagoDeTarifa,
    .antecedentesPenales, .registroMigratorio]

/-- Art. 64: "Se exceptúan en lo que corresponda, los requisitos previstos en este artículo a las personas
reconocidas como sujetas de protección internacional por el Estado ecuatoriano." Qué corresponde en cada caso
lo decide la autoridad: `exceptuados` es la lista de esos requisitos y solo cuenta para la persona protegida
(I-3107). -/
def cumpleRequisitos (e : ExpedienteDeResidencia) (exceptuados : List RequisitoDeResidencia) : Bool :=
  requisitos.all fun r => cumpleRequisito e r || (e.protegida && exceptuados.contains r)

/-- Sin protección internacional no hay excepción que valga. -/
theorem sin_proteccion_sin_excepcion (e : ExpedienteDeResidencia) (l : List RequisitoDeResidencia)
    (h : e.protegida = false) : cumpleRequisitos e l = cumpleRequisitos e [] := by
  simp [cumpleRequisitos, h]

/-- El certificado de antecedentes vale el día 180 y ya no el 181. -/
example : cumpleRequisitos { diasDelCertificado := some 180 } [] = true ∧
    cumpleRequisitos { diasDelCertificado := some 181 } [] = false ∧
    cumpleRequisitos { diasDelCertificado := none, protegida := true } [.antecedentesPenales] = true := by
  decide

/-! ## Art. 65: ausencias del país -/

inductive EfectoDeAusencia where
  | ninguno
  | superaElLimite
  | pierdeLaResidencia
  deriving DecidableEq, Repr

/-- Efecto de una ausencia de quien tiene residencia permanente.

Art. 65: "no podrá permanecer en el exterior más de ciento ochenta días en cada año contados desde la fecha de
obtención de la condición migratoria, durante los dos primeros años". Si no cumple, se le impone una sanción
de las faltas migratorias; la del Art. 170 solo describe el primer año (I-3126). Art. 65: "transcurridos
los dos primeros años, podrá ausentarse del país hasta por dos años continuos; pasado este tiempo perderá la
residencia permanente". -/
def efectoDeAusencia (aniosCumplidos diasFueraEnElAnio diasContinuosFuera : Nat) : EfectoDeAusencia :=
  if aniosCumplidos < 2 then
    if 180 < diasFueraEnElAnio then .superaElLimite else .ninguno
  else if diasDeAnios 2 < diasContinuosFuera then .pierdeLaResidencia
  else .ninguno

/-- En los dos primeros años una ausencia larga puede traer una multa y no quita, por sí sola, la residencia;
después, la misma ausencia de un año no tiene efecto. -/
theorem ausencia_de_un_anio :
    efectoDeAusencia 1 365 365 = .superaElLimite ∧ efectoDeAusencia 2 365 365 = .ninguno := by decide

/-- En los dos primeros años el Art. 65 nunca hace perder la residencia. -/
theorem no_se_pierde_en_dos_anios (a d c : Nat) (h : a < 2) :
    efectoDeAusencia a d c ≠ .pierdeLaResidencia := by
  simp only [efectoDeAusencia, h, ite_true]
  split <;> simp

example : efectoDeAusencia 0 180 180 = .ninguno ∧ efectoDeAusencia 0 181 181 = .superaElLimite ∧
    efectoDeAusencia 3 365 730 = .ninguno ∧ efectoDeAusencia 3 365 731 = .pierdeLaResidencia := by decide

/-- Art. 65: la residencia temporal "permite entradas y salidas múltiples durante el tiempo de vigencia de la
visa y no se limitará su permanencia fuera del país con excepción de las personas reconocidas como refugiadas
en la presente Ley". Para la persona refugiada rige la autorización del Art. 109. -/
def ausenciaLibreEnTemporal (visaVigente refugiada : Bool) : Bool := visaVigente && !refugiada

/-! ## Art. 65A: personas amparadas -/

/-- Lo que le pasa a la persona en quien se ampara otra. -/
inductive CambioDelAmparante where
  | fallece
  /-- Termina el matrimonio o la unión de hecho. -/
  | terminaLaUnion (porCausaDelAmparante : Bool)
  | seNaturaliza
  deriving DecidableEq, Repr

/-- Art. 65A: si "la persona amparante ha fallecido, la persona extranjera amparada conservará su visa". También
la conserva si el matrimonio o la unión "terminen por causas imputables al amparante", y, "en las visas de
residencia permanente de amparo cuando el amparante se naturalice como ecuatoriano". -/
def conservaLaVisa (permanente : Bool) : CambioDelAmparante → Bool
  | .fallece => true
  | .terminaLaUnion porCausaDelAmparante => porCausaDelAmparante
  | .seNaturaliza => permanente

/-- Si el amparante se naturaliza, la visa temporal de amparo no está en la lista. La persona amparada puede
pedir entonces la permanente por el numeral 2 del Art. 63, sin tiempo previo. -/
theorem naturalizacion_del_amparante :
    conservaLaVisa false .seNaturaliza = false ∧
      accedeAPermanente { matrimonioOUnion := true } = true := by decide

end LeyesEcuador.MovilidadHumana
