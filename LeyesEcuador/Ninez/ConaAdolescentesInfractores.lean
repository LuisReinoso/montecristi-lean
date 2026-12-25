import LeyesEcuador.COIP.Instruccion
import LeyesEcuador.COIP.Prescripcion
import LeyesEcuador.Ninez.ConaPrincipios

/-!
# Adolescentes infractores: garantías y libertad (Código de la Niñez y Adolescencia, Arts. 305 a 332)

Autor: Daniel Sánchez

Quién responde y ante quién (Arts. 305 a 308), la defensa (Art. 313), la reserva de los antecedentes
(Art. 317), la detención (Arts. 326 a 329) y el internamiento preventivo (Arts. 330 y 331).

Los Arts. 331, 334-A, 342, 343, 347, 371, 385 y 388 fueron reformados por la Ley de Integridad
Pública en junio de 2025. La Sentencia 52-25-IN/25 declaró inconstitucional esa ley y ordenó volver
al estándar anterior. Las cifras de este archivo y del siguiente son las restituidas.

Las penas están en días, con meses de 30 y años de 365, como en el COIP (I-501).
-/

namespace LeyesEcuador.Ninez

open COIP (anios meses)

/-! ## Arts. 305 a 308: quién responde -/

/-- Cómo trata la ley a quien comete un hecho tipificado en el COIP. -/
inductive RegimenPenal where
  /-- Niños y niñas: ni juicio ni medidas socioeducativas. -/
  | sinResponsabilidad
  | medidasSocioeducativas
  | codigoPenal
  deriving Repr, DecidableEq

/-- Art. 305: "Los adolescentes son penalmente inimputables y, por tanto, no serán juzgados por
jueces penales ordinarios". Art. 306: "estarán sujetos a medidas socio-educativas por su
responsabilidad". Art. 307: "Los niños y niñas son absolutamente inimputables y tampoco son
responsables". Art. 373: cuenta "la edad que tenía el adolescente a la fecha del cometimiento de la
infracción." -/
def regimenPenal (edadAlCometerElHecho : Nat) : RegimenPenal :=
  match claseDeEdad edadAlCometerElHecho with
  | .nino => .sinResponsabilidad
  | .adolescente => .medidasSocioeducativas
  | .adulto => .codigoPenal

example : regimenPenal 11 = .sinResponsabilidad ∧ regimenPenal 12 = .medidasSocioeducativas ∧
    regimenPenal 17 = .medidasSocioeducativas ∧ regimenPenal 18 = .codigoPenal := by decide

/-- El COIP y este Código parten a las personas por la misma edad: nadie queda fuera de los dos ni
dentro de ambos. -/
theorem reparto_con_el_coip (e : Nat) :
    COIP.sometidaAlCOIP (some e) = true ↔ regimenPenal e = .codigoPenal := by
  rw [fuera_del_coip]
  simp only [regimenPenal, decide_eq_true_eq]
  cases claseDeEdad e <;> simp

/-- Art. 308: "No se tomará medidas si existen causas de inculpabilidad o causas de exención de
responsabilidad". Los adolescentes solo se juzgan por hechos que el COIP considera delitos antes de
cometidos. -/
def cabeMedidaSocioeducativa (edad : Nat) (tipificadoAntesDelHecho exencion : Bool) : Bool :=
  regimenPenal edad == .medidasSocioeducativas && tipificadoAntesDelHecho && !exencion

/-- Art. 305-A: "En ningún caso se decretará la privación de libertad para efectos de comprobar la
edad o identidad". -/
def privacionParaComprobarEdad : Bool := false

/-! ## Arts. 313 y 317: defensa y antecedentes -/

/-- Art. 313: sin defensor particular "se le asignará, en un plazo de veinticuatro horas, un
defensor público especializado, quien asumirá el caso dentro de las veinticuatro horas siguientes a
la notificación de su asignación." Horas desde que falta defensor hasta la asignación y desde su
notificación hasta que asume. -/
def defensaPublicaATiempo (horasHastaAsignar horasHastaAsumir : Nat) : Bool :=
  decide (horasHastaAsignar ≤ 24) && decide (horasHastaAsumir ≤ 24)

/-- Art. 317: "Con excepción de los adolescentes sentenciados por delitos con pena privativa de
libertad superior a diez años, el certificado de antecedentes penales no contendrá registros de
infracciones cometidas mientras la persona era adolescente." Dice si este artículo deja que la
infracción conste; no limita las cometidas desde los dieciocho años. -/
def constaEnElCertificado (edadAlCometerElHecho penaDias : Nat) (sentenciado : Bool) : Bool :=
  sentenciado && (decide (18 ≤ edadAlCometerElHecho) || decide (anios 10 < penaDias))

/-- Un robo cometido a los 16 años con pena de cinco a siete años no aparece; un asesinato, sí. -/
example : constaEnElCertificado 16 (anios 7) true = false ∧
    constaEnElCertificado 16 (anios 26) true = true ∧ constaEnElCertificado 16 (anios 10) true = false := by
  decide

/-- Art. 317, inciso agregado en 2026: la reserva "no impedirá el cumplimiento de requerimientos
judiciales o fiscales debidamente motivados, ni el acceso a la información estrictamente necesaria
para garantizar el acceso a la justicia". -/
def reservaCede (requerimientoMotivado informacionEstrictamenteNecesaria : Bool) : Bool :=
  requerimientoMotivado || informacionEstrictamenteNecesaria

/-- Art. 320: "ningún adolescente podrá ser juzgado más de una vez por la misma causa." -/
def puedeJuzgarseOtraVez (yaTerminoUnProcesoPorElHecho : Bool) : Bool := !yaTerminoUnProcesoPorElHecho

/-! ## Arts. 326 a 329: aprehensión y detención -/

/-- Motivos del Art. 326 para aprehender. -/
inductive MotivoDeAprehension where
  | flagranciaDeAccionPublica
  | fugaDeUnCentro
  | ordenDelJuez
  | ninguno
  deriving Repr, DecidableEq

/-- Art. 326: se puede aprehender a un adolescente "Cuando es sorprendido en infracción flagrante de
acción pública", "Cuando se ha fugado de un centro especializado de internamiento" y "Cuando el Juez
competente ha ordenado la privación de la libertad." Y: "Ningún niño puede ser detenido, ni siquiera
en caso de infracción flagrante." -/
def puedeAprehenderse (edad : Nat) (m : MotivoDeAprehension) : Bool :=
  esAdolescente edad && decide (m ≠ .ninguno)

/-- A un niño o niña no se le aprehende por ningún motivo. -/
theorem nino_nunca_detenido {e : Nat} (m : MotivoDeAprehension) (h : esNino e = true) :
    puedeAprehenderse e m = false := by
  have h' : e < 12 := by simpa [esNino] using h
  have : ¬ 12 ≤ e := by omega
  simp [puedeAprehenderse, esAdolescente, this]

/-- Art. 326: "Ningún adolescente podrá ser detenido sin fórmula de juicio por más de veinticuatro
horas." Los Arts. 328 y 329 ponen el mismo tope a la detención para investigar y a la que asegura la
comparecencia. -/
def detencionDeAdolescenteValida (horas : Nat) : Bool := decide (horas ≤ 24)

/-- Es el mismo tope que el COIP da a la detención de adultos. -/
theorem detencion_como_coip (h : Nat) : detencionDeAdolescenteValida h = COIP.detencionValida h := rfl

/-! ## Arts. 330 y 331: internamiento preventivo -/

/-- Delitos de la lista del Art. 330, letra a). -/
inductive DelitoDelArt330 where
  | roboConMuerte
  | homicidio
  | asesinato
  | femicidio
  | sicariato
  | violacion
  | secuestroExtorsivo
  | genocidio
  | lesaHumanidad
  | delincuenciaOrganizada
  deriving Repr, DecidableEq

/-- Art. 330, letra a): "De los adolescentes que no cumplen catorce años de edad, en el juzgamiento
de delitos de robo con resultado de muerte, homicidio, asesinato, femicidio, sicariato, violación,
secuestro extorsivo, genocidio, lesa humanidad y delincuencia organizada." Letra b): "De los
adolescentes que cumplen catorce años, en el juzgamiento de delitos sancionados en el Código
Orgánico Integral Penal con pena privativa de libertad de más de cinco años." En los dos casos deben
existir "suficientes indicios sobre la existencia de una infracción de acción pública y su autoría y
complicidad".

"Que cumplen catorce años" se lee como catorce o más (I-1922). `listado` es `none` si el delito no
está en la lista. La pena es la máxima, en días. -/
def internamientoPreventivoProcede (edad : Nat) (listado : Option DelitoDelArt330) (penaMaximaDias : Nat)
    (indiciosSuficientes : Bool) : Bool :=
  indiciosSuficientes && esAdolescente edad &&
    if edad < 14 then listado.isSome else decide (anios 5 < penaMaximaDias)

/-- Un robo con pena de siete años permite internar a quien tiene catorce y no a quien tiene trece.
-/
example : internamientoPreventivoProcede 14 none (anios 7) true = true ∧
    internamientoPreventivoProcede 13 none (anios 7) true = false ∧
    internamientoPreventivoProcede 13 (some .asesinato) (anios 26) true = true ∧
    internamientoPreventivoProcede 11 (some .asesinato) (anios 26) true = false := by decide

/-- Desde los catorce años el corte es el de los delitos de reclusión del COIP (Art. 541, numeral
4). -/
theorem internamiento_solo_en_reclusion (e : Nat) (l : Option DelitoDelArt330) (p : Nat) (h : 14 ≤ e)
    (hi : internamientoPreventivoProcede e l p true = true) : COIP.claseDelito p = .reclusion := by
  have h1 : ¬ e < 14 := by omega
  simp only [internamientoPreventivoProcede, h1, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hi
  simp [COIP.claseDelito, hi.2]

/-- Art. 331: "El internamiento preventivo no podrá exceder de noventa días, transcurridos los
cuales el funcionario responsable del establecimiento en que ha sido internado, pondrá en libertad
al adolescente de inmediato y sin necesidad de orden judicial previa." -/
def internamientoPreventivoVigente (dias : Nat) : Bool := decide (dias ≤ 90)

/-- Un adolescente nunca pasa internado, sin sentencia, más que la mitad del tiempo máximo de
prisión preventiva de un adulto por el mismo delito. -/
theorem internamiento_mitad_de_la_prision_preventiva (penaMaximaDias dias : Nat)
    (h : internamientoPreventivoVigente dias = true) : 2 * dias ≤ COIP.plazoCaducidad penaMaximaDias := by
  simp only [internamientoPreventivoVigente, decide_eq_true_eq] at h
  simp only [COIP.plazoCaducidad]
  split <;> omega

/-- Art. 322: si alguien comete un delito ya mayor de edad mientras cumple una medida, "la pena por
el delito cometido con mayoría de edad se ejecutará después de cumplir la medida socioeducativa
impuesta." Día en que empieza la pena. -/
def inicioDeLaPenaDeAdulto (sentencia finDeLaMedida : Nat) : Nat := max sentencia finDeLaMedida

theorem pena_despues_de_la_medida (s f : Nat) : f ≤ inicioDeLaPenaDeAdulto s f := Nat.le_max_right s f

end LeyesEcuador.Ninez
