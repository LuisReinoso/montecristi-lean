import LeyesEcuador.COGEP.Terminos

/-!
# Vigencia y plazos transitorios (Ley Orgánica de Recursos Hídricos, disposiciones transitorias y final)

Autor: Daniel Sánchez

Hasta cuándo rige la ley después de la sentencia 45-15-IN/22 y cuándo vencieron los plazos que dieron las
disposiciones transitorias.

La Corte Constitucional declaró inconstitucional la ley por la forma, porque la consulta prelegislativa a
comunas, comunidades, pueblos y nacionalidades fue deficiente, y no examinó el fondo de los artículos
(sentencia 45-15-IN/22, 12-I-2022; R.O. Edición Constitucional 34, 6-V-2022). En la decisión 2:

- la ley y su reglamento siguen vigentes hasta que se apruebe una nueva ley de recursos hídricos; no hay
  fecha fija;
- el Presidente de la República tenía doce meses desde la publicación para elaborar y presentar el proyecto.
  A la Asamblea Nacional la sentencia no le fijó plazo;
- la sentencia no prevé ningún efecto sobre la vigencia si vencen los doce meses.

Las disposiciones transitorias están en la copia después del Art. 163.

Fuente: Ley Orgánica de Recursos Hídricos, Usos y Aprovechamiento del Agua, R.O.-2S. 305, 6-VIII-2014, copia
de Ediciones Legales, y la sentencia (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.RecursosHidricos

open COGEP (Fecha ultimoDiaDelPlazo)

/-! ## La sentencia 45-15-IN/22 -/

/-- Publicación de la ley. Disposición Final (en la copia, después del Art. 163): "La presente Ley entrará en
vigencia a partir de la fecha de su promulgación en el Registro Oficial". -/
def publicacionDeLaLey : Fecha := ⟨2014, 8, 6⟩

/-- Publicación de la sentencia 45-15-IN/22 en la Edición Constitucional 34. -/
def publicacionDeLaSentencia : Fecha := ⟨2022, 5, 6⟩

/-- Último día que tuvo el Presidente para presentar el proyecto: doce meses desde la publicación. -/
def limiteDelPresidente : Fecha := ultimoDiaDelPlazo publicacionDeLaSentencia 12

/-- Si la ley rige en `dia`. `nuevaLey` es la fecha en que entra en vigor la ley de recursos hídricos que la
reemplace, si la hay (I-2901). `proyecto` es la fecha en que el Presidente presentó el suyo: la sentencia no
le da efecto sobre la vigencia. -/
def rige (nuevaLey : Option Fecha) (_proyecto : Option Fecha) (dia : Fecha) : Bool :=
  publicacionDeLaLey.noDespuesDe dia &&
    match nuevaLey with
    | none => true
    | some n => !n.noDespuesDe dia

/-- El plazo del Presidente venció el 6 de mayo de 2023. Mientras no haya una nueva ley, esta sigue rigiendo
el 25 de diciembre de 2026, haya presentado o no el proyecto. -/
theorem vencio_el_plazo_y_la_ley_rige :
    limiteDelPresidente = ⟨2023, 5, 6⟩ ∧ limiteDelPresidente.noDespuesDe ⟨2026, 12, 25⟩ = true ∧
      ∀ proyecto, rige none proyecto ⟨2026, 12, 25⟩ = true :=
  ⟨by decide, by decide, fun _ => rfl⟩

/-- Sin nueva ley, esta rige en cualquier fecha posterior a su publicación: la sentencia no fijó un día en
que caduque. -/
theorem sin_nueva_ley_no_caduca (proyecto : Option Fecha) (dia : Fecha)
    (h : publicacionDeLaLey.noDespuesDe dia = true) : rige none proyecto dia = true := by
  simp [rige, h]

/-- Desde que rige una nueva ley, esta deja de regir. -/
theorem la_nueva_ley_la_termina (n : Fecha) (proyecto : Option Fecha) :
    rige (some n) proyecto n = false := by simp [rige, Fecha.noDespuesDe]

/-! ## Plazos de las disposiciones transitorias -/

/-- `n` días de calendario después de `f`. -/
def sumarDias : Nat → Fecha → Fecha
  | 0, f => f
  | n + 1, f => sumarDias n f.siguiente

/-- Disposición Transitoria Primera (en la copia, después del Art. 163): "en el plazo de hasta trescientos
sesenta días, a partir de la promulgación de esta Ley en el Registro Oficial, procederá a revisar las
concesiones", y luego "en el plazo de hasta ciento ochenta días, contados a partir de la finalización del
plazo previsto en el inciso anterior", a resolver los expedientes. -/
def finDeLaRevision : Fecha := sumarDias 360 publicacionDeLaLey

@[inherit_doc finDeLaRevision]
def finDeLosExpedientes : Fecha := sumarDias 180 finDeLaRevision

set_option maxRecDepth 4000 in
/-- La revisión de concesiones por acaparamiento debía terminar el 1 de agosto de 2015 y los expedientes, el
28 de enero de 2016. -/
theorem fin_de_la_revision_de_concesiones :
    finDeLaRevision = ⟨2015, 8, 1⟩ ∧ finDeLosExpedientes = ⟨2016, 1, 28⟩ := by decide

/-- Disposición Transitoria Segunda (en la copia, después del Art. 163): las concesiones anteriores se
sustituyen por autorizaciones "dentro de un año prorrogable por un año más a partir de la publicación de esta
Ley en el Registro Oficial"; "Concluido el indicado plazo, los derechos de concesión de agua caducarán". -/
def finDeLaSustitucion (huboProrroga : Bool) : Fecha :=
  ultimoDiaDelPlazo publicacionDeLaLey (if huboProrroga then 24 else 12)

/-- Si una concesión anterior a la ley que nadie sustituyó ya caducó en `dia`. -/
def concesionCaducada (sustituida huboProrroga : Bool) (dia : Fecha) : Bool :=
  !sustituida && !dia.noDespuesDe (finDeLaSustitucion huboProrroga)

/-- Con o sin prórroga, ninguna concesión anterior a la ley sin sustituir vale desde el 7 de agosto de
2016. -/
theorem ninguna_concesion_sin_sustituir (prorroga : Bool) :
    concesionCaducada false prorroga ⟨2016, 8, 7⟩ = true := by cases prorroga <;> decide

/-- Disposición Transitoria Tercera (en la copia, después del Art. 163): los usos informales se regularizan
"en un plazo máximo de un año prorrogable por un año más", y "el usuario informal deberá presentar su
solicitud de regularización en un plazo de noventa días a partir de la promulgación de esta Ley en el Registro
Oficial". -/
def finParaPedirRegularizacion : Fecha := sumarDias 90 publicacionDeLaLey

set_option maxRecDepth 4000 in
/-- Un usuario informal pudo pedir la regularización hasta el 4 de noviembre de 2014. -/
theorem fin_de_la_regularizacion : finParaPedirRegularizacion = ⟨2014, 11, 4⟩ := by decide

/-- Disposición Transitoria Cuarta (en la copia, después del Art. 163): inventario de aguas superficiales "En
el plazo de hasta dos años a partir de la vigencia de esta Ley" y de las subterráneas en "hasta cinco años",
"con informes de avance del 20% anual". Avance acumulado, en porcentaje. -/
def avanceDelInventario (anios : Nat) : Nat := min 100 (20 * anios)

/-- Al ritmo de veinte por ciento anual, el inventario de aguas subterráneas se completa justo en los cinco
años. El de aguas superficiales iría en cuarenta por ciento al vencer su plazo de dos: ese ritmo solo cuadra
con el primero. -/
theorem el_avance_solo_cuadra_con_cinco_anios :
    avanceDelInventario 5 = 100 ∧ avanceDelInventario 4 < 100 ∧ avanceDelInventario 2 = 40 := by decide

/-- Disposición Transitoria Sexta (en la copia, después del Art. 163): se declara el abandono de los procesos
"que no hayan sido impulsados por más de dieciocho meses, que se contarán desde la última diligencia que se
haya practicado o desde la última solicitud hecha por cualesquiera de las partes". Cuenta la más reciente de
las dos. -/
def procesoAbandonado (ultimaDiligencia ultimaSolicitud hoy : Fecha) : Bool :=
  let ultima := if ultimaDiligencia.noDespuesDe ultimaSolicitud then ultimaSolicitud else ultimaDiligencia
  !hoy.noDespuesDe (ultimoDiaDelPlazo ultima 18)

/-- Un escrito de una de las partes evita el abandono aunque la última diligencia sea vieja. -/
example : procesoAbandonado ⟨2012, 1, 10⟩ ⟨2014, 1, 10⟩ ⟨2014, 8, 6⟩ = false ∧
    procesoAbandonado ⟨2012, 1, 10⟩ ⟨2012, 6, 10⟩ ⟨2014, 8, 6⟩ = true := by decide

/-- Disposición Transitoria Séptima (en la copia, después del Art. 163): las concesiones "otorgadas a plazo
indefinido o por el período de vida útil de la empresa, serán canceladas". El titular puede pedir una nueva
autorización "en un plazo no mayor de treinta días, que se contará a partir de la fecha de cancelación", y
mientras se tramita sigue usando el agua. -/
def puedeSeguirUsando (cancelacion : Fecha) (solicitud : Option Fecha) (resuelta : Bool) : Bool :=
  match solicitud with
  | none => false
  | some s => s.noDespuesDe (sumarDias 30 cancelacion) && !resuelta

/-- La solicitud del día treinta conserva el uso temporal; la del treinta y uno, no. -/
example : puedeSeguirUsando ⟨2015, 3, 1⟩ (some ⟨2015, 3, 31⟩) false = true ∧
    puedeSeguirUsando ⟨2015, 3, 1⟩ (some ⟨2015, 4, 1⟩) false = false := by decide

end LeyesEcuador.RecursosHidricos
