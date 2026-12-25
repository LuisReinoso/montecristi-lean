import LeyesEcuador.CodigoCivil.CivilUniones
import LeyesEcuador.Constitucion.Nacionalidad

/-!
# Hechos y actos en el exterior (LOGIDC, Arts. 7, 20, 23, 24, 33, 52, 54, 58 y 69)

Autor: Daniel Sánchez

Ante quién se inscribe lo que ocurre fuera del Ecuador, qué valor tiene un documento
extranjero y qué parejas pueden casarse ante un cónsul o registrar aquí el matrimonio
que celebraron afuera.

La ley pide cuatro vínculos distintos con el Ecuador cuando nadie en la pareja es
ecuatoriano: residencia permanente de los dos para casarse ante el cónsul (Art. 52),
residencia legal de los dos para registrar el matrimonio extranjero (Art. 54), residencia
legal de uno para homologar (Art. 20) y, en el Código Civil, domicilio de los dos
(Art. 104). Lean prueba el orden entre las tres primeras y cuándo la primera coincide con
el Código Civil.
-/

namespace LeyesEcuador.IdentidadCivil

open CodigoCivil CodigoCivil.Uniones Constitucion

/-! ## Arts. 33 y 69: ante quién se inscribe -/

inductive LugarDelHecho where
  | ecuador
  /-- Nave o aeronave ecuatoriana fuera del mar territorial o del espacio aéreo nacional. -/
  | naveEcuatoriana
  | otroPais
  deriving Repr, DecidableEq

inductive AutoridadRegistral where
  | registroCivil
  | capitan
  | consul
  deriving Repr, DecidableEq

/-- Art. 33: el nacimiento en el Ecuador se inscribe "ante la autoridad competente de la Dirección
General de Registro Civil, Identificación y Cedulación"; a bordo de una nave ecuatoriana, "ante el
respectivo capitán, quien actuará por delegación"; fuera del país, "ante los agentes diplomáticos o
consulares del Ecuador en el exterior."

Art. 69: para la defunción a bordo, "la inscripción la realizará el respectivo capitán"; las
ocurridas en el exterior "se realizarán ante los agentes diplomáticos o consulares del
Ecuador." -/
def autoridadPara : LugarDelHecho → AutoridadRegistral
  | .ecuador => .registroCivil
  | .naveEcuatoriana => .capitan
  | .otroPais => .consul

/-- Art. 33: el cónsul inscribe los nacimientos "de un hijo o hija de padre o madre ecuatorianos y sus
descendientes hasta el tercer grado de consanguinidad". `grado` es la distancia al ascendiente
ecuatoriano: el hijo está en el primero, y sus descendientes, hasta tres grados más abajo
(I-3210). -/
def consulInscribeElNacimiento (grado : Option Nat) : Bool :=
  match grado with
  | none => false
  | some g => decide (1 ≤ g ∧ g ≤ 1 + 3)

/-- Llega a las mismas generaciones que la Constitución (Art. 7, numeral 2) hace ecuatorianas por
nacimiento, con la lectura de I-21. -/
theorem consul_alcanza_a_los_ecuatorianos_por_ascendencia (g : Option Nat) :
    consulInscribeElNacimiento g = porAscendencia g := by
  cases g with
  | none => rfl
  | some n =>
    show decide (1 ≤ n ∧ n ≤ 4) = (decide (1 ≤ n) && decide (n ≤ 4))
    by_cases h1 : 1 ≤ n <;> by_cases h4 : n ≤ 4 <;> simp [h1, h4]

/-- Art. 69: el cónsul inscribe las defunciones "de personas ecuatorianas o de personas extranjeras
con residencia legal en el Ecuador". -/
def consulInscribeLaDefuncion (ecuatoriana residenciaLegal : Bool) : Bool :=
  ecuatoriana || residenciaLegal

/-- Art. 7, numeral 3.1: el Registro Civil emite "pasaportes ordinarios en territorio nacional. Los
pasaportes ordinarios en el exterior serán otorgados por el Ministerio de Relaciones Exteriores y
Movilidad Humana". -/
def pasaporteLoEmiteElRegistroCivil (enElEcuador : Bool) : Bool := enElEcuador

/-! ## Arts. 23, 24 y 58: valor de los documentos extranjeros -/

/-- Documento extranjero que se presenta para registrar un hecho o acto. -/
structure DocumentoExterior where
  /-- El país es parte del Convenio de La Haya sobre la apostilla. -/
  paisDeLaHaya : Bool
  apostillado : Bool := false
  firmaAutenticadaPorConsul : Bool := false
  certificadoPorCancilleria : Bool := false
  deriving Repr

/-- Art. 23: el certificado va "debidamente apostillado y traducido, de ser el caso." "Para los países
que no son miembros de la Convención de La Haya para la apostilla, será procedente la autenticación
de firma por parte del cónsul del Ecuador". Y: "a falta de apostilla o autenticación de firma de
cónsul ecuatoriano, se requerirá certificación del ministerio encargado de asuntos exteriores."

Art. 58: repite la regla para las uniones de hecho, "a falta de apostilla o autenticación de firma
de cónsul ecuatoriano". -/
def documentoAceptado (d : DocumentoExterior) : Bool :=
  (d.paisDeLaHaya && d.apostillado) || (!d.paisDeLaHaya && d.firmaAutenticadaPorConsul) ||
    d.certificadoPorCancilleria

/-- La firma del cónsul no reemplaza a la apostilla en un país del Convenio. -/
theorem consul_no_reemplaza_apostilla (d : DocumentoExterior) (hp : d.paisDeLaHaya = true)
    (ha : d.apostillado = false) (hc : d.certificadoPorCancilleria = false) :
    documentoAceptado d = false := by
  simp [documentoAceptado, hp, ha, hc]

/-- Quién hizo la traducción. -/
inductive Traductor where
  | autoridadExtranjera (apostillada : Bool)
  | consuladoEcuatoriano
  | notarioEcuatoriano
  deriving Repr, DecidableEq

/-- Art. 24: la traducción hecha ante autoridad extranjera "constará con la apostilla
correspondiente"; la del consulado ecuatoriano "se considerará válida"; y "la traducción practicada
ante notaria o notario ecuatoriano tendrá plena validez jurídica." -/
def traduccionValida : Traductor → Bool
  | .autoridadExtranjera a => a
  | .consuladoEcuatoriano | .notarioEcuatoriano => true

/-! ## Arts. 20, 52, 54 y 58: parejas con extranjeros -/

/-- Residencia de una persona extranjera en el Ecuador. La temporal también es legal (I-3211). -/
inductive Residencia where
  | ninguna
  | temporal
  | permanente
  deriving Repr, DecidableEq

structure Parte where
  ecuatoriana : Bool
  residencia : Residencia := .ninguna
  deriving Repr, DecidableEq

def Parte.residenteLegal (p : Parte) : Bool := p.residencia != .ninguna
def Parte.residentePermanente (p : Parte) : Bool := p.residencia == .permanente

/-- Art. 52: el matrimonio se celebra ante el cónsul "si al menos uno de los contrayentes es
ecuatoriano o entre dos extranjeros con residencia permanente en el Ecuador." -/
def consulPuedeCasar (a b : Parte) : Bool :=
  a.ecuatoriana || b.ecuatoriana || (a.residentePermanente && b.residentePermanente)

/-- Art. 54: los matrimonios celebrados ante autoridad extranjera "entre personas ecuatorianas, entre
una persona ecuatoriana y una persona extranjera o entre personas extranjeras con residencia legal
en el Ecuador, si no contravienen la Constitución de la República del Ecuador y la ley, podrán
registrarse". -/
def matrimonioExtranjeroRegistrable (a b : Parte) (contravieneLaLey : Bool) : Bool :=
  !contravieneLaLey &&
    (a.ecuatoriana || b.ecuatoriana || (a.residenteLegal && b.residenteLegal))

/-- Art. 58: las uniones de hecho efectuadas afuera siguen la misma regla y se registran "luego de la
resolución de homologación". -/
def unionExtranjeraRegistrable (a b : Parte) (contravieneLaLey homologada : Bool) : Bool :=
  matrimonioExtranjeroRegistrable a b contravieneLaLey && homologada

/-- Art. 20: para homologar, "al menos una de las partes deberá ser ciudadano ecuatoriano o
ecuatoriana o extranjera o extranjero con residencia legal en el Ecuador y no contravenir la
legislación ecuatoriana." -/
def homologable (a b : Parte) (contravieneLaLey : Bool) : Bool :=
  !contravieneLaLey &&
    (a.ecuatoriana || b.ecuatoriana || a.residenteLegal || b.residenteLegal)

/-- Toda pareja que el cónsul puede casar puede también registrar su matrimonio extranjero, y toda la
que puede registrarlo cumple el Art. 20, si el acto no contraviene la ley. -/
theorem del_mas_estricto_al_menos (a b : Parte) :
    (consulPuedeCasar a b = true → matrimonioExtranjeroRegistrable a b false = true) ∧
      (matrimonioExtranjeroRegistrable a b false = true → homologable a b false = true) := by
  rcases a with ⟨ea, ra⟩
  rcases b with ⟨eb, rb⟩
  cases ea <;> cases eb <;> cases ra <;> cases rb <;> decide

/-- Los tres requisitos son distintos: dos residentes temporales registran su matrimonio extranjero
pero no se casan ante el cónsul; si solo uno reside aquí, el Art. 20 se cumple y el Art. 54
no. -/
example :
    consulPuedeCasar ⟨false, .temporal⟩ ⟨false, .temporal⟩ = false ∧
    matrimonioExtranjeroRegistrable ⟨false, .temporal⟩ ⟨false, .temporal⟩ false = true ∧
    matrimonioExtranjeroRegistrable ⟨false, .permanente⟩ ⟨false, .ninguna⟩ false = false ∧
    homologable ⟨false, .permanente⟩ ⟨false, .ninguna⟩ false = true := by decide

/-- La pareja como la describe el Código Civil; `domiciliados` dice si los dos extranjeros tienen su
domicilio en el Ecuador. -/
def comoPareja (a b : Parte) (domiciliados : Bool) : Pareja :=
  if a.ecuatoriana && b.ecuatoriana then .dosEcuatorianos
  else if a.ecuatoriana || b.ecuatoriana then .ecuatorianoYExtranjero
  else .dosExtranjeros domiciliados

/-- El Art. 52 y el Art. 104 del Código Civil dan la misma respuesta si domiciliados y residentes
permanentes son las mismas personas. -/
theorem coincide_con_el_codigo_civil (a b : Parte) :
    agenteEcuatorianoPuedeCasar
        (comoPareja a b (a.residentePermanente && b.residentePermanente)) =
      consulPuedeCasar a b := by
  rcases a with ⟨ea, ra⟩
  rcases b with ⟨eb, rb⟩
  cases ea <;> cases eb <;> cases ra <;> cases rb <;> decide

/-- Si no lo son, chocan: dos extranjeros domiciliados aquí con residencia temporal se casan ante el
cónsul según el Código Civil y no según el Art. 52. -/
theorem domiciliados_sin_residencia_permanente :
    agenteEcuatorianoPuedeCasar (comoPareja ⟨false, .temporal⟩ ⟨false, .temporal⟩ true) = true ∧
      consulPuedeCasar ⟨false, .temporal⟩ ⟨false, .temporal⟩ = false := by decide

end LeyesEcuador.IdentidadCivil
