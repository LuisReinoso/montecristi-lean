import LeyesEcuador.LeyCompanias.CompaniasAdministracionYControl
import LeyesEcuador.LeyCompanias.CompaniasDisolucionYLiquidacion

/-!
# Personalidad jurídica y compañías en formación (Ley de Compañías, Arts. 3, 6, 8, 10, 15, 17, 17B, 18, 21, 23, 25, 29, 29.1, 30, 31, 34, 35 y 204)

Autor: Daniel Sánchez

Cuándo obliga a la compañía un acto fuera de su objeto, cuándo tiene que
domiciliarse una compañía extranjera, qué participaciones recibe quien aporta
un bien hipotecado, el derecho a la información del socio, el levantamiento
del velo societario y lo que pasa antes de la inscripción.

Los días sin más son de calendario, el término va en días hábiles y los meses y
años son completos (I-1227). El modelo recibe los días y meses ya contados.
-/

namespace LeyesEcuador.LeyCompanias

/-! ## Actos fuera del objeto social (Art. 3) -/

/-- Art. 3: "La compañía quedará obligada frente a terceros de buena fe por todos
los actos o contratos ejecutados o celebrados por sus administradores, aun
cuando tales actos o contratos excedan los límites determinados por su objeto
social o de las funciones del respectivo representante legal". Y "Como excepción, la compañía no quedará obligada por dichos actos o
contratos si ella demuestra que el tercero conocía que el acto o contrato
excedía los límites fijados por su objeto social o los límites fijados para el
ejercicio de sus funciones". -/
def obligaALaCompania (excedeElObjeto excedeLasFunciones demuestraQueElTerceroLoSabia : Bool) :
    Bool :=
  !((excedeElObjeto || excedeLasFunciones) && demuestraQueElTerceroLoSabia)

/-- Dentro del objeto y de las funciones, el conocimiento del tercero no cambia nada. -/
theorem dentro_de_los_limites_siempre_obliga (s : Bool) :
    obligaALaCompania false false s = true := rfl

/-- Fuera del objeto o de las funciones, la compañía queda obligada mientras no pruebe que el
tercero lo sabía. -/
theorem sin_prueba_obliga (e f : Bool) : obligaALaCompania e f false = true := by
  cases e <;> cases f <;> rfl

/-! ## Compañías extranjeras (Arts. 6, 8 y 23) -/

/-- Lo que hace en el Ecuador una compañía extranjera. -/
structure ActividadExtranjera where
  ejecutaObrasPublicas : Bool
  prestaServiciosPublicos : Bool
  explotaRecursosNaturales : Bool
  /-- Tiene acciones o participaciones en compañías ecuatorianas. -/
  tieneAccionesEnEcuador : Bool
  /-- Su propio capital está representado solo por títulos nominativos. -/
  capitalNominativo : Bool
  otraActividadEmpresarial : Bool

/-- Art. 6: "si las actividades que una compañía extranjera va a ejercer en el
Ecuador implicaren la ejecución de obras públicas, la prestación de servicios
públicos o la explotación de recursos naturales del país, estará obligada a
establecerse en él". -/
def debeEstablecerseEnElPais (a : ActividadExtranjera) : Bool :=
  a.ejecutaObrasPublicas || a.prestaServiciosPublicos || a.explotaRecursosNaturales

/-- Art. 6: las que tuvieren acciones o participaciones en compañías ecuatorianas
"pero que no ejercieren ninguna otra actividad empresarial en el país, ni
habitual ni ocasionalmente, no serán consideradas con establecimientos
permanentes en el país", si sus capitales "estuvieren representados únicamente
por acciones o participaciones nominativas". -/
def soloInversionistaSinEstablecimiento (a : ActividadExtranjera) : Bool :=
  a.tieneAccionesEnEcuador && a.capitalNominativo && !a.otraActividadEmpresarial &&
    !debeEstablecerseEnElPais a

/-- Ninguna compañía está a la vez obligada a establecerse y exenta. -/
theorem exenta_no_se_establece (a : ActividadExtranjera)
    (h : soloInversionistaSinEstablecimiento a = true) : debeEstablecerseEnElPais a = false := by
  simp only [soloInversionistaSinEstablecimiento, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- Art. 6: "deberán domiciliarse en el Ecuador antes de la celebración del
contrato correspondiente. El incumplimiento de esta obligación determinará la
nulidad del contrato respectivo." -/
def contratoDeExtranjeraNulo (a : ActividadExtranjera) (domiciliadaAntesDelContrato : Bool) :
    Bool :=
  debeEstablecerseEnElPais a && !domiciliadaAntesDelContrato

/-- Art. 8: quien ejecutó los actos puede pedir la suspensión del juicio hasta
probar que la compañía tiene apoderado, pero "Si no produjeren esa prueba en el
perentorio término de tres días, continuará con ellas el juicio." Días hábiles
(I-1227). -/
def juicioContinuaConElEjecutor (diasHabiles : Nat) (probada : Bool) : Bool :=
  !probada && decide (3 < diasHabiles)

example : juicioContinuaConElEjecutor 3 false = false := by decide
example : juicioContinuaConElEjecutor 4 false = true := by decide
example : juicioContinuaConElEjecutor 4 true = false := by decide

/-- Art. 23: las compañías extranjeras sujetas a vigilancia "deberán enviar a
ésta, en el primer cuatrimestre de cada año" los estados financieros de su
sucursal. Es el mismo plazo del Art. 20 (`informacionAnualATiempo`), pero sin
la salvedad de otro período aprobado. -/
def informacionDeExtranjeraATiempo (mes : Nat) : Bool := informacionAnualATiempo mes

example : informacionDeExtranjeraATiempo 4 = true := by decide
example : informacionDeExtranjeraATiempo 5 = false := by decide

/-! ## Aportes de bienes (Art. 10) -/

/-- Art. 10: "Si para la transferencia de los bienes fuere necesaria la
inscripción en el Registro de la Propiedad, ésta se hará con posterioridad a la
inscripción de la escritura pública de constitución o de aumento de capital en
el Registro Mercantil o en el Registro de Sociedades, en su caso, en el plazo
perentorio de 180 días contados desde la respectiva inscripción." -/
def aporteInscritoATiempo (diasDesdeLaInscripcionMercantil : Nat) : Bool :=
  decide (diasDesdeLaInscripcionMercantil ≤ 180)

/-- Art. 10: cuando se aportan bienes hipotecados o prendados "el aportante
recibirá participaciones o acciones solamente por la diferencia entre el valor
del bien aportado y el monto al que ascienda la obligación hipotecaria o
prendaria." Con hipoteca abierta, la deuda es "el monto del total de las
obligaciones que el aportante tenga con el titular de la hipoteca al momento de
realizarse el aumento." -/
def valorAcreditadoPorBienGravado (valorDelBien obligacionGarantizada : Nat) : Nat :=
  valorDelBien - obligacionGarantizada

/-- Lo que recibe el aportante más lo que asume la compañía es el valor del
bien, si el bien cubre la deuda. -/
theorem acreditado_mas_deuda (v d : Nat) (h : d ≤ v) :
    valorAcreditadoPorBienGravado v d + d = v := by
  simp only [valorAcreditadoPorBienGravado]
  omega

/-- Un inmueble de US$ 100.000 con hipoteca de US$ 60.000 da participaciones por
US$ 40.000. -/
example : valorAcreditadoPorBienGravado (usd 100000) (usd 60000) = usd 40000 := by decide

/-! ## Derecho a la información (Art. 15) -/

/-- Art. 15: sobre estados financieros, informes, actas y lista de socios, "El
derecho de acceso a la información previsto en este inciso será ilimitado, y no
podrá denegarse bajo ningún concepto." La demás documentación puede negarse por
"razones objetivas", salvo que el pedido "esté apoyada por socios o accionistas
que representen, al menos, el cincuenta por ciento del capital social. Los
estatutos podrán fijar un porcentaje menor, siempre que sea superior al
veinticinco por ciento del capital social." `porcentajeEstatutario` es el que
fijó el estatuto, si lo hizo. -/
def porcentajeQueImpideNegar (porcentajeEstatutario : Option Nat) : Nat :=
  match porcentajeEstatutario with
  | some p => if 25 < p && p < 50 then p else 50
  | none => 50

def informacionPuedeNegarse (documentoDelPrimerInciso razonesObjetivas : Bool)
    (porcentajeEstatutario : Option Nat) (capitalQueApoya capitalSocial : Nat) : Bool :=
  !documentoDelPrimerInciso && razonesObjetivas &&
    decide (capitalQueApoya * 100 <
      capitalSocial * porcentajeQueImpideNegar porcentajeEstatutario)

/-- Los estados financieros nunca se niegan. -/
theorem estados_financieros_no_se_niegan (r : Bool) (p : Option Nat) (c k : Nat) :
    informacionPuedeNegarse true r p c k = false := rfl

/-- El estatuto nunca baja el porcentaje a veinticinco o menos ni lo sube de
cincuenta. -/
theorem porcentaje_entre_26_y_50 (p : Option Nat) :
    25 < porcentajeQueImpideNegar p ∧ porcentajeQueImpideNegar p ≤ 50 := by
  cases p with
  | none => decide
  | some n =>
    simp only [porcentajeQueImpideNegar, Bool.and_eq_true, decide_eq_true_eq]
    split <;> omega

example : informacionPuedeNegarse false true none 49 100 = true := by decide
example : informacionPuedeNegarse false true none 50 100 = false := by decide
example : informacionPuedeNegarse false true (some 30) 30 100 = false := by decide
/-- Un estatuto que fija el 25 % no vale: rige el 50 %. -/
example : informacionPuedeNegarse false true (some 25) 30 100 = true := by decide

/-! ## Levantamiento del velo societario (Arts. 17 y 17B) -/

/-- Quién podría ordenar el levantamiento del velo. -/
inductive ViaDelVelo where
  | sentencia
  | laudo
  | medidaCautelar
  | actoAdministrativo
  deriving Repr, DecidableEq

/-- Art. 17: "El levantamiento del velo societario solamente podrá ser dispuesto
mediante sentencia judicial o, cuando correspondiere, a través de laudo
arbitral. Por consiguiente, las autoridades administrativas de cualquier
naturaleza no podrán ordenarla en ningún caso, sin excepción." Tampoco "como una
medida cautelar dispuesta por un juez". -/
def viaValidaParaElVelo : ViaDelVelo → Bool
  | .sentencia => true
  | .laudo => true
  | .medidaCautelar => false
  | .actoAdministrativo => false

/-- Art. 17: la separación entre la compañía y sus socios no tiene lugar "cuando
se comprobare que la compañía fue utilizada en fraude a la ley o con fines
abusivos en perjuicio de terceros". El fraude y el abuso los comprueba el juez
o el árbitro. -/
def personalidadSeparada (fraudeOAbusoComprobado : Bool) (via : ViaDelVelo) : Bool :=
  !(fraudeOAbusoComprobado && viaValidaParaElVelo via)

/-- Un acto administrativo nunca quita la separación. -/
theorem administracion_no_levanta_el_velo (f : Bool) :
    personalidadSeparada f .actoAdministrativo = true := by
  cases f <;> rfl

/-- Art. 17B: "La acción de levantamiento del velo societario prescribirá en seis
años, contados a partir del acto correspondiente si hubiere sido uno solo, o del
último de ellos, si hubieren sido varios." `hoy` y las fechas de los actos van en
años completos desde un mismo origen (I-1227). -/
def accionDelVeloPrescrita (aniosDeLosActos : List Nat) (hoy : Nat) : Bool :=
  decide (aniosDeLosActos.foldl max 0 + 6 ≤ hoy)

/-- Art. 17B: la acción es "de carácter subsidiario, por lo que su aplicación
resultará improcedente si existe alguna otra vía directa para sancionar,
enmendar o corregir el abuso o el daño". Y "podrá ser interpuesta aun cuando una
sociedad mercantil se encontrare en liquidación": el estado de la compañía no
entra en la cuenta. -/
def accionDelVeloProcede (otraViaDirecta : Bool) (aniosDeLosActos : List Nat) (hoy : Nat) :
    Bool :=
  !otraViaDirecta && !accionDelVeloPrescrita aniosDeLosActos hoy

/-- Con actos en los años 0 y 4, la acción prescribe en el 10 y no en el 6. -/
example : accionDelVeloPrescrita [0, 4] 9 = false := by decide
example : accionDelVeloPrescrita [0, 4] 10 = true := by decide
example : accionDelVeloPrescrita [0] 6 = true := by decide

/-! ## Registro y control (Arts. 18, 21 y 25) -/

/-- Art. 18: la multa a los funcionarios del Registro Mercantil que no remitan las
copias "no podrá exceder del monto fijado en el Art. 457 de esta Ley. De
producirse reincidencia el Superintendente podrá solicitar al Consejo de la
Judicatura la destitución del funcionario." -/
def multaAlRegistradorValida (anio multa : Nat) : Bool := multaDentroDelTope anio multa

example : multaAlRegistradorValida 2026 (usd 5784) = true := by decide

/-- Art. 21: las transferencias de acciones y participaciones se comunican a la
Superintendencia "dentro de los ocho días posteriores a la inscripción en los
libros correspondientes." -/
def transferenciaComunicadaATiempo (diasDesdeLaInscripcion : Nat) : Bool :=
  decide (diasDesdeLaInscripcion ≤ 8)

/-- Art. 25: los estados financieros que pide el Superintendente "deberán ser
entregados dentro de los quince días siguientes al mandato del Superintendente,
salvo que la compañía, por razones justificadas, hubiere obtenido prórroga del
plazo, caso contrario podrá aplicar la multa establecida en el artículo 457."
`prorroga` son los días que se añadieron. -/
def multaPorNoEntregarEstados (diasDesdeElMandato prorroga : Nat) : Bool :=
  decide (15 + prorroga < diasDesdeElMandato)

example : multaPorNoEntregarEstados 15 0 = false := by decide
example : multaPorNoEntregarEstados 16 0 = true := by decide
example : multaPorNoEntregarEstados 16 10 = false := by decide

/-! ## Compañía en formación (Arts. 29, 29.1, 30 y 204) -/

/-- Situación de una compañía según su documento y su inscripción. -/
inductive EstadoDeLaCompania where
  | sinDocumento
  | enFormacion
  | constituida
  deriving Repr, DecidableEq

/-- Art. 29: "La compañía será considerada en formación cuando su documento
constitutivo se hubiere celebrado o ejecutado de conformidad con esta Ley, pero
no se hubiere inscrito en el Registro Mercantil". La SAS se inscribe en el
Registro de Sociedades de la Superintendencia. -/
def estadoDeLaCompania (documentoCelebrado inscrita : Bool) : EstadoDeLaCompania :=
  if documentoCelebrado then (if inscrita then .constituida else .enFormacion)
  else .sinDocumento

/-- Art. 29.1: "Si dentro de los tres meses posteriores al otorgamiento del
documento constitutivo éste no se hubiere inscrito, cualquier socio o accionista
podrá separarse de la compañía en formación." -/
def puedeSepararseDeLaEnFormacion (mesesDesdeElOtorgamiento : Nat) (inscrita : Bool) : Bool :=
  !inscrita && decide (3 ≤ mesesDesdeElOtorgamiento)

/-- Art. 29.1: "La separación surtirá efectos después de los quince días
posteriores a la notificación." Desde entonces el documento constitutivo
"quedará terminado de pleno derecho". -/
def documentoTerminadoPorSeparacion (diasDesdeLaNotificacion : Nat) : Bool :=
  decide (15 < diasDesdeLaNotificacion)

example : puedeSepararseDeLaEnFormacion 2 false = false := by decide
example : puedeSepararseDeLaEnFormacion 3 false = true := by decide
example : documentoTerminadoPorSeparacion 15 = false := by decide

/-- Art. 30: los que contrataren a nombre de una compañía en formación responden
personal, solidaria e ilimitadamente, pero "la responsabilidad solidaria de
quienes contrataren o actuaren a nombre de compañías en formación cesará si
tales actos o contratos son ratificados por parte de la compañía", con
"previa resolución de la respectiva junta general o asamblea, en su caso, dentro
del plazo improrrogable de tres meses contados desde la inscripción registral de
la compañía." `mesesHastaRatificar` es `none` si no se ratificó. Vale la
ratificación hecha hasta el día en que se cumplen los tres meses. El mes empezado cuenta
como mes entero (I-1227): tres meses y veinte días son cuatro. -/
def respondeQuienContrato (mesesHastaRatificar : Option Nat) (aprobadaPorLaJunta : Bool) :
    Bool :=
  match mesesHastaRatificar with
  | some m => !(aprobadaPorLaJunta && decide (m ≤ 3))
  | none => true

example : respondeQuienContrato (some 3) true = false := by decide
example : respondeQuienContrato (some 4) true = true := by decide
example : respondeQuienContrato (some 1) false = true := by decide

/-- Art. 204, para la anónima: los actos de la constitución "se reputan actos de
la compañía, y la obligan siempre que ésta los ratifique expresamente. En caso
contrario responderán por ellos los fundadores y promotores, solidaria e
ilimitadamente." -/
def respondenLosFundadores (ratificadosExpresamente : Bool) : Bool := !ratificadosExpresamente

/-- Quien ratifica en el plazo del Art. 30 libera también a los fundadores en
el Art. 204; sin ratificación, los dos artículos los dejan obligados. -/
theorem sin_ratificacion_responden (j : Bool) :
    respondeQuienContrato none j = true ∧ respondenLosFundadores false = true := ⟨rfl, rfl⟩

/-- Art. 30: si el patrimonio social, "sumado al importe de los gastos
indispensables para la inscripción de la compañía o de las obligaciones
contraídas debidamente ratificadas, fuese inferior a la cifra del capital, los
socios o accionistas estarán obligados a cubrir la diferencia." -/
def diferenciaQueCubrenLosSocios (capital patrimonio gastosYObligaciones : Nat) : Nat :=
  capital - (patrimonio + gastosYObligaciones)

/-- Cubierta la diferencia, la suma llega al menos al capital. -/
theorem diferencia_completa_el_capital (c p g : Nat) :
    c ≤ p + g + diferenciaQueCubrenLosSocios c p g := by
  simp only [diferenciaQueCubrenLosSocios]
  omega

example : diferenciaQueCubrenLosSocios (usd 1000) (usd 700) (usd 200) = usd 100 := by decide

/-! ## Acreedores del socio (Art. 31) -/

/-- Lo que tiene el socio en la compañía y el acreedor quiere embargar. -/
inductive BienDelSocio where
  | acciones
  | participaciones (prendadas consentimientoUnanime : Bool)
  | cuotasDeInteresDeLaColectiva
  | dividendos
  deriving Repr, DecidableEq

/-- Art. 31: "Son susceptibles de embargo las acciones y, exclusivamente cuando
estén prendadas, las participaciones que correspondan al socio en el capital
social, siempre que la prenda de las participaciones sociales hubiera sido
autorizada con el consentimiento unánime del capital social de la compañía de
responsabilidad limitada." Y "No son embargables las cuotas de interés en que se
divide el capital social de la compañía en nombre colectivo; en cambio sí lo son
los créditos que correspondan a los accionistas y socios de cualquier compañía
por concepto de dividendos." -/
def embargable : BienDelSocio → Bool
  | .acciones => true
  | .participaciones prendadas unanime => prendadas && unanime
  | .cuotasDeInteresDeLaColectiva => false
  | .dividendos => true

example : embargable (.participaciones true false) = false := rfl

/-- Art. 31: en el remate, al consocio "se adjudicarán a dicho consocio tales
participaciones o acciones, siempre que su postura lucre igual o mejor que la de
un extraño." Con posturas iguales gana el consocio. -/
def ganaElConsocio (posturaDelConsocio : Option Nat) (mejorPosturaExtrana : Nat) : Bool :=
  match posturaDelConsocio with
  | some p => decide (mejorPosturaExtrana ≤ p)
  | none => false

example : ganaElConsocio (some 100) 100 = true := by decide
example : ganaElConsocio (some 99) 100 = false := by decide

/-! ## Convalidación (Arts. 34 y 35) -/

/-- Los vicios que el Art. 35 declara insubsanables. -/
structure ViciosDelActo where
  causaUObjetoIlicito : Bool
  tiendeAlMonopolio : Bool
  faltaEscrituraExigida : Bool
  incapacesOProhibidos : Bool
  especie : Especie
  sociosAlConstituir : Nat

/-- Art. 35: "No cabe subsanación ni convalidación en los siguientes casos: a) Si la
compañía no tiene una causa y un objeto reales y lícitos". También "b) En las
compañías que tiendan al monopolio, de cualquier clase que fueren", si falta la
escritura pública exigida o intervinieron incapaces o personas con prohibición, y
"d) Si la compañía se hubiere constituido con un número de socios inferior al
mínimo señalado por la Ley para cada especie." El mínimo es `minimoDeSocios`. -/
def convalidable (v : ViciosDelActo) : Bool :=
  !v.causaUObjetoIlicito && !v.tiendeAlMonopolio && !v.faltaEscrituraExigida &&
    !v.incapacesOProhibidos && decide (minimoDeSocios v.especie ≤ v.sociosAlConstituir)

/-- Art. 34: si se subsana, "la convalidación se entenderá realizada desde la
misma fecha de la escritura convalidada." Fecha desde la que vale el acto. -/
def fechaDelActoConvalidado (v : ViciosDelActo) (fechaDeLaEscritura : Nat) : Option Nat :=
  if convalidable v then some fechaDeLaEscritura else none

/-- Una comandita simple de un solo socio no se convalida; una anónima de un
solo accionista sí. -/
example : convalidable ⟨false, false, false, false, .comanditaSimple, 1⟩ = false := by decide
example : fechaDelActoConvalidado ⟨false, false, false, false, .anonima, 1⟩ 100 = some 100 := by
  decide

end LeyesEcuador.LeyCompanias
