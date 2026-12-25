import LeyesEcuador.Ninez.ConaJuzgamiento

/-!
# Medidas cautelares y trámite del proceso de adolescentes (Código de la Niñez y Adolescencia, Arts. 321 a 363-D)

Autor: Daniel Sánchez

Cuándo cabe privar de la libertad (Arts. 321, 324, 325, 328 y 329), qué hace el fiscal con una
persona aprehendida (Art. 327), los delitos conexos (Art. 334-B), el trastorno mental (Art. 342-B),
el momento de pedir mediación (Art. 348-B) y la libertad tras una sentencia que ratifica la
inocencia (Art. 360).
-/

namespace LeyesEcuador.Ninez

/-! ## Arts. 321 a 329: privación de libertad como último recurso -/

/-- Medidas cautelares personales del Art. 324. -/
inductive MedidaCautelar where
  | permanenciaEnElDomicilio
  | cuidadoDeUnaPersonaOEntidad
  | presentacionPeriodica
  | prohibicionDeAusentarse
  | prohibicionDeConcurrir
  | prohibicionDeComunicarse
  | privacionDeLibertad
  deriving Repr, DecidableEq

/-- Art. 324: el juez puede ordenar las siete medidas de la lista; la de comunicarse con ciertas
personas, "siempre que ello no afecte su derecho al medio familiar y a una adecuada defensa"; y "La
privación de libertad, en los casos excepcionales que se señalan en los artículos siguientes." Art.
321: esta "sólo se dispondrá como último recurso, por orden escrita del Juez competente". Art. 323:
"Se prohíbe imponer medidas cautelares no previstas en este Código." -/
def medidaCautelarProcede (m : MedidaCautelar) (afectaFamiliaODefensa casoPrevisto ultimoRecurso ordenEscrita : Bool) :
    Bool :=
  match m with
  | .prohibicionDeComunicarse => !afectaFamiliaODefensa
  | .privacionDeLibertad => casoPrevisto && ultimoRecurso && ordenEscrita
  | _ => true

/-- Si otra medida basta, no hay privación de libertad. -/
theorem sin_ultimo_recurso_no_hay_privacion (a c o : Bool) :
    medidaCautelarProcede .privacionDeLibertad a c false o = false := by
  cases c <;> rfl

/-- Art. 325: la detención va "por orden escrita y motivada de Juez competente"; "Se prohíbe
cualquier forma de incomunicación de un adolescente privado de la libertad"; y hay que verificar la
edad, con la presunción del Art. 5 en la duda. -/
structure PrivacionDeLibertad where
  ordenEscritaYMotivada : Bool
  enCentroDeAdolescentes : Bool
  incomunicado : Bool
  edadVerificadaOPresumida : Bool
  deriving Repr

def cumpleArt325 (p : PrivacionDeLibertad) : Bool :=
  p.ordenEscritaYMotivada && p.enCentroDeAdolescentes && !p.incomunicado && p.edadVerificadaOPresumida

theorem incomunicacion_prohibida (o c e : Bool) : cumpleArt325 ⟨o, c, true, e⟩ = false := by
  cases o <;> cases c <;> rfl

/-- Para qué se pide una detención. -/
inductive FinDeLaDetencion where
  | investigar
  | asegurarComparecencia
  deriving Repr, DecidableEq

/-- Art. 328: el juez puede ordenar la detención "hasta por veinticuatro horas, de un adolescente
contra el cual haya presunciones fundadas de responsabilidad", si la pide el fiscal y la presencia
del adolescente es imprescindible para investigar una infracción de acción pública. Art. 329:
también "para asegurar su comparecencia a la audiencia de juzgamiento." Las dos las pide el fiscal.
-/
def detencionJudicialProcede (f : FinDeLaDetencion) (loPideElFiscal presuncionesFundadas accionPublica
    presenciaImprescindible : Bool) (horas : Nat) : Bool :=
  loPideElFiscal && detencionDeAdolescenteValida horas &&
    match f with
    | .investigar => presuncionesFundadas && accionPublica && presenciaImprescindible
    | .asegurarComparecencia => true

inductive DecisionDelFiscal where
  | libertadInmediata
  | trasladoASaludEInvestigacion
  | continuaElTramite
  deriving Repr, DecidableEq

/-- Art. 327: "Si el detenido muestra señales de maltrato físico, el Fiscal dispondrá su traslado a
un establecimiento de salud". Y si el hecho no está tipificado, "el Fiscal lo pondrá inmediatamente
en libertad." Puede tomar las dos decisiones. -/
def decisionesDelFiscal (maltrato tipificado : Bool) : List DecisionDelFiscal :=
  (if maltrato then [.trasladoASaludEInvestigacion] else []) ++
    (if tipificado then [.continuaElTramite] else [.libertadInmediata])

/-! ## Arts. 334-B, 342-B y 348-B -/

/-- Art. 334-B: con delitos conexos "se impondrá la medida socioeducativa del delito más grave."
Pena máxima, en días, del delito que cuenta: las penas no se suman. -/
def penaQueCuentaEnConexos (penas : List Nat) : Nat := penas.foldl max 0

example : penaQueCuentaEnConexos [COIP.anios 3, COIP.anios 7, COIP.anios 5] = COIP.anios 7 := by decide

/-- Lo que corresponde a quien cometió el hecho con un trastorno mental. -/
inductive Respuesta where
  | medidaSocioeducativa
  | medidaDeSeguridad
  deriving Repr, DecidableEq

/-- Art. 342-B: quien "padezca trastorno mental permanente o transitorio y cometa una infracción, no
será responsable penalmente", y el juez dicta "una medida de seguridad proporcional, previo informe
psiquiátrico". `none` si falta ese informe. -/
def respuestaAlHecho (trastornoMental informePsiquiatrico : Bool) : Option Respuesta :=
  if !trastornoMental then some .medidaSocioeducativa
  else if informePsiquiatrico then some .medidaDeSeguridad
  else none

/-- Art. 348-B: la mediación se pide "En cualquier momento hasta antes de la conclusión de la etapa
de instrucción". `dia` cuenta desde el inicio de la instrucción. -/
def pedidoDeMediacionATiempo (dia : Nat) (flagrante : Bool) (vinculacion : Option Nat) : Bool :=
  decide (dia < finDeLaInstruccion flagrante vinculacion)

/-- El último día de una instrucción ordinaria ya es tarde. -/
example : pedidoDeMediacionATiempo 44 false none = true ∧ pedidoDeMediacionATiempo 45 false none = false := by
  decide

/-! ## Arts. 350, 360 y 363-D -/

/-- Art. 350: si se cumplen las obligaciones acordadas, "el Fiscal solicitará al Juez el archivo de
la causa, caso contrario pedirá que se continúe con el proceso de juzgamiento." -/
def seArchiva (cumplioLasObligaciones : Bool) : Bool := cumplioLasObligaciones

/-- Art. 360, numeral 4: ratificada la inocencia, el juez dispone "su inmediata libertad si está
privado de ella", y "La orden de libertad procederá inmediatamente incluso si no se ha ejecutoriado
la sentencia o se interponen recursos." -/
def saleLibre (inocenciaRatificada : Bool) (_ejecutoriada _hayRecurso : Bool) : Bool := inocenciaRatificada

/-- El recurso de la fiscalía no demora la libertad. -/
theorem recurso_no_demora_la_libertad (e r : Bool) : saleLibre true e r = true := rfl

/-- Art. 363-D, numeral 8: "En ningún caso la modalidad del pago de la reparación monetaria puede
llevar al adolescente o a su representante legal a una situación económica que le impida su digna
subsistencia." Cuota mensual máxima, con lo que hace falta para subsistir. -/
def cuotaDeReparacionValida (ingreso subsistencia cuota : Nat) : Bool := decide (cuota + subsistencia ≤ ingreso)

/-- Quien no gana más que lo necesario para vivir no puede recibir una cuota mayor que cero. -/
theorem sin_margen_sin_cuota {i s c : Nat} (hs : i ≤ s) (h : cuotaDeReparacionValida i s c = true) : c = 0 := by
  simp only [cuotaDeReparacionValida, decide_eq_true_eq] at h
  omega

/-! ## Arts. 367 y 392 -/

/-- Art. 392: "Cumplidas las medidas socioeducativas impuestas, este registro será eliminado." -/
def seConservaElRegistro (medidasCumplidas : Bool) : Bool := !medidasCumplidas

/-- Art. 367: el juez del adolescente infractor es competente para "todas las contravenciones
cometidas por adolescentes, incluidas las de tránsito terrestre." -/
def conoceElJuezDeAdolescentes (edadAlCometerla : Nat) (_deTransito : Bool) : Bool := esAdolescente edadAlCometerla

end LeyesEcuador.Ninez
