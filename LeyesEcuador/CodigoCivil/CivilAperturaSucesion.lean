import LeyesEcuador.CodigoCivil.CivilPreliminar
import LeyesEcuador.CodigoCivil.CivilSucesionReglas

/-!
# Apertura de la sucesión, incapacidades e indignidades (Código Civil, Arts. 993 a 1014)

Autor: Daniel Sánchez

> Art. 1004: "Será capaz y digna de suceder toda persona a quien la ley no haya declarado incapaz o indigna."

Los montos están en centavos y se redondean hacia abajo (I-01). Los plazos de años se cuentan en meses
completos (I-1505). El efecto de la indignidad declarada está en el módulo de reglas de la sucesión (Arts. 1015
a 1019).

Lean prueba que el acervo líquido y las deducciones suman el acervo cuando este alcanza (Art. 1001), que quienes
mueren en un mismo acontecimiento sin orden conocido no se heredan (Art. 1000) y que el testador puede
favorecer a su confesor hasta lo que le tocaría por ley (Art. 1007).
-/

namespace LeyesEcuador.CodigoCivil.AperturaSucesion

open LeyesEcuador.CodigoCivil

/-! ## Arts. 993 y 996: herencias y legados -/

/-- Lo que se deja. -/
inductive Asignacion where
  | todosLosBienes
  /-- Mitad, tercio, quinto: numerador y denominador. -/
  | cuota (num den : Nat)
  /-- Tal caballo, tal casa. -/
  | especieCierta
  /-- Un caballo, cuarenta quintales de trigo, una suma de dinero. -/
  | generoIndeterminado (cantidad : Nat)
  deriving DecidableEq, Repr

/-- Art. 993: "El título es universal cuando se sucede al difunto en todos sus bienes, derechos y obligaciones transmisibles, o en una
cuota de ellos, como la mitad, tercio o quinto." Es singular si se sucede "en una o más especies o cuerpos ciertos" o de cierto
género. -/
def esTituloUniversal : Asignacion → Bool
  | .todosLosBienes | .cuota _ _ => true
  | .especieCierta | .generoIndeterminado _ => false

inductive Asignatario where
  | heredero
  | legatario
  deriving DecidableEq, Repr

/-- Art. 996: "Las asignaciones a título universal se llaman herencias, y las asignaciones a título singular legados. El asignatario de
herencia se llama heredero, y el asignatario de legado, legatario." Decide la clase de asignación, no su valor. -/
def asignatario (a : Asignacion) : Asignatario := if esTituloUniversal a then .heredero else .legatario

example : asignatario (.cuota 1 5) = .heredero ∧ asignatario .especieCierta = .legatario := by decide

/-! ## Arts. 998 a 1000: delación, transmisión y comurientes -/

/-- Cómo se llama al asignatario. Días numerados. -/
inductive Llamamiento where
  | puro
  /-- Condición; día en que se cumple, si se cumplió. -/
  | condicional (cumplida : Option Nat)
  /-- Condición de no hacer algo que depende de su voluntad: si dio caución de restituir, si el testador dejó la cosa a otro mientras
  penda, y día en que la condición se tiene por cumplida. -/
  | condicionDeNoHacer (dioCaucion deOtroMientrasPenda : Bool) (cumplida : Option Nat)
  deriving DecidableEq, Repr

/-- Art. 998: se defiere "en el momento de fallecer la persona de cuya sucesión se trata, si el heredero o legatario no es llamado
condicionalmente; o en el momento de cumplirse la condición, si el llamamiento es condicional." Si la condición es de no hacer
algo que dependa "de la sola voluntad del asignatario", se defiere a la muerte dando "caución suficiente de restituir la cosa";
no tiene lugar si el testador dispuso que entre tanto "pertenezca a otro asignatario la cosa asignada." Sin caución rige la regla
general: se defiere al cumplirse la condición. -/
def diaDeLaDelacion (muerte : Nat) : Llamamiento → Option Nat
  | .puro => some muerte
  | .condicional c => c.map (max muerte)
  | .condicionDeNoHacer caucion deOtro c =>
    if caucion && !deOtro then some muerte else c.map (max muerte)

example : diaDeLaDelacion 100 (.condicional (some 150)) = some 150 ∧ diaDeLaDelacion 100 (.condicional none) = none ∧
    diaDeLaDelacion 100 (.condicionDeNoHacer true false none) = some 100 ∧
    diaDeLaDelacion 100 (.condicionDeNoHacer true true none) = none ∧
    diaDeLaDelacion 100 (.condicionDeNoHacer false false (some 150)) = some 150 := by decide

/-- Art. 999: el que muere "antes de haber aceptado o repudiado la herencia o legado que se le ha deferido, transmite a sus herederos el
derecho", si no ha prescrito, "aún cuando fallezca sin saber que se le ha deferido. No se puede ejercer este derecho sin aceptar la
herencia de la persona que lo transmite." -/
def ejerceElDerechoTransmitido (deferida prescrito yaAceptoORepudio aceptaLaDelTransmisor : Bool) : Bool :=
  deferida && !prescrito && !yaAceptoORepudio && aceptaLaDelTransmisor

/-- Art. 1000: si las personas llamadas a sucederse se hallan en el caso del Art. 65, "ninguna de ellas sucederá en los bienes de las
otras." El orden de las muertes, si se conoce: la de quien sucedería y la del causante. -/
def sucedeAlOtro (orden : Option (Nat × Nat)) : Bool := Preliminar.sobrevivio orden

theorem comurientes_no_se_heredan : sucedeAlOtro none = false := rfl

/-! ## Arts. 1001 y 1002: acervo líquido y alimentos -/

/-- Lo que se deduce del acervo, en el orden del Art. 1001. -/
structure Deducciones where
  /-- Publicación y apertura, última enfermedad y funerales. -/
  costas : Nat
  deudas : Nat
  impuesto : Nat
  porcionConyugal : Nat
  deriving DecidableEq, Repr

/-- Art. 1001: se deducen "las anexas a la apertura de la sucesión, lo que se debiere por la última enfermedad, y los gastos funerales";
"Las deudas hereditarias"; "El impuesto progresivo que causen las sucesiones indivisas"; y "La porción conyugal a que hubiere lugar
en todos los órdenes de sucesión." -/
def totalDeducido (d : Deducciones) : Nat := d.costas + d.deudas + d.impuesto + d.porcionConyugal

/-- Art. 1001: "El resto es el aservo líquido de que dispone el testador o la ley." -/
def acervoLiquido (acervo : Nat) (d : Deducciones) : Nat := acervo - totalDeducido d

theorem liquido_mas_deducciones (a : Nat) (d : Deducciones) (h : totalDeducido d ≤ a) :
    acervoLiquido a d + totalDeducido d = a := by
  simp only [acervoLiquido]
  omega

/-- US$ 100.000 con 5.000 de costas y 15.000 de deudas; la porción conyugal es la cuarta parte de lo que queda. -/
example : acervoLiquido (usd 100000) ⟨usd 5000, usd 15000, 0, porcionConyugal (usd 80000) 0 0 true⟩ = usd 60000 := by decide

/-- Art. 1002: los alimentarios que no son descendientes ni ascendientes "que gocen de pensión en vida del causante, tendrán acción contra
los herederos, a prorrata de la cuota hereditaria." -/
def pensionPorHeredero (pension : Nat) (cuotas : List Nat) : List Nat := repartir pension cuotas

/-- Art. 1002: "La pensión alimenticia podrá disminuir o extinguirse, con arreglo a las reglas generales, pero no podrá ser aumentada." -/
def pensionRevisada (enVida fijadaDespues : Nat) : Nat := min enVida fijadaDespues

theorem no_aumenta (v n : Nat) : pensionRevisada v n ≤ v := Nat.min_le_left v n

/-! ## Arts. 1004 a 1007: capacidad -/

/-- Existencia del asignatario. Meses desde la apertura de la sucesión. -/
inductive Existencia where
  /-- Mes en que existe respecto de la apertura: ya existía. -/
  | alAbrirse
  /-- Sucede por transmisión: si existía al abrirse la sucesión de quien le transmite. -/
  | porTransmision (existiaEntonces : Bool)
  /-- Bajo condición suspensiva: si existía al abrirse la sucesión y si existe al cumplirse la condición. -/
  | bajoCondicion (existiaAlAbrirse existeAlCumplirse : Bool)
  /-- No existe pero se espera que exista, o es un premio a quien preste un servicio importante; meses que tardó en existir. -/
  | seEsperaQueExista (meses : Option Nat)
  deriving DecidableEq, Repr

/-- Art. 1005: "Para ser capaz de suceder es necesario existir al tiempo de abrirse la sucesión"; por transmisión "bastará existir al
abrirse la sucesión de la persona por quien se transmite"; bajo condición suspensiva, "también preciso existir en el momento de
cumplirse la condición." Las asignaciones a quienes se espera que existan valen "si existieren dichas personas antes de expirar los
quince años subsiguientes a la apertura de la sucesión." -/
def existeParaSuceder : Existencia → Bool
  | .alAbrirse => true
  | .porTransmision e => e
  | .bajoCondicion a b => a && b
  | .seEsperaQueExista m => m.any fun n => decide (n < 180)

/-- El nieto que nace a los catorce años de la muerte recibe lo que se le dejó; el que nace a los quince, no. -/
example : existeParaSuceder (.seEsperaQueExista (some 168)) = true ∧
    existeParaSuceder (.seEsperaQueExista (some 180)) = false ∧ existeParaSuceder (.seEsperaQueExista none) = false := by
  decide

/-- Art. 1006: son incapaces "las cofradías, gremios, o cualesquiera establecimientos que no sean personas jurídicas"; si la asignación
funda una nueva corporación "podrá solicitarse la aprobación legal, y obtenida ésta, valdrá la asignación." -/
def capazElEstablecimiento (esPersonaJuridica esFundacionNueva aprobada : Bool) : Bool :=
  esPersonaJuridica || (esFundacionNueva && aprobada)

/-- El ministro religioso y el testamento. -/
structure Confesor where
  enLaUltimaEnfermedad : Bool
  confesoEnEsaEnfermedad : Bool
  /-- Confesor habitual en los dos últimos años anteriores al testamento. -/
  habitualEnLosDosUltimosAños : Bool
  deriving DecidableEq, Repr

/-- Quién recibe la asignación. -/
inductive Recibe where
  | elMismo
  /-- Orden, convento o cofradía de que es miembro. -/
  | suOrden
  /-- Deudo por consanguinidad o afinidad: grado. -/
  | deudo (grado : Nat)
  /-- Iglesia parroquial de que es cura; dice si es la del testador. -/
  | parroquia (esLaDelTestador : Bool)
  | otro
  deriving DecidableEq, Repr

/-- Art. 1007: "Por testamento otorgado durante la última enfermedad" no recibe el eclesiástico que confesó al difunto "durante la misma
enfermedad, o habitualmente en los dos últimos años anteriores al testamento", ni su orden, "ni sus deudos por consanguinidad o
afinidad hasta el tercer grado inclusive." Alcanza a sus parroquias "excepto la iglesia parroquial del testador", y a "los ministros y las
instituciones religiosas de otros cultos que hubieren prestado asistencia espiritual al difunto." -/
def incapazPorConfesion (c : Confesor) (r : Recibe) : Bool :=
  c.enLaUltimaEnfermedad && (c.confesoEnEsaEnfermedad || c.habitualEnLosDosUltimosAños) &&
    match r with
    | .elMismo | .suOrden => true
    | .deudo g => decide (g ≤ 3)
    | .parroquia delTestador => !delTestador
    | .otro => false

/-- Art. 1007: la incapacidad "no recaerá sobre la porción de bienes que el eclesiástico o sus deudos habrían heredado abintestato, si no
hubiese habido testamento." Lo que recibe de lo que se le dejó. -/
def recibeElConfesor (c : Confesor) (r : Recibe) (asignado porLey : Nat) : Nat :=
  if incapazPorConfesion c r then min asignado porLey else asignado

/-- El sobrino (tercer grado) del confesor no recibe; el primo (cuarto), sí. -/
example : incapazPorConfesion ⟨true, true, false⟩ (.deudo tioYSobrino.grado) = true ∧
    incapazPorConfesion ⟨true, true, false⟩ (.deudo primosHermanos.grado) = false ∧
    incapazPorConfesion ⟨false, true, true⟩ .elMismo = false ∧
    recibeElConfesor ⟨true, true, false⟩ .elMismo (usd 900) (usd 500) = usd 500 := by decide

/-! ## Arts. 1010 a 1014: indignidad -/

/-- Los hechos que hacen indigno. -/
inductive Hecho where
  /-- Art. 1010, numeral 1: homicidio, por obra o consejo, o lo dejó perecer pudiendo salvarlo. -/
  | homicidio (sentenciaEjecutoriada : Bool)
  /-- Art. 1010, numeral 2: atentado grave contra la vida, la honra o los bienes. -/
  | atentadoGrave (sentenciaEjecutoriada : Bool)
  /-- Art. 1010, numeral 3: grado de consanguinidad con el difunto en estado de demencia o desvalimiento, y si pudo socorrerlo. -/
  | noLoSocorrio (grado : Nat) (pudiendolo : Bool)
  /-- Art. 1010, numeral 4: obtuvo una disposición por fuerza o dolo, o le impidió testar. -/
  | fuerzaODoloAlTestar
  /-- Art. 1010, numeral 5: detuvo u ocultó el testamento; si probó que no hubo dolo. -/
  | ocultoElTestamento (pruebaQueNoHuboDolo : Bool)
  /-- Art. 1011: no denunció el homicidio. Edad, si la justicia ya había empezado, y si es de los parientes exceptuados. -/
  | noDenuncioElHomicidio (edad : Nat) (leFuePosible yaSeProcedia exceptuado : Bool)
  /-- Art. 1012: no pidió guardador para el causante incapaz. Meses de omisión, si es menor o está bajo curaduría, si le fue
  imposible, si otro llamado lo pidió y si la incapacidad cesó. -/
  | noPidioGuardador (meses : Nat) (menorOBajoCuraduria imposible otroLoPidio ceso : Bool)
  /-- Art. 1013: tutor, curador o albacea que se excusó; si justificó la excusa, si el juez la desechó y sirvió el cargo. -/
  | seExcusoDelCargo (causaLegitima sirvioElCargo : Bool)
  /-- Art. 1014: prometió hacer pasar bienes a un incapaz. Si sabía de la incapacidad, si lo indujo el temor reverencial y si ejecutó la
  promesa. -/
  | prometioPasarBienes (aSabiendas porTemorReverencial ejecuto : Bool)
  deriving DecidableEq, Repr

/-- Art. 1011: no se alega contra el "eclesiástico, cónyuge, ascendiente, descendiente o pariente dentro del cuarto grado de consanguinidad o
segundo de afinidad, del autor o cómplice del homicidio." -/
def exceptuadoDeDenunciar (eclesiasticoConyugeOLineaRecta : Bool) (gradoConsanguinidad gradoAfinidad : Option Nat) : Bool :=
  eclesiasticoConyugeOLineaRecta || gradoConsanguinidad.any (decide <| · ≤ 4) || gradoAfinidad.any (decide <| · ≤ 2)

/-- Art. 1010: es indigno el homicida "siempre que exista sentencia ejecutoriada"; el del atentado grave "con tal que dicho atentado se pruebe
por sentencia ejecutoriada"; "El consanguíneo dentro del cuarto grado inclusive" que "no la socorrió pudiéndolo"; "El que por fuerza o dolo
obtuvo del testador alguna disposición testamentaria, o le impidió testar"; y el que "ha detenido u ocultado el testamento; presumiéndose dolo por
el mero hecho de la detención u ocultación."

Art. 1011: el que "siendo mayor de edad, no hubiere denunciado o acusado ante la justicia el homicidio", debe hacerlo "tan presto como le hubiere sido posible". "Cesará esta indignidad si la
justicia hubiere empezado a proceder sobre el caso."

Art. 1012: el ascendiente o descendiente que "permaneció en esta omisión un año entero; a menos que aparezca haberle sido imposible
pedirlo". "Si fueren muchos los llamados a la sucesión, la diligencia de uno de ellos aprovechará a los demás." "La obligación no se
extiende a los menores, ni en general a los que viven bajo curaduría."

Art. 1013: el tutor o curador que "se excusare sin causa legítima" y el albacea que "se excusare sin probar inconveniente grave"; no "los que,
desechada por el juez la excusa, entren a servir el cargo."

Art. 1014: el que "a sabiendas de la incapacidad, haya prometido al difunto hacer pasar sus bienes" a un incapaz; no el inducido "por temor
reverencial", "a menos que hayan procedido a la ejecución de la promesa." -/
def causaDeIndignidad : Hecho → Bool
  | .homicidio s | .atentadoGrave s => s
  | .noLoSocorrio g p => decide (g ≤ 4) && p
  | .fuerzaODoloAlTestar => true
  | .ocultoElTestamento sinDolo => !sinDolo
  | .noDenuncioElHomicidio e posible yaSeProcedia exceptuado =>
    esMayorDeEdad e && posible && !yaSeProcedia && !exceptuado
  | .noPidioGuardador m exento imposible otro ceso => decide (12 ≤ m) && !exento && !imposible && !otro && !ceso
  | .seExcusoDelCargo causa sirvio => !causa && !sirvio
  | .prometioPasarBienes sabia temor ejecuto => sabia && (!temor || ejecuto)

example : causaDeIndignidad (.homicidio false) = false ∧ causaDeIndignidad (.noLoSocorrio 5 true) = false ∧
    causaDeIndignidad (.noDenuncioElHomicidio 17 true false false) = false ∧
    causaDeIndignidad (.noDenuncioElHomicidio 30 false false false) = false ∧
    causaDeIndignidad (.noDenuncioElHomicidio 30 true false false) = true ∧
    causaDeIndignidad (.noPidioGuardador 11 false false false false) = false ∧
    causaDeIndignidad (.noPidioGuardador 12 false false false false) = true ∧
    causaDeIndignidad (.prometioPasarBienes true true false) = false := by decide

/-- Art. 1012: "Transcurrido el año recaerá la obligación antedicha en los llamados en segundo grado a la sucesión intestada." El segundo
llamado tiene su propio año, contado desde que se cumple el del primero (I-1539). Meses de omisión de cada uno desde que hizo falta el
guardador. -/
def mesesDeOmisionDelSegundo (mesesDesdeElOrigen : Nat) : Nat := mesesDesdeElOrigen - 12

example : causaDeIndignidad (.noPidioGuardador (mesesDeOmisionDelSegundo 23) false false false false) = false ∧
    causaDeIndignidad (.noPidioGuardador (mesesDeOmisionDelSegundo 24) false false false false) = true := by decide

/-- Art. 1013: la indignidad por excusarse no alcanza "a los asignatarios forzosos, en la cuantía que lo son". Lo que conserva. -/
def conservaElAsignatarioForzoso (asignado forzoso : Nat) : Nat := min asignado forzoso

/-- Art. 1004: capaz y digno es todo el que "la ley no haya declarado incapaz o indigna." La indignidad cuenta solo declarada en juicio (Art.
1016) y si se puede alegar (Art. 1015). -/
def puedeSuceder (existencia : Existencia) (incapaz : Bool) (hechos : List Hecho) (declaradaEnJuicio : Bool) : Bool :=
  existeParaSuceder existencia && !incapaz && !(hechos.any causaDeIndignidad && declaradaEnJuicio)

/-- Mientras no se declare en juicio, el indigno sucede. -/
theorem sin_juicio_no_hay_indignidad (e : Existencia) (h : List Hecho) :
    puedeSuceder e false h false = existeParaSuceder e := by
  simp [puedeSuceder]

end LeyesEcuador.CodigoCivil.AperturaSucesion
