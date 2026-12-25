import LeyesEcuador.Ninez.ConaPatriaPotestad

/-!
# Resoluciones sobre patria potestad y tenencia (Código de la Niñez y Adolescencia, Arts. 60, 77, 103, 111 a 120 y 290 a 296)

Autor: Daniel Sánchez

Cuándo se escucha a la hija o hijo, qué acompaña a una suspensión (Art. 116), cuándo se devuelve la
patria potestad (Art. 117), por qué una tenencia nunca queda cerrada (Art. 119) y cuándo cabe mediar
(Arts. 294 a 296).
-/

namespace LeyesEcuador.Ninez

/-! ## Arts. 60, 77 y 103 -/

/-- Art. 60: tienen derecho "a ser consultados en todos los asuntos que les afecten." Y: "Ningún
niño, niña o adolescente podrá ser obligado o presionado de cualquier forma para expresar su
opinión." La consulta vale si el asunto se le planteó y no hubo presión, haya opinado o no. -/
def consultaValida (consultado presionado : Bool) (_opino : Bool) : Bool := consultado && !presionado

/-- Callar es una respuesta válida. -/
theorem puede_callar : consultaValida true false false = true := rfl

/-- Art. 77: se prohíbe el traslado y la retención "cuando violan el ejercicio de la patria
potestad, el régimen de visitas o las normas sobre autorización para salir del país." -/
def trasladoIlicito (violaPatriaPotestad violaVisitas violaAutorizacionDeSalida : Bool) : Bool :=
  violaPatriaPotestad || violaVisitas || violaAutorizacionDeSalida

/-- Quien tiene la tenencia también puede incurrir en retención ilícita, si con ella viola las
visitas. -/
example : trasladoIlicito false true false = true := rfl

inductive RespuestaAlAbandonoDelHogar where
  | reinsercion
  | otraMedidaDeProteccion
  deriving Repr, DecidableEq

/-- Art. 103: si el hijo o hija abandona el hogar, el juez lo oye y "dispondrá la reinserción en el
hogar u otra medida de protección si aquella no es posible o aparece inconveniente." `none` mientras
no se le haya oído. -/
def respuestaAlAbandono (oido posible inconveniente : Bool) : Option RespuestaAlAbandonoDelHogar :=
  if !oido then none
  else if posible && !inconveniente then some .reinsercion
  else some .otraMedidaDeProteccion

/-! ## Arts. 111, 116 y 117: limitación y restitución de la patria potestad -/

/-- Art. 111: el juez puede limitar la patria potestad, "restringiendo una o más funciones, mientras
persistan las circunstancias que motivaron la medida, o por el tiempo que se señale en la misma
resolución." `hasta` es el día en que vence, si la resolución lo señala. -/
def limitacionVigente (hasta : Option Nat) (hoy : Nat) (persistenLasCircunstancias : Bool) : Bool :=
  match hasta with
  | some d => decide (hoy ≤ d)
  | none => persistenLasCircunstancias

/-- Lo que puede pasar con la patria potestad, de menor a mayor. -/
inductive MedidaSobrePatriaPotestad where
  | limitacion
  | suspension
  | privacion
  deriving Repr, DecidableEq

/-- Art. 116: "En la misma resolución que ordene la privación, suspensión o limitación de la patria
potestad, el Juez dispondrá una o más medidas de protección". -/
def resolucionCompleta (_m : MedidaSobrePatriaPotestad) (medidasDeProteccion : Nat) : Bool :=
  decide (1 ≤ medidasDeProteccion)

/-- Una resolución que solo quita la patria potestad está incompleta. -/
theorem sin_medidas_incompleta (m : MedidaSobrePatriaPotestad) : resolucionCompleta m 0 = false := rfl

/-- Art. 117: el juez restituye "a petición de parte", "si existieren suficientes pruebas de que si
han variado sustancialmente las circunstancias que motivaron su privación, limitación o suspensión."
Y "deberá oír previamente a quien solicitó la medida y en todo caso al hijo o hija". -/
def puedeRestituirse (peticionDeParte circunstanciasVariaron oyoAQuienPidio oyoAlHijo : Bool) : Bool :=
  peticionDeParte && circunstanciasVariaron && oyoAQuienPidio && oyoAlHijo

/-- Art. 117: también puede "sustituir la privación o la suspensión por la limitación de la patria
potestad", con las mismas pruebas y audiencias. -/
def puedeSustituirsePorLimitacion (actual : MedidaSobrePatriaPotestad) (cumpleArt117 : Bool) : Bool :=
  decide (actual ≠ .limitacion) && cumpleArt117

/-- La privación no es para siempre: se restituye como las otras. -/
theorem privacion_reversible : puedeRestituirse true true true true = true ∧
    puedeSustituirsePorLimitacion .privacion true = true := by decide

/-! ## Arts. 119, 120, 290 y 291: tenencia -/

/-- Art. 119: "Las resoluciones sobre tenencia no causan ejecutoria. El Juez podrá alterarlas en
cualquier momento si se prueba que ello conviene al adecuado goce y ejercicio de los derechos del
hijo o hija de familia." -/
def puedeCambiarseLaTenencia (_diasDesdeLaResolucion : Nat) (conviene : Bool) : Bool := conviene

/-- El tiempo pasado desde la resolución no cierra la puerta a cambiarla. -/
theorem tenencia_sin_cosa_juzgada (d₁ d₂ : Nat) (c : Bool) :
    puedeCambiarseLaTenencia d₁ c = puedeCambiarseLaTenencia d₂ c := rfl

/-- Art. 119: al cambiar la tenencia, "el Juez deberá disponer medidas de apoyo al hijo o hija y a
sus progenitores." Art. 290: además "dispondrá que la Oficina Técnica haga un seguimiento
periódico". Art. 291: el auto debe considerar "la posición del niño, niña o adolescente durante la
audiencia, cuidando de no revelar lo que declaró". -/
def autoDeTenenciaCorrecto (esCambio medidasDeApoyo seguimiento consideraSuPosicion revelaLoDeclarado : Bool) :
    Bool :=
  (!esCambio || medidasDeApoyo) && seguimiento && consideraSuPosicion && !revelaLoDeclarado

/-- Art. 120: las resoluciones "se cumplirán de inmediato, debiendo recurrirse al apremio personal y
al allanamiento del domicilio", "si ello es necesario." -/
def cabeAllanamientoPorTenencia (resolucionIncumplida necesario : Bool) : Bool :=
  resolucionIncumplida && necesario

/-! ## Arts. 294 a 296: mediación -/

/-- Art. 294: "La mediación procederá en todas las materias transigibles siempre que no vulneren
derechos irrenunciables de la niñez y la adolescencia." Art. 295: "Se oirá la opinión del niño, niña
o adolescente que esté en condiciones de expresarla." Art. 296: los centros "deben ser autorizados
legalmente". -/
def mediacionValida (transigible vulneraIrrenunciables centroAutorizado puedeOpinar fueOido : Bool) : Bool :=
  transigible && !vulneraIrrenunciables && centroAutorizado && (!puedeOpinar || fueOido)

end LeyesEcuador.Ninez
