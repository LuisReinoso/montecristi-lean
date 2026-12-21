/-!
# Clases de bienes, bienes nacionales y espacios marítimos (Código Civil, Arts. 584 a 620)

Autor: Daniel Sánchez

> Art. 584: "Las cosas corporales se dividen en muebles e inmuebles."

Las distancias en el mar están en millas marinas desde las líneas de base rectas y las
alturas, en metros.

Lean prueba que la misma cosa puede ser mueble o inmueble según lo que se haga con ella (Arts.
587 a 591), que los espacios marítimos encajan uno en otro (Art. 609) y que las 188 millas de
la zona económica exclusiva, sumadas al mar territorial, dan las 200 del mismo artículo.
-/

namespace LeyesEcuador.CodigoCivil.Bienes

/-! ## Arts. 584 a 591: muebles e inmuebles -/

/-- Art. 584: "Las cosas corporales se dividen en muebles e inmuebles." -/
inductive Clase where
  | mueble
  | inmueble
  deriving DecidableEq, Repr

/-- Cómo se separó del inmueble una cosa accesoria (Art. 591). -/
inductive Separacion where
  | ninguna
  | momentanea
  | conDiferenteDestino
  deriving DecidableEq, Repr

/-- Las cosas corporales que distinguen los Arts. 585 a 591. -/
inductive Cosa where
  | tierraOMina
  /-- Edificio u otra cosa que adhiere permanentemente al suelo. -/
  | adherente
  | planta (arraigadaAlSuelo : Bool)
  /-- Art. 588: dice si está destinada de modo permanente al uso, cultivo y beneficio de un
  inmueble. -/
  | util (destinadaPermanentemente : Bool)
  /-- Art. 589: producto o accesorio de un inmueble, y si se constituye sobre él un derecho a
  favor de quien no es el dueño. -/
  | producto (derechoDeOtro : Bool)
  /-- Art. 590: adorno fijado en la pared, y si forma un mismo cuerpo con ella. -/
  | ornato (embutido : Bool)
  /-- Art. 591: accesoria reputada inmueble. -/
  | accesoria (s : Separacion)
  | otraTransportable
  deriving DecidableEq, Repr

/-- Art. 585: "Muebles son las que pueden transportarse de un lugar a otro". Art. 586:
inmuebles son las que no, "como las tierras y minas, y las que adhieren permanentemente a
ellas, como los edificios y los árboles." Art. 587: "Las plantas son inmuebles, mientras
adhieren al suelo por sus raíces". Art. 588: se reputan inmuebles las cosas "que están
permanentemente destinadas al uso, cultivo y beneficio de un inmueble". Art. 589: los
productos y accesorios "se reputan muebles, aún antes de su separación, para el efecto de
constituir un derecho sobre dichos productos o cosas en favor de otra persona que el dueño."
Art. 590: las cosas de ornato que "pueden removerse fácilmente sin detrimento de las mismas
paredes" se reputan muebles; si están embutidas "se considerarán parte de ellas". Art. 591:
las accesorias no dejan de ser inmuebles "por su separación momentánea"; "Pero desde que se
separan, con el fin de darles diferente destino, dejan de ser inmuebles." -/
def clase : Cosa → Clase
  | .tierraOMina | .adherente => .inmueble
  | .planta a => if a then .inmueble else .mueble
  | .util d => if d then .inmueble else .mueble
  | .producto derechoDeOtro => if derechoDeOtro then .mueble else .inmueble
  | .ornato e => if e then .inmueble else .mueble
  | .accesoria .conDiferenteDestino => .mueble
  | .accesoria _ => .inmueble
  | .otraTransportable => .mueble

/-- La cosecha en pie es inmueble para su dueño y mueble para quien la compró. -/
example : clase (.producto false) = .inmueble ∧ clase (.producto true) = .mueble := by decide

/-- Las losas que se quitan para repararlas siguen siendo inmuebles; las que se venden, no. -/
example : clase (.accesoria .momentanea) = .inmueble ∧
    clase (.accesoria .conDiferenteDestino) = .mueble := by decide

/-! ## Arts. 595 a 598: derechos -/

/-- Lo que se debe o sobre lo que recae el derecho. -/
inductive Objeto where
  | cosa (c : Clase)
  | hecho
  deriving DecidableEq, Repr

/-- Art. 597: "Los derechos y acciones se reputan bienes muebles o inmuebles, según lo sea la
cosa en que han de ejercerse o que se debe." Art. 598: "Los hechos que se deben se reputan
muebles." -/
def claseDelDerecho : Objeto → Clase
  | .cosa c => c
  | .hecho => .mueble

/-- La acción para que un constructor levante un edificio es mueble; la del comprador para que
le entreguen la finca, inmueble. -/
example : claseDelDerecho .hecho = .mueble ∧
    claseDelDerecho (.cosa (clase .tierraOMina)) = .inmueble := by decide

/-- Los derechos reales del Art. 595 y, aparte, el crédito del Art. 596. -/
inductive Derecho where
  | dominio
  | herencia
  | usufructo
  | usoOHabitacion
  | servidumbreActiva
  | prenda
  | hipoteca
  | credito
  deriving DecidableEq, Repr

/-- Art. 595: "Son derechos reales el de dominio, el de herencia, los de usufructo, uso o
habitación, los de servidumbres activas, el de prenda y el de hipoteca. De estos derechos nacen
las acciones reales." Art. 596: los créditos "son los que sólo
pueden reclamarse de ciertas personas", y de ellos nacen las acciones personales. -/
def daAccionReal : Derecho → Bool
  | .credito => false
  | _ => true

/-! ## Art. 603: modos de adquirir -/

/-- Hechos que se invocan para decir que se es dueño. -/
inductive HechoAdquisitivo where
  | ocupacion
  | accesion
  | tradicion
  | sucesionPorCausaDeMuerte
  | prescripcion
  /-- Solo a favor del Estado. -/
  | extincionDeDominio (aFavorDelEstado : Bool)
  /-- El título sin tradición, como la venta que todavía no se inscribe. -/
  | soloContrato
  deriving DecidableEq, Repr

/-- Art. 603: "Los modos de adquirir el dominio son la ocupación, la accesión, la tradición, la
sucesión por causa de muerte, la prescripción, y por sentencia ejecutoriada de extinción de
dominio a favor del Estado." El contrato solo no está en la lista. -/
def adquiereElDominio : HechoAdquisitivo → Bool
  | .soloContrato => false
  | .extincionDeDominio estado => estado
  | _ => true

/-! ## Arts. 604 y 605: bienes nacionales -/

/-- Categoría de un bien según de quién es y quién lo usa. -/
inductive Categoria where
  | particular
  | usoPublico
  | fiscal
  deriving DecidableEq, Repr

/-- Art. 604: es bien nacional de uso público aquel cuyo uso "pertenece a todos los habitantes de
la Nación, como el de calles, plazas, puentes y caminos"; "Asimismo, los nevados perpetuos y las
zonas de territorio situadas a más de 4.500 metros de altura sobre el nivel del mar." "Los bienes
nacionales cuyo uso no pertenece generalmente a los habitantes se llaman bienes del Estado o
bienes fiscales." Art. 605: son del Estado las tierras "que,
estando situadas dentro de los límites territoriales, carecen de otro dueño." La altura y
los nevados se miran antes que el dueño (I-1527). -/
def categoria (tieneDueñoParticular usoDeTodos nevadoPerpetuo : Bool) (altura : Nat) : Categoria :=
  if nevadoPerpetuo || 4500 < altura then .usoPublico
  else if tieneDueñoParticular then .particular
  else if usoDeTodos then .usoPublico
  else .fiscal

example : categoria false false false 4500 = .fiscal ∧ categoria false false false 4501 = .usoPublico ∧
    categoria true false false 4501 = .usoPublico ∧ categoria false false false 0 = .fiscal := by decide

/-! ## Arts. 606 y 609: espacios marítimos -/

/-- Art. 609: "El mar territorial, con una extensión de doce millas marinas medidas desde las
líneas de base rectas." -/
def marTerritorial : Nat := 12

/-- Art. 609: la zona contigua "se extiende hasta una distancia de 24 millas marinas medidas desde
las líneas de base rectas". -/
def zonaContigua : Nat := 24

/-- Art. 609: la zona económica exclusiva va del "límite exterior del mar territorial, hasta una
distancia de 188 millas náuticas". -/
def anchoDeLaZonaEconomica : Nat := 188

/-- Art. 609: los espacios jurisdiccionales llegan "hasta una distancia de doscientas millas
marinas, medidas desde las líneas de base rectas". -/
def espaciosJurisdiccionales : Nat := 200

/-- Las cifras del artículo cuadran entre sí: 12 y 188 suman 200. -/
theorem cuadran_las_millas :
    marTerritorial + anchoDeLaZonaEconomica = espaciosJurisdiccionales := rfl

/-- Lo que el Estado ejerce en un punto del mar. -/
structure Potestades where
  soberaniaPlena : Bool
  /-- Competencias de tipo aduanero, fiscal, de inmigración y sanitario. -/
  aduaneraYSanitaria : Bool
  /-- Exploración, explotación, conservación y administración de los recursos naturales. -/
  recursosNaturales : Bool
  deriving DecidableEq, Repr

/-- Art. 609: potestades a una distancia de las líneas de base. En el mar territorial "El Estado
ejerce jurisdicción y soberanía plena", que incluye las otras dos. -/
def potestades (millas : Nat) : Potestades :=
  { soberaniaPlena := decide (millas ≤ marTerritorial)
    aduaneraYSanitaria := decide (millas ≤ zonaContigua)
    recursosNaturales := decide (millas ≤ espaciosJurisdiccionales) }

/-- Cada espacio contiene al anterior. -/
theorem espacios_encajados (m : Nat) :
    ((potestades m).soberaniaPlena = true → (potestades m).aduaneraYSanitaria = true) ∧
    ((potestades m).aduaneraYSanitaria = true → (potestades m).recursosNaturales = true) := by
  constructor <;> intro h <;> have h' := of_decide_eq_true h <;> refine decide_eq_true ?_ <;>
    simp only [marTerritorial, zonaContigua, espaciosJurisdiccionales] at * <;> omega

example : potestades 20 = ⟨false, true, true⟩ ∧ potestades 100 = ⟨false, false, true⟩ ∧
    potestades 201 = ⟨false, false, false⟩ := by decide

/-- Art. 606: la plataforma continental llega "hasta el borde exterior del mar continental, o bien
hasta una distancia 200 millas marinas contadas desde las líneas de base rectas". Se toma el mayor
de los dos límites (I-1528). -/
def limiteDeLaPlataforma (bordeExterior : Nat) : Nat := max bordeExterior 200

theorem plataforma_no_menor_que_doscientas (b : Nat) : 200 ≤ limiteDeLaPlataforma b :=
  Nat.le_max_right _ _

/-! ## Arts. 615, 616, 618 y 620: uso de los bienes nacionales -/

/-- Art. 616: las gradas, columnas y otras partes de los edificios "no podrán ocupar ningún espacio,
por pequeño que sea, de la superficie de las calles, plazas, puentes, caminos y demás lugares de
propiedad nacional." Los edificios en que se toleró lo contrario quedan sujetos a la regla "si se
reconstruyeren." Superficie ocupada en centímetros cuadrados. -/
def partesDelEdificioEnRegla (ocupado : Nat) (toleradoAntes reconstruido : Bool) : Bool :=
  decide (ocupado = 0) || (toleradoAntes && !reconstruido)

/-- Art. 615: "Nadie podrá construir, sin permiso especial de autoridad competente, obra alguna sobre
las calles, plazas, puentes, playas, terrenos fiscales". Art. 618: el permiso da "el uso y goce" de
la obra; "Abandonadas las obras, o terminado el tiempo por el cual se concedió el permiso", vuelven
con el suelo al Estado, salvo que la propiedad del suelo se haya concedido expresamente. ¿Conserva el
particular el goce? Meses. -/
def conservaElGoce (conPermiso abandonada sueloConcedido : Bool) (transcurridos plazoDelPermiso : Nat) :
    Bool :=
  sueloConcedido || (conPermiso && !abandonada && decide (transcurridos < plazoDelPermiso))

example : conservaElGoce true false false 119 120 = true ∧ conservaElGoce true false false 120 120 = false ∧
    conservaElGoce false false false 0 120 = false := by decide

/-- Art. 620: las naves no pueden tocar la playa "excepto a los puertos que para este fin haya designado
la ley; a menos que un peligro inminente de naufragio, o de apresamiento, u otra necesidad semejante
las fuerce a ello." -/
def navePuedeAcercarse (puertoDesignado necesidad : Bool) : Bool := puertoDesignado || necesidad

end LeyesEcuador.CodigoCivil.Bienes
