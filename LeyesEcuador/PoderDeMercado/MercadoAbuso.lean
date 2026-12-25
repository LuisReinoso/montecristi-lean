import LeyesEcuador.Basico

/-!
# Abuso de poder de mercado (LORCPM, Arts. 2, 3, 5, 7, 8 y 9)

Autor: Daniel Sánchez

A quién alcanza la ley, qué es tener poder de mercado y cuándo su uso es un abuso. Tener poder de
mercado no es ilícito; lo es usarlo para impedir la competencia con daño a competidores y
consumidores. Lo que la Superintendencia debe valorar en cada caso (si hay poder, si hubo daño, si
una práctica es injustificada) entra como dato.

El Art. 9 es el que el Presidente publicó en el R.O.-7S. 333 (24-VII-2026), en cumplimiento de la
sentencia 43-24-IN/26.

Fuente: Ley Orgánica de Regulación y Control del Poder de Mercado, R.O.-S. 555, 13-X-2011, texto
consolidado de Lexis con última reforma del 24-VII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.PoderDeMercado

/-! ## Arts. 2 y 3: a quién alcanza y cómo se miran los hechos -/

/-- Lo que importa de un operador para saber si la ley lo alcanza. -/
structure Operador where
  /-- Realiza actividades económicas, actual o potencialmente, en el territorio nacional. -/
  actuaEnElPais : Bool
  /-- Las realiza fuera del país. -/
  actuaFueraDelPais : Bool
  /-- Lo que hace fuera produce o puede producir efectos en el Ecuador. -/
  efectosEnElPais : Bool
  /-- Es una entidad pública. -/
  publico : Bool
  /-- Persigue fines de lucro. -/
  conFinesDeLucro : Bool
  deriving DecidableEq, Repr

/-- Art. 2: están sometidos a la ley "todos los operadores económicos, sean estos personas naturales
o jurídicas, públicas o privadas, con o sin fines de lucro, nacionales o extranjeras, que realicen
actividades económicas, actual o potencialmente, en todo o en parte del territorio nacional, así
como aquellos que las realicen fuera del país en la medida en que éstas produzcan o puedan producir
efectos en el territorio ecuatoriano." -/
def sometidoALaLey (o : Operador) : Bool :=
  o.actuaEnElPais || (o.actuaFueraDelPais && o.efectosEnElPais)

/-- Ser público o no buscar lucro no saca a nadie de la ley. -/
theorem publico_o_sin_lucro_da_igual (o : Operador) (p l : Bool) :
    sometidoALaLey { o with publico := p, conFinesDeLucro := l } = sometidoALaLey o := rfl

/-- Una empresa extranjera sin actividad en el país queda sometida solo si lo que hace fuera puede
tener efectos en el Ecuador. -/
example : sometidoALaLey ⟨false, true, true, false, true⟩ = true ∧
    sometidoALaLey ⟨false, true, false, false, true⟩ = false := by decide

/-- Art. 2: las conductas de un operador "serán imputables a él y al operador que lo controla cuando
el comportamiento del primero ha sido determinado por el segundo, demostrándose que actúan como una
sola entidad económica." -/
def imputableAlControlador (loControla determinoLaConducta unaSolaEntidad : Bool) : Bool :=
  loControla && determinoLaConducta && unaSolaEntidad

/-- El control societario, por sí solo, no traslada la conducta a la matriz. -/
theorem controlar_no_basta : imputableAlControlador true false false = false := rfl

/-- Defensas que el Art. 3 cierra. -/
inductive Defensa where
  | formaJuridicaDelActo
  | costumbreMercantil
  | otra
  deriving DecidableEq, Repr

/-- Art. 3: "La forma de los actos jurídicos utilizados por los operadores económicos no enerva el
análisis que la autoridad efectúe". Y "La costumbre o la costumbre mercantil no podrán ser invocadas
o aplicadas para exonerar o eximir las conductas contrarias a esta Ley". -/
def defensaAdmisible : Defensa → Bool
  | .formaJuridicaDelActo | .costumbreMercantil => false
  | .otra => true

/-! ## Art. 5: mercado relevante -/

/-- Art. 5: "La correcta determinación del mercado relevante es elemento esencial de la motivación
de la resolución." Y "Quedan exentos de la determinación del mercado relevante, los procedimientos
administrativos sancionadores que no se deriven del presunto cometimiento conductas
anticompetitivas." -/
def motivacionCompletaEnMercado (porConductaAnticompetitiva mercadoDeterminado : Bool) : Bool :=
  !porConductaAnticompetitiva || mercadoDeterminado

/-- Una sanción por abuso sin mercado relevante carece de un elemento esencial; una sanción por
obstruir una inspección no lo necesita. -/
example : motivacionCompletaEnMercado true false = false ∧
    motivacionCompletaEnMercado false false = true := by decide

/-- Lo que el mercado relevante debe considerar como mínimo. -/
structure MercadoRelevante where
  productoYSustitutos : Bool
  zonaGeografica : Bool
  gruposDeVendedoresYCompradores : Bool
  deriving DecidableEq, Repr

/-- Art. 5: "considerará, al menos, el mercado del producto o servicio, el mercado geográfico y las
características relevantes de los grupos específicos de vendedores y compradores que participan en
dicho mercado." El mercado del producto "comprende, al menos, el bien o servicio materia de la
conducta investigada y sus sustitutos." -/
def mercadoBienDeterminado (m : MercadoRelevante) : Bool :=
  m.productoYSustitutos && m.zonaGeografica && m.gruposDeVendedoresYCompradores

/-! ## Art. 7: tener poder de mercado -/

/-- Art. 7: tienen poder de mercado los operadores que "sean capaces de actuar de modo independiente
con prescindencia de sus competidores, compradores, clientes, proveedores, consumidores, usuarios,
distribuidores u otros sujetos que participen en el mercado."

"La obtención o el reforzamiento del poder de mercado no atentan contra la competencia, la
eficiencia económica o el bienestar general. Sin embargo, el obtener o reforzar el poder de mercado,
de manera que impida, restrinja, falsee o distorsione la competencia, atente contra la eficiencia
económica o el bienestar general o los derechos de los consumidores o usuarios, constituirá una
conducta sujeta a control". -/
def obtenerPoderSujetoAControl (obtieneORefuerza distorsionaLaCompetencia atentaContraLaEficiencia
    atentaContraElBienestar atentaContraLosConsumidores : Bool) : Bool :=
  obtieneORefuerza && (distorsionaLaCompetencia || atentaContraLaEficiencia ||
    atentaContraElBienestar || atentaContraLosConsumidores)

/-- Crecer sin ninguno de esos efectos no está sujeto a control. -/
theorem crecer_no_es_infraccion :
    obtenerPoderSujetoAControl true false false false false = false := rfl

/-- Criterios del Art. 8, literales a a h. -/
inductive CriterioDePoder where
  | participacionYPrecios
  | barrerasDeEntradaYSalida
  | competidoresClientesYProveedores
  | accesoAInsumosYRedes
  | comportamientoReciente
  | disputabilidad
  | ofertaYDemanda
  | sustituibilidad
  deriving DecidableEq, Repr

/-- Art. 8: para saber si un operador tiene poder de mercado "debe considerarse, entre otros, uno o
varios de los siguientes criterios". Ninguno es obligatorio, pero alguno tiene que examinarse. -/
def poderBienDeterminado (examinados : List CriterioDePoder) : Bool := !examinados.isEmpty

/-- Una cuota alta no es requisito: el poder se puede determinar por las barreras de entrada. -/
example : poderBienDeterminado [.barrerasDeEntradaYSalida] = true ∧
    poderBienDeterminado [] = false := by decide

/-! ## Art. 9: el abuso -/

/-- Conductas que el Art. 9 da como ejemplos de abuso. -/
inductive ConductaDeAbuso where
  /-- a) "La fijación de precios predatorios". -/
  | preciosPredatorios
  /-- b) Distribución exclusiva injustificada. -/
  | distribucionExclusiva
  /-- c) Subordinar contratos a prestaciones adicionales sin relación. -/
  | prestacionesAtadas
  /-- d) Obstaculizar la entrada a una asociación u organización de intermediación. -/
  | obstaculizarAsociacion
  /-- e) Condiciones desiguales para prestaciones equivalentes. -/
  | condicionesDesiguales
  /-- f) Negativa a satisfacer demandas de compra o a aceptar ofertas. -/
  | negativaDeTrato
  /-- g) Incitar a terceros a no entregar, no vender o no prestar. -/
  | incitarATerceros
  /-- h) Uso abusivo y reiterado de procesos judiciales o administrativos. -/
  | litigioAbusivo
  /-- i) Impedir o dificultar el acceso o la permanencia de competidores. -/
  | cierreDelMercado
  /-- La lista es de ejemplos: "podrá consistir en conductas tales como". -/
  | otraConducta
  deriving DecidableEq, Repr

/-- Las letras del Art. 9 que solo son abuso cuando la conducta es injustificada: b) "establecimiento
injustificado de la distribución exclusiva de bienes o servicios"; d) "Obstaculizar de manera
injustificada a un competidor"; e) condiciones "que coloquen de manera injustificada a unos
competidores en situación desventajosa frente a otros"; f) "La negativa injustificada a satisfacer
demandas de compra o adquisición"; i) conductas "que impidan o dificulten injustificadamente el
acceso o permanencia de competidores". -/
def exigeFaltaDeJustificacion : ConductaDeAbuso → Bool
  | .distribucionExclusiva | .obstaculizarAsociacion | .condicionesDesiguales | .negativaDeTrato
  | .cierreDelMercado => true
  | _ => false

/-- Un caso de posible abuso, con lo que la Superintendencia ha probado. -/
structure CasoDeAbuso where
  conducta : ConductaDeAbuso
  /-- La conducta tiene una justificación. -/
  justificada : Bool
  /-- El operador, solo o con otros, ostenta poder de mercado. -/
  tienePoderDeMercado : Bool
  /-- Usa esa posición para impedir, restringir, falsear o eliminar la competencia. -/
  usaElPoderContraLaCompetencia : Bool
  /-- Perjudica a la competencia real o potencial. -/
  perjudicaALaCompetencia : Bool
  /-- Y de esa forma perjudica a los consumidores. -/
  perjudicaALosConsumidores : Bool
  /-- Habría sido posible sin contar con ese poder. -/
  posibleSinElPoder : Bool
  /-- La Superintendencia probó los efectos. -/
  efectosProbados : Bool
  /-- Es un descuento o bonificación de una práctica comercial generalmente aceptada. -/
  descuentoAceptado : Bool
  /-- El descuento se otorga en todos los casos con condiciones equivalentes. -/
  condicionesEquivalentes : Bool
  deriving DecidableEq, Repr

/-- Art. 9: "No se considera abuso de posición de dominio el otorgamiento de descuentos y
bonificaciones que correspondan a prácticas comerciales generalmente aceptadas, que se concedan u
otorguen por determinadas circunstancias compensatorias, tales como pago anticipado, monto, volumen
o similares, en todos los casos en que existan condiciones equivalentes." -/
def descuentoLicito (generalmenteAceptado condicionesEquivalentes : Bool) : Bool :=
  generalmenteAceptado && condicionesEquivalentes

/-- Art. 9: hay abuso "cuando uno o varios operadores económicos que ostentan poder de mercado,
utilizan tal posición para, por cualquier medio, impedir, restringir, falsear, o eliminar la
competencia, perjudicando a la competencia real o potencial, y de esta forma a los consumidores, lo
que no hubiera sido posible de no contar con dicho poder." Los elementos son concurrentes (I-3002).

"Corresponde a la Superintendencia de Competencia Económica probar los efectos de las conductas de
abuso de poder de mercado. No constituye abuso de poder de mercado el mero ejercicio de dicha
posición." -/
def esAbuso (c : CasoDeAbuso) : Bool :=
  c.tienePoderDeMercado && c.usaElPoderContraLaCompetencia && c.perjudicaALaCompetencia &&
    c.perjudicaALosConsumidores && !c.posibleSinElPoder && c.efectosProbados &&
    !(exigeFaltaDeJustificacion c.conducta && c.justificada) &&
    !descuentoLicito c.descuentoAceptado c.condicionesEquivalentes

/-- Un caso con todos los elementos probados. -/
def casoTipo : CasoDeAbuso :=
  ⟨.negativaDeTrato, false, true, true, true, true, false, true, false, false⟩

example : esAbuso casoTipo = true := by decide

/-- Sin poder de mercado, ninguna de las conductas de la lista es abuso. -/
theorem sin_poder_no_hay_abuso (c : CasoDeAbuso) (h : c.tienePoderDeMercado = false) :
    esAbuso c = false := by
  simp [esAbuso, h]

/-- Dañar a un competidor no basta: si no se afecta a los consumidores, no hay abuso. -/
theorem sin_dano_a_consumidores_no_hay_abuso (c : CasoDeAbuso)
    (h : c.perjudicaALosConsumidores = false) : esAbuso c = false := by
  simp [esAbuso, h]

/-- La carga es de la Superintendencia: sin prueba de los efectos no hay abuso, aunque se den los
demás elementos. -/
theorem sin_prueba_de_efectos_no_hay_abuso (c : CasoDeAbuso) (h : c.efectosProbados = false) :
    esAbuso c = false := by
  simp [esAbuso, h]

/-- La justificación salva una negativa de trato, pero la ley no la prevé para los precios
predatorios. -/
example : esAbuso { casoTipo with justificada := true } = false ∧
    esAbuso { casoTipo with conducta := .preciosPredatorios, justificada := true } = true := by
  decide

/-- Un descuento por volumen solo queda a salvo si se da a todos en condiciones equivalentes. -/
example :
    esAbuso { casoTipo with descuentoAceptado := true, condicionesEquivalentes := true } = false ∧
      esAbuso { casoTipo with descuentoAceptado := true, condicionesEquivalentes := false } = true :=
  by decide

end LeyesEcuador.PoderDeMercado
