import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Ambiente

/-!
# Orden de prelación, caudal ecológico y escasez (Ley Orgánica de Recursos Hídricos, Arts. 77, 86, 88, 94, 97 y 126)

Autor: Daniel Sánchez

El orden entre los destinos del agua, que repite el del Art. 318 de la Constitución; el orden
interno de las actividades productivas; cómo se decide entre solicitudes que compiten; y cómo se
reparte el agua autorizada cuando no alcanza.

Los volúmenes son números enteros en cualquier unidad (litros, metros cúbicos). El reparto redondea
hacia abajo cada parte (I-01).

La Corte Constitucional declaró inconstitucional esta ley por la forma y la mantuvo vigente hasta
que se apruebe otra (sentencia 45-15-IN/22; ver `AguaVigencia.lean`).

Fuente: Ley Orgánica de Recursos Hídricos, Usos y Aprovechamiento del Agua, R.O.-2S. 305,
6-VIII-2014, copia de Ediciones Legales (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.RecursosHidricos

open Constitucion (UsoDelAgua prelacion prevaleceSobre)

/-! ## Arts. 86 y 88: los destinos del agua -/

/-- Art. 86: "el orden de prelación entre los diferentes destinos o funciones del agua es" consumo
humano, "Riego que garantice la soberanía alimentaria", caudal ecológico y actividades
productivas. -/
def ordenDeLaLey : List UsoDelAgua := [.consumoHumano, .riego, .caudalEcologico, .productivo]

/-- El orden del Art. 86 es el del Art. 318 de la Constitución: cada destino ocupa el mismo puesto
en los dos. -/
theorem la_ley_repite_la_constitucion (u : UsoDelAgua) :
    ordenDeLaLey.idxOf u + 1 = prelacion u := by cases u <;> decide

/-- Qué se riega o se cría con el agua. -/
inductive ActividadAgropecuaria where
  | riego
  | abrevadero
  | acuicultura
  | otraProduccion
  deriving DecidableEq, Repr

/-- Art. 94: grupos de actividades productivas. -/
inductive ActividadProductiva where
  /-- "Riego para producción agropecuaria, acuicultura y agro industria de exportación". -/
  | agropecuariaDeExportacion
  | turismo
  | hidroelectricidad
  | estrategicaOIndustrial
  | balneoterapiaOEnvasado
  | otra
  deriving DecidableEq, Repr

/-- Para qué se pide el agua. -/
inductive Destino where
  | consumoHumano
  | soberaniaAlimentaria (a : ActividadAgropecuaria)
  | caudalEcologico
  | productivo (a : ActividadProductiva)
  deriving DecidableEq, Repr

/-- Destino constitucional de cada pedido. Art. 86: "El agua para riego que garantice la soberanía
alimentaria comprende el abrevadero de animales, acuicultura y otras actividades de la producción
agropecuaria alimentaria doméstica". -/
def usoDe : Destino → UsoDelAgua
  | .consumoHumano => .consumoHumano
  | .soberaniaAlimentaria _ => .riego
  | .caudalEcologico => .caudalEcologico
  | .productivo _ => .productivo

/-- Art. 88: es "uso" la "utilización en actividades básicas indispensables para la vida, como el
consumo humano, el riego, la acuicultura y el abrevadero de animales para garantizar la soberanía
alimentaria". Lo demás que se autoriza es aprovechamiento productivo. -/
def esUso (d : Destino) : Bool := usoDe d == .consumoHumano || usoDe d == .riego

/-- Todo lo que la ley llama uso va antes que todo aprovechamiento productivo. -/
theorem uso_antes_que_productivo (d : Destino) (a : ActividadProductiva) (h : esUso d = true) :
    prevaleceSobre (usoDe d) (usoDe (.productivo a)) = true := by
  cases d <;> first | rfl | exact absurd h (by simp [esUso, usoDe])

/-! ## Art. 94: orden entre actividades productivas -/

/-- Art. 94: "Entre las actividades productivas susceptibles de aprovechamiento del agua se aplicará
el siguiente orden de prioridad". Un número menor va primero. -/
def prioridadProductiva : ActividadProductiva → Nat
  | .agropecuariaDeExportacion => 1
  | .turismo => 2
  | .hidroelectricidad => 3
  | .estrategicaOIndustrial => 4
  | .balneoterapiaOEnvasado => 5
  | .otra => 6

/-- `a` va antes que `b`. Art. 94: el orden productivo "podrá modificarse por la Autoridad Única del
Agua, en atención a las características de la cuenca"; por eso `orden` es un dato y
`prioridadProductiva` es el de la ley. Ese orden solo decide entre dos actividades productivas. -/
def vaAntes (orden : ActividadProductiva → Nat) (a b : Destino) : Bool :=
  match a, b with
  | .productivo x, .productivo y => decide (orden x < orden y)
  | _, _ => prevaleceSobre (usoDe a) (usoDe b)

/-- La Autoridad puede cambiar el orden del Art. 94 pero no el de la Constitución: con cualquier
orden productivo, ninguna actividad productiva pasa delante del consumo humano, del riego de la
soberanía alimentaria ni del caudal ecológico. -/
theorem modificar_el_94_no_toca_la_constitucion (orden : ActividadProductiva → Nat)
    (x : ActividadProductiva) (d : Destino) (h : usoDe d ≠ .productivo) :
    vaAntes orden d (.productivo x) = true ∧ vaAntes orden (.productivo x) d = false := by
  cases d with
  | productivo _ => exact absurd rfl h
  | _ => exact ⟨rfl, rfl⟩

/-- Dos destinos nunca se adelantan el uno al otro a la vez. -/
theorem vaAntes_asimetrica (orden : ActividadProductiva → Nat) (a b : Destino)
    (h : vaAntes orden a b = true) : vaAntes orden b a = false := by
  cases a <;> cases b <;>
    simp_all [vaAntes, usoDe, prevaleceSobre, prelacion] <;> omega

/-- El mismo riego cambia de puesto según para quién produce: el de la soberanía alimentaria va antes
del caudal ecológico y el de exportación, después. -/
example : vaAntes prioridadProductiva (.soberaniaAlimentaria .riego) .caudalEcologico = true ∧
    vaAntes prioridadProductiva .caudalEcologico (.productivo .agropecuariaDeExportacion) = true ∧
    vaAntes prioridadProductiva (.productivo .turismo) (.productivo .hidroelectricidad) = true := by
  decide

/-! ## Art. 77: el caudal ecológico no se autoriza -/

/-- Pedido de agua que forma parte del caudal ecológico. -/
structure PedidoSobreCaudalEcologico where
  uso : UsoDelAgua
  afectaLaCalidad : Bool
  afectaLaCantidad : Bool
  estadoDeExcepcion : Bool := false
  /-- Ya se adoptaron las medidas emergentes que garantizan de nuevo el abastecimiento. -/
  abastecimientoRestablecido : Bool := false
  deriving DecidableEq, Repr

/-- Art. 77: el caudal ecológico "no es susceptible de autorización para su uso o aprovechamiento
productivo, a excepción de aquellos usos que no tenga como consecuencia la afectación en la calidad
ni en cantidad del caudal ecológico". Además, "Únicamente en el caso de declaración de estado de
excepción, podrá autorizarse el uso del caudal ecológico para consumo humano, hasta tanto se adopten
las medidas emergentes para garantizar nuevamente el abastecimiento". -/
def autorizableSobreCaudalEcologico (p : PedidoSobreCaudalEcologico) : Bool :=
  (!p.afectaLaCalidad && !p.afectaLaCantidad) ||
    (p.estadoDeExcepcion && p.uso == .consumoHumano && !p.abastecimientoRestablecido)

/-- Los Arts. 86 y 77 no dicen lo mismo del riego (I-2902). En la prelación el riego va antes que el
caudal ecológico, pero ningún riego que reduzca ese caudal se puede autorizar, ni en estado de
excepción. -/
theorem riego_va_antes_pero_no_toma_el_caudal (p : PedidoSobreCaudalEcologico)
    (hr : p.uso = .riego) (hc : p.afectaLaCantidad = true) :
    prevaleceSobre p.uso .caudalEcologico = true ∧ autorizableSobreCaudalEcologico p = false := by
  refine ⟨by rw [hr]; rfl, ?_⟩
  simp [autorizableSobreCaudalEcologico, hr, hc]

/-- Fuera del estado de excepción tampoco se autoriza el consumo humano que afecte el caudal
ecológico. -/
theorem sin_excepcion_ni_consumo_humano (p : PedidoSobreCaudalEcologico)
    (he : p.estadoDeExcepcion = false) (hc : p.afectaLaCantidad = true) :
    autorizableSobreCaudalEcologico p = false := by
  simp [autorizableSobreCaudalEcologico, he, hc]

/-! ## Art. 126: solicitudes que compiten -/

/-- Una solicitud: su destino y la utilidad social, económica o ambiental que valora la Autoridad. -/
structure Solicitud where
  destino : UsoDelAgua
  utilidad : Nat
  deriving DecidableEq, Repr

/-- Art. 126, literal b): entre varias solicitudes se decide "aplicando el orden de prelación
establecido en esta Ley"; si son del mismo nivel, "se decidirá en función de la mejor utilidad
social, económica o ambiental de cada solicitud". -/
def seElige (a b : Solicitud) : Bool :=
  prevaleceSobre a.destino b.destino || (a.destino == b.destino && decide (b.utilidad < a.utilidad))

/-- La utilidad no vence a la prelación: por útil que sea un proyecto productivo, pierde frente a una
solicitud de consumo humano. -/
theorem la_utilidad_no_vence_a_la_prelacion (a b : Solicitud)
    (h : prevaleceSobre b.destino a.destino = true) : seElige a b = false := by
  obtain ⟨da, ua⟩ := a
  obtain ⟨db, ub⟩ := b
  cases da <;> cases db <;> simp_all [seElige, prevaleceSobre, prelacion]

/-- Art. 126, literales b) y c): se mira "como punto previo, la inexistencia de déficit hídrico", y
con una sola solicitud "se decidirá en función de la existencia, o no, de déficit hídrico". Con
déficit no se concede agua nueva; `elegida` dice si ganó a las demás. -/
def seConcede (hayDeficit elegida : Bool) : Bool := !hayDeficit && elegida

/-- Art. 126, literal d), al pie de la letra: con déficit "se podrá cancelar o modificar la
autorización a favor de un solicitante de un aprovechamiento que sea inferior en el orden de
prelación establecido". El solicitante debe pedirlo y la Autoridad hallarlo conforme. -/
def desplazaSegunLaLetra (hayDeficit loPide conforme : Bool) (vigente solicitante : UsoDelAgua) :
    Bool :=
  hayDeficit && loPide && conforme && prevaleceSobre vigente solicitante

/-- El mismo literal leído con el orden constitucional, que es la regla del modelo: el que cede es el
titular del destino de menor rango (I-2903). -/
def desplazaSegunLaPrelacion (hayDeficit loPide conforme : Bool)
    (vigente solicitante : UsoDelAgua) : Bool :=
  hayDeficit && loPide && conforme && prevaleceSobre solicitante vigente

/-- Las dos lecturas del literal d) son contrarias: ningún caso cumple las dos. -/
theorem las_dos_lecturas_se_excluyen (d l c : Bool) (v s : UsoDelAgua) :
    (desplazaSegunLaLetra d l c v s && desplazaSegunLaPrelacion d l c v s) = false := by
  cases d <;> cases l <;> cases c <;> cases v <;> cases s <;> rfl

/-- Con la letra, una actividad productiva podría quedarse con el agua autorizada para consumo
humano; con la prelación, nadie desplaza al consumo humano. -/
theorem consumo_humano_en_las_dos_lecturas :
    desplazaSegunLaLetra true true true .consumoHumano .productivo = true ∧
      ∀ s, desplazaSegunLaPrelacion true true true .consumoHumano s = false :=
  ⟨rfl, fun s => by cases s <;> rfl⟩

/-! ## Art. 97: déficit hídrico -/

/-- Art. 97: con escasez, "el agua se entregará a los usuarios de las autorizaciones vigentes, en
forma proporcional al volumen disponible y respetando el orden de prelación". Cada lista es un nivel
de la prelación con los volúmenes autorizados. Se sirve completo un nivel antes de pasar al
siguiente, y el nivel que no alcanza se reparte en proporción a lo autorizado (I-2904). `disponible`
ya no incluye el caudal ecológico (I-2902). -/
def repartoPorEscasez (disponible : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | nivel :: resto =>
    if nivel.sum ≤ disponible then nivel :: repartoPorEscasez (disponible - nivel.sum) resto
    else repartir disponible nivel :: resto.map (fun n => n.map fun _ => 0)

/-- Total que se entrega. -/
def entregado (reparto : List (List Nat)) : Nat := (reparto.map List.sum).sum

theorem entregado_cons (nivel : List Nat) (resto : List (List Nat)) :
    entregado (nivel :: resto) = nivel.sum + entregado resto := by simp [entregado]

theorem suma_de_ceros (l : List Nat) : (l.map fun _ => 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih => simpa using ih

theorem entregado_ceros (l : List (List Nat)) :
    entregado (l.map (fun n => n.map fun _ => 0)) = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, entregado_cons, suma_de_ceros, ih]

/-- El reparto nunca entrega más agua de la que hay. -/
theorem reparto_no_excede (disponible : Nat) (niveles : List (List Nat)) :
    entregado (repartoPorEscasez disponible niveles) ≤ disponible := by
  induction niveles generalizing disponible with
  | nil => simp [repartoPorEscasez, entregado]
  | cons nivel resto ih =>
    unfold repartoPorEscasez
    split
    · next h =>
      have := ih (disponible - nivel.sum)
      rw [entregado_cons]
      omega
    · next h =>
      have h1 := repartir_sum_le disponible nivel
      rw [entregado_cons, entregado_ceros]
      exact h1

/-- Si el agua no cubre el consumo humano, que es el primer nivel, ningún otro nivel recibe nada. -/
theorem primero_el_consumo_humano (disponible : Nat) (consumo : List Nat) (resto : List (List Nat))
    (h : disponible < consumo.sum) :
    repartoPorEscasez disponible (consumo :: resto) =
      repartir disponible consumo :: resto.map (fun n => n.map fun _ => 0) := by
  simp [repartoPorEscasez, Nat.not_le.mpr h]

/-- Con 100 de agua: el consumo humano (40) y el riego de soberanía (40) se sirven completos, y dos
industrias autorizadas a 30 y 10 se reparten los 20 que quedan. -/
example : repartoPorEscasez 100 [[30, 10], [40], [30, 10]] = [[30, 10], [40], [15, 5]] := by decide

end LeyesEcuador.RecursosHidricos
