import LeyesEcuador.Basico

/-!
# Autoridades del trabajo (Código del Trabajo, Arts. 518, 522 y 539)

Autor: Daniel Sánchez

Los requisitos para ser Director Regional del Trabajo (Art. 518), los plazos
para apelar y resolver los honorarios de los tribunales de conciliación (Art. 522)
y la jurisdicción de cada Dirección Regional (Art. 539).

El Art. 539 nombra 22 provincias. Santa Elena y Santo Domingo de los Tsáchilas
no figuran en ninguna dirección: el modelo las deja sin asignar y lo prueba
(I-226, falla de la ley).
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 518: requisitos -/

/-- Art. 518: "Para desempeñar el cargo de Director Regional del Trabajo se requiere estar en ejercicio de los derechos políticos, ser abogado, y haber desempeñado la profesión con notoria honradez, durante cinco años, por lo menos." -/
def requisitosDirectorRegional (derechosPoliticos abogado notoriaHonradez : Bool)
    (aniosEnLaProfesion : Nat) : Bool :=
  derechosPoliticos && abogado && notoriaHonradez && decide (5 ≤ aniosEnLaProfesion)

/-- Art. 518: con cuatro años de profesión no se puede ser Director Regional. -/
example : requisitosDirectorRegional true true true 4 = false := by decide

/-- Art. 518: con cinco años sí. -/
example : requisitosDirectorRegional true true true 5 = true := by decide

/-- Art. 518: "Para desempeñar la función de secretario de la Dirección Regional del Trabajo o de los tribunales superiores de conciliación y arbitraje, se requiere, por lo menos, haber egresado de una de las escuelas de derecho de las universidades del Ecuador." Basta haber egresado; no hace falta el título de abogado. -/
def requisitoSecretario (egresadoDeEscuelaDeDerecho : Bool) : Bool := egresadoDeEscuelaDeDerecho

/-! ## Art. 522: honorarios -/

/-- Art. 522: "De estas resoluciones se podrá apelar dentro de dos días, ante el Subsecretario de Trabajo de la respectiva jurisdicción, quien fallará dentro del término de dos días de recibido el proceso." -/
def diasParaApelarHonorarios : Nat := 2

/-- Art. 522: el Subsecretario falla dentro de dos días de recibido el proceso. -/
def diasParaFallarApelacionHonorarios : Nat := 2

/-- Art. 522: la apelación llega dentro de dos días. -/
def apelacionHonorariosOportuna (dias : Nat) : Bool := decide (dias ≤ diasParaApelarHonorarios)

/-- Art. 522: los dos términos, el de apelar y el de fallar, suman cuatro días. El de
fallar corre desde que se recibe el proceso, así que el tiempo de enviarlo no está
incluido. -/
example : diasParaApelarHonorarios + diasParaFallarApelacionHonorarios = 4 := by decide

/-! ## Art. 539: jurisdicción de las Direcciones Regionales -/

/-- Direcciones Regionales del Trabajo que nombra el Art. 539. -/
inductive DireccionRegional where
  | quito
  | guayaquil
  | cuenca
  | ambato
  deriving DecidableEq, Repr

/-- Art. 539, provincias de cada dirección.

Quito: "La Dirección Regional del Trabajo de Quito, tendrá jurisdicción en las provincias de Carchi, Imbabura, Pichincha, Sucumbíos, Napo y Orellana;"

Guayaquil: "la Dirección Regional del Trabajo de Guayaquil, tendrá jurisdicción en las provincias de Esmeraldas, Manabí, Los Ríos, Guayas, El Oro y Galápagos;"

Cuenca: "la Dirección Regional del Trabajo de Cuenca tendrá jurisdicción en las provincias del Cañar, Azuay, Loja, Morona Santiago y Zamora Chinchipe;"

Ambato: "y la Dirección Regional del Trabajo de Ambato, tendrá jurisdicción en las provincias de Cotopaxi, Tungurahua, Chimborazo, Bolívar y Pastaza." -/
def provinciasDeDirecciones : List (String × DireccionRegional) :=
  [("Carchi", .quito), ("Imbabura", .quito), ("Pichincha", .quito),
   ("Sucumbíos", .quito), ("Napo", .quito), ("Orellana", .quito),
   ("Esmeraldas", .guayaquil), ("Manabí", .guayaquil), ("Los Ríos", .guayaquil),
   ("Guayas", .guayaquil), ("El Oro", .guayaquil), ("Galápagos", .guayaquil),
   ("Cañar", .cuenca), ("Azuay", .cuenca), ("Loja", .cuenca),
   ("Morona Santiago", .cuenca), ("Zamora Chinchipe", .cuenca),
   ("Cotopaxi", .ambato), ("Tungurahua", .ambato), ("Chimborazo", .ambato),
   ("Bolívar", .ambato), ("Pastaza", .ambato)]

/-- Dirección regional de una provincia, si el texto le asigna una. -/
def direccionDeProvincia (provincia : String) : Option DireccionRegional :=
  (provinciasDeDirecciones.find? (fun par => par.1 == provincia)).map (·.2)

/-- El texto nombra 22 provincias. -/
theorem veintidos_provincias : provinciasDeDirecciones.length = 22 := by decide

/-- Cada provincia aparece una sola vez. -/
theorem provincias_sin_repetir : (provinciasDeDirecciones.map (·.1)).Nodup := by decide

/-- Falla de la ley (I-226): Santa Elena no figura en ninguna dirección. -/
theorem santa_elena_sin_direccion : direccionDeProvincia "Santa Elena" = none := by decide

/-- Falla de la ley (I-226): Santo Domingo de los Tsáchilas no figura en ninguna dirección. -/
theorem santo_domingo_sin_direccion :
    direccionDeProvincia "Santo Domingo de los Tsáchilas" = none := by decide

/-- Art. 539: Pichincha es de Quito y Guayas es de Guayaquil. -/
example : direccionDeProvincia "Pichincha" = some .quito := by decide
example : direccionDeProvincia "Guayas" = some .guayaquil := by decide

end LeyesEcuador.CodigoTrabajo
