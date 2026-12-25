import LeyesEcuador.Constitucion.Asamblea

/-!
# Asambleístas provinciales con el Censo 2022 (Art. 118)

Autor: Daniel Sánchez

El Art. 118, numeral 2, reparte los asambleístas provinciales "de acuerdo al
último censo nacional de la población". Este módulo aplica la fórmula de
`Asamblea.lean` a la población de cada provincia en el Censo 2022 y compara el
resultado con lo que se eligió en 2025.

Población: INEC, Censo 2022, Reporte Técnico (febrero de 2024), tabla 4,
"Población por provincia". Distrito Metropolitano de Quito: 2.679.722
habitantes, también del INEC.

Para 2025 el Consejo Nacional Electoral asignó 130 asambleístas provinciales
(Resolución PLE-CNE-1-11-9-2024, Registro Oficial, Suplemento 642, de 12 de
septiembre de 2024).
La fórmula aplicada a las 24 provincias da 128. La diferencia está toda en
Pichincha: el numeral 3 deja a la ley "la elección de asambleístas de regiones,
de distritos metropolitanos", y el Código de la Democracia (Art. 150) cuenta al
Distrito Metropolitano de Quito como una circunscripción aparte. Con la fórmula
aplicada a Quito y al resto de Pichincha por separado salen 19 escaños en vez de
17.
-/

namespace LeyesEcuador.Constitucion

/-- Población de cada provincia en el Censo 2022, en el orden de la tabla del
INEC. -/
def censo2022 : List (String × Nat) :=
  [("Guayas", 4391923), ("Pichincha", 3089473), ("Manabí", 1592840),
   ("Los Ríos", 898652), ("Azuay", 801609), ("El Oro", 714592),
   ("Tungurahua", 563532), ("Esmeraldas", 553900),
   ("Santo Domingo de los Tsáchilas", 492969), ("Loja", 485421),
   ("Chimborazo", 471933), ("Cotopaxi", 470210), ("Imbabura", 469879),
   ("Santa Elena", 385735), ("Cañar", 227578), ("Bolívar", 199078),
   ("Sucumbíos", 199014), ("Morona Santiago", 192508), ("Orellana", 182166),
   ("Carchi", 172828), ("Napo", 131675), ("Pastaza", 111915),
   ("Zamora Chinchipe", 110973), ("Galápagos", 28583)]

/-- Las 24 provincias suman la población nacional del censo, 16.938.986. -/
theorem censo2022_total : (censo2022.map (·.2)).sum = 16938986 := by decide

/-- Escaños de cada provincia con la fórmula del Art. 118, numeral 2. -/
def escanos2022 : List (String × Nat) :=
  censo2022.map fun p => (p.1, asambleistasProvinciales p.2)

/-- Aplicada a las provincias, la fórmula da 128 asambleístas provinciales. -/
theorem escanos2022_total : (escanos2022.map (·.2)).sum = 128 := by decide

/-- Guayas elige 24: 21 grupos completos de doscientos mil, y el sobrante de
191.923 pasa de ciento cincuenta mil. -/
example : asambleistasProvinciales 4391923 = 24 := by decide

/-- Cinco provincias con menos de doscientos mil habitantes eligen tres: no
tienen un grupo completo, pero su población pasa de ciento cincuenta mil. -/
example : asambleistasProvinciales 199078 = 3 := by decide
example : asambleistasProvinciales 172828 = 3 := by decide

/-- Pichincha como una sola provincia elige 17. -/
example : asambleistasProvinciales 3089473 = 17 := by decide

/-- Quito y el resto de Pichincha por separado eligen 15 y 4: 19 en total. -/
def quito2022 : Nat := 2679722

example : asambleistasProvinciales quito2022 = 15 := by decide
example : asambleistasProvinciales (3089473 - quito2022) = 4 := by decide

/-- Con Quito aparte, el total sube de 128 a 130, la cifra que asignó el
Consejo Nacional Electoral para 2025. -/
theorem escanos2025_con_quito :
    (escanos2022.map (·.2)).sum - asambleistasProvinciales 3089473
      + asambleistasProvinciales quito2022
      + asambleistasProvinciales (3089473 - quito2022) = 130 := by decide

/-- Asambleístas provinciales que publicó el Consejo Nacional Electoral para
2025, en el mismo orden que `censo2022`. Pichincha incluye al Distrito
Metropolitano de Quito: tres circunscripciones de cinco en Quito y una de
cuatro en el resto de la provincia. -/
def cne2025 : List (String × Nat) :=
  [("Guayas", 24), ("Pichincha", 19), ("Manabí", 10), ("Los Ríos", 6),
   ("Azuay", 6), ("El Oro", 5), ("Tungurahua", 5), ("Esmeraldas", 5),
   ("Santo Domingo de los Tsáchilas", 4), ("Loja", 4), ("Chimborazo", 4),
   ("Cotopaxi", 4), ("Imbabura", 4), ("Santa Elena", 4), ("Cañar", 3),
   ("Bolívar", 3), ("Sucumbíos", 3), ("Morona Santiago", 3), ("Orellana", 3),
   ("Carchi", 3), ("Napo", 2), ("Pastaza", 2), ("Zamora Chinchipe", 2),
   ("Galápagos", 2)]

theorem cne2025_total : (cne2025.map (·.2)).sum = 130 := by decide

/-- La fórmula del Art. 118 y la asignación del Consejo Nacional Electoral
coinciden en todas las provincias menos Pichincha. -/
theorem formula_coincide_salvo_pichincha :
    (List.zip escanos2022 cne2025).filter (fun p => p.1.2 != p.2.2)
      = [(("Pichincha", 17), ("Pichincha", 19))] := by decide

/-- Partir una circunscripción en dos nunca le quita escaños: cada parte tiene
sus dos fijos, y como mucho se pierde un grupo de doscientos mil y una fracción.
Por eso separar a Quito solo puede sumar. -/
theorem partir_no_resta (a b : Nat) :
    asambleistasProvinciales (a + b) ≤
      asambleistasProvinciales a + asambleistasProvinciales b := by
  unfold asambleistasProvinciales
  split <;> split <;> split <;> omega

/-- Sin la regla de los distritos, la Asamblea de 2025 tendría 15 nacionales y
128 provinciales; los seis del exterior los fija la ley. -/
example : integrantesArt118 (censo2022.map (·.2)) = 143 := by decide

/-- Guayaquil no es distrito metropolitano y se cuenta dentro de Guayas. Si se contara aparte,
Guayas pasaría de 24 escaños a 25 o 26, sea cual sea la población del cantón. El teorema no usa la
población de Guayaquil porque las publicaciones del INEC consultadas (Reporte Técnico y
presentación nacional del Censo 2022) solo llegan a provincia. -/
theorem guayaquil_aparte_suma_uno_o_dos (guayaquil resto : Nat)
    (h : guayaquil + resto = 4391923) :
    asambleistasProvinciales guayaquil + asambleistasProvinciales resto = 25 ∨
      asambleistasProvinciales guayaquil + asambleistasProvinciales resto = 26 := by
  unfold asambleistasProvinciales
  split <;> split <;> omega

/-- Con 2.746.403 habitantes serían 25. Es la población cantonal más alta del Censo 2022 en el
Cuaderno de Trabajo 20 del INEC (junio de 2025, Apéndice C), que no nombra el cantón; El Universo,
citando al INEC, da la misma cifra para Guayaquil. -/
example : asambleistasProvinciales 2746403 + asambleistasProvinciales (4391923 - 2746403) = 25 := by
  decide

end LeyesEcuador.Constitucion
