import LeyesEcuador.Basico

/-!
# Tramos de aportación y aportes por seguro (Ley de Seguridad Social, Arts. 159, 177, 178, 181, 182, 206 y 207)

Autor: Daniel Sánchez

Cómo se reparte la remuneración imponible entre el régimen solidario (hasta
US$ 165), el de ahorro individual obligatorio (de US$ 165 a US$ 500) y el
ahorro voluntario (sobre US$ 500), el derecho de opción de quien gana poco, la
aportación patronal y el aporte al seguro de riesgos del trabajo.

El Art. 180 manda actualizar cada año estos valores con el Índice Medio de
Salarios. El modelo usa las cifras escritas en la ley (I-818). El Art. 176, que
también dividía los ingresos en tres niveles, fue declarado inconstitucional en
2005 y no se usa. Los montos van en centavos y los porcentajes se redondean
hacia abajo (I-01).
-/

namespace LeyesEcuador.LeySeguridadSocial

/-- Límite del régimen solidario: US$ 165. -/
def limiteSolidario : Centavos := usd 165

/-- Límite del régimen de ahorro individual obligatorio: US$ 500. -/
def limiteAhorroObligatorio : Centavos := usd 500

/-! ## Arts. 181, 206, 207 y 177: los tres tramos -/

/-- Art. 181: el régimen solidario comprende a todos los afiliados "por la
parte de sus remuneraciones imponibles que alcance hasta ciento sesenta y cinco
dólares de los Estados Unidos de América (US$ 165)." -/
def tramoSolidario (remuneracion : Centavos) : Centavos := min remuneracion limiteSolidario

/-- Art. 206: el régimen de ahorro individual obligatorio comprende a los
afiliados "por la parte de sus remuneraciones imponibles que exceda de ciento
sesenta y cinco dólares de los Estados Unidos de América (US$ 165) hasta un
límite de quinientos dólares de los Estados Unidos de América (US$ 500)". -/
def tramoAhorroObligatorio (remuneracion : Centavos) : Centavos :=
  min remuneracion limiteAhorroObligatorio - limiteSolidario

/-- Art. 177: "Por el tramo de la remuneración que excediere los quinientos
dólares de los Estados Unidos de América (US$ 500)". -/
def tramoSobreQuinientos (remuneracion : Centavos) : Centavos :=
  remuneracion - limiteAhorroObligatorio

/-- Los tres tramos suman la remuneración: ninguna parte queda fuera ni se
cuenta dos veces. -/
theorem tramos_suman (r : Nat) :
    tramoSolidario r + tramoAhorroObligatorio r + tramoSobreQuinientos r = r := by
  simp only [tramoSolidario, tramoAhorroObligatorio, tramoSobreQuinientos, limiteSolidario,
    limiteAhorroObligatorio, usd, Centavos]
  omega

/-- Cada tramo tiene su tope: US$ 165 el solidario y US$ 335 el de ahorro. -/
theorem topes_de_los_tramos (r : Nat) :
    tramoSolidario r ≤ usd 165 ∧ tramoAhorroObligatorio r ≤ usd 335 := by
  simp only [tramoSolidario, tramoAhorroObligatorio, limiteSolidario, limiteAhorroObligatorio,
    usd, Centavos]
  omega

/-- Con US$ 482 al mes: US$ 165 al solidario, US$ 317 al ahorro, nada sobre
US$ 500. -/
example : (tramoSolidario (usd 482), tramoAhorroObligatorio (usd 482),
    tramoSobreQuinientos (usd 482)) = (usd 165, usd 317, 0) := by decide

/-! ## Art. 178: derecho de opción -/

/-- Art. 178, literal a: quien aporta sobre no más de US$ 165 puede repartir
así: "Por la mitad de su remuneración imponible aportará al régimen de
jubilación por solidaridad intergeneracional; y, por la otra mitad, aportará al
régimen de jubilación por ahorro individual obligatorio". El centavo impar va
al solidario (I-818). Devuelve (solidario, ahorro). -/
def opcionMitades (remuneracion : Centavos) : Centavos × Centavos :=
  (remuneracion - remuneracion / 2, remuneracion / 2)

/-- Art. 178: el afiliado que inicia "percibiere remuneraciones imponibles
mensuales comprendidas entre ciento sesenta y cinco dólares de los Estados
Unidos de América (US$ 165) y doscientos cuarenta y ocho dólares de los
Estados Unidos de América (US$ 248), contribuirá al régimen de jubilación por
ahorro individual obligatorio hasta por un máximo imponible de ochenta y tres
dólares de los Estados Unidos de América (US$ 83), y aportará sobre el resto al
régimen de jubilación por solidaridad intergeneracional." Devuelve (solidario,
ahorro). -/
def opcionEntre165y248 (remuneracion : Centavos) : Centavos × Centavos :=
  (remuneracion - min remuneracion (usd 83), min remuneracion (usd 83))

/-- En ese rango el solidario nunca pasa de US$ 165: por eso el rango termina
en US$ 248, que es US$ 165 más US$ 83. -/
theorem opcion_respeta_el_tope_solidario {r : Nat} (h : r ≤ usd 248) :
    (opcionEntre165y248 r).1 ≤ usd 165 := by
  simp only [opcionEntre165y248, usd, Centavos] at *
  omega

/-- Los US$ 83 son la mitad de US$ 165 redondeada hacia arriba: con la opción,
el ahorro de quien gana US$ 165 nunca pasa de esa cifra. -/
theorem ochenta_y_tres_es_la_mitad : (opcionMitades (usd 165)).2 ≤ usd 83 ∧
    usd 83 = usd 165 - usd 165 / 2 + 50 := by decide

/-- Las dos partes de cada opción suman la remuneración. -/
theorem opciones_suman (r : Nat) :
    (opcionMitades r).1 + (opcionMitades r).2 = r ∧
      (opcionEntre165y248 r).1 + (opcionEntre165y248 r).2 = r := by
  simp only [opcionMitades, opcionEntre165y248, usd, Centavos]
  omega

/-! ## Art. 182: aportación patronal al régimen solidario -/

/-- Art. 182, literal a: "La aportación patronal obligatoria sobre la parte de
la remuneración imponible del trabajador afiliado que no exceda de quinientos
dólares de los Estados Unidos de América (US$ 500); y, además el cinco por
ciento (5%) sobre las remuneraciones que excedan de quinientos dólares". La
tasa sobre los primeros US$ 500 no está en el artículo y entra como dato, en
milésimas. -/
def aportePatronalSolidario (tasaEnMilesimas : Nat) (remuneracion : Centavos) : Centavos :=
  min remuneracion limiteAhorroObligatorio * tasaEnMilesimas / 1000 +
    porcentaje 5 (tramoSobreQuinientos remuneracion)

/-- El aporte patronal crece con la remuneración. -/
theorem patronal_monotono (t : Nat) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    aportePatronalSolidario t r₁ ≤ aportePatronalSolidario t r₂ := by
  simp only [aportePatronalSolidario, tramoSobreQuinientos, limiteAhorroObligatorio, porcentaje,
    usd]
  have h1 : min r₁ 50000 * t ≤ min r₂ 50000 * t := Nat.mul_le_mul_right t (by omega)
  have h2 : (r₁ - 50000) * 5 ≤ (r₂ - 50000) * 5 := Nat.mul_le_mul_right 5 (by omega)
  exact Nat.add_le_add (Nat.div_le_div_right h1) (Nat.div_le_div_right h2)

/-- Art. 182, literal b: el afiliado aporta "sobre la parte de su remuneración
imponible que no exceda de ciento sesenta y cinco dólares de los Estados Unidos
de América (US$ 165)". Literal f: los gastos de administración "no podrá
exceder del cuatro por ciento (4%) de los ingresos al fondo presupuestario
anual de la administradora de este seguro". -/
def gastoDeAdministracionValido (gasto ingresosDelFondo : Centavos) : Bool :=
  gasto ≤ porcentaje 4 ingresosDelFondo

/-- Art. 207, literal a: la cuenta individual recibe "Las aportaciones
personales obligatorias sobre la parte de las remuneraciones imponibles
mensuales que exceda de ciento sesenta y cinco dólares de los Estados Unidos de
América (US$ 165) y no supere los quinientos dólares de los Estados Unidos de
América (US$ 500)". Es el tramo del Art. 206. -/
def baseDeLaCuentaIndividual (remuneracion : Centavos) : Centavos :=
  min (remuneracion - limiteSolidario) (limiteAhorroObligatorio - limiteSolidario)

theorem art_207_igual_al_206 (r : Nat) : baseDeLaCuentaIndividual r = tramoAhorroObligatorio r := by
  simp only [baseDeLaCuentaIndividual, tramoAhorroObligatorio, limiteSolidario,
    limiteAhorroObligatorio, usd, Centavos]
  omega

/-! ## Art. 159: seguro de riesgos del trabajo -/

/-- Art. 159: "El Seguro General de Riesgos del Trabajo se financiará con un
aporte patronal obligatorio del cero punto cinco por ciento (0.5%) sobre la
materia gravada del afiliado en relación de dependencia". En milésimas: 5. -/
def aporteRiesgosDelTrabajo (materiaGravada : Centavos) : Centavos := materiaGravada * 5 / 1000

/-- Con US$ 482 el empleador aporta US$ 2,41 al mes. -/
example : aporteRiesgosDelTrabajo (usd 482) = 241 := by decide

/-- El aporte de riesgos es la mitad de un uno por ciento. -/
theorem riesgos_medio_por_ciento (m : Nat) : 2 * aporteRiesgosDelTrabajo m ≤ porcentaje 1 m := by
  simp only [aporteRiesgosDelTrabajo, porcentaje, Centavos]
  omega

end LeyesEcuador.LeySeguridadSocial
