import LeyesEcuador.Constitucion.SeguridadSocial

/-!
# Riesgos cubiertos y reglas de protección (Ley de Seguridad Social, Arts. 3 y 10)

Autor: Daniel Sánchez

Qué contingencias cubre el Seguro Universal Obligatorio y cuáles alcanzan a
cada clase de afiliado. Se usan las contingencias del Art. 369 de la
Constitución (`Constitucion/SeguridadSocial.lean`) para comparar las dos
listas.
-/

namespace LeyesEcuador.LeySeguridadSocial

open Constitucion

/-- Art. 3: el seguro protege a las personas afiliadas "en casos de: a.
Enfermedad; b. Maternidad; c. Riesgos del trabajo; d. Vejez, muerte, e
invalidez, que incluye discapacidad; y, e. Cesantía. f. Seguro de
Desempleo." -/
def riesgoCubiertoArt3 : Contingencia → Bool
  | .enfermedad => true
  | .maternidad => true
  | .riesgosDeTrabajo => true
  | .vejez => true
  | .muerte => true
  | .invalidez => true
  | .discapacidad => true
  | .cesantia => true
  | .desempleo => true
  | .paternidad => false
  | .otra => false

/-- Todo lo que cubre el Art. 3 lo cubre el Art. 369 de la Constitución. -/
theorem art3_dentro_de_la_constitucion (c : Contingencia) (h : riesgoCubiertoArt3 c = true) :
    seguroUniversalCubre c false = true := by
  cases c <;> simp_all [riesgoCubiertoArt3, seguroUniversalCubre]

/-- La paternidad está en la lista del Art. 369 de la Constitución y no en la
del Art. 3 de la ley. -/
theorem paternidad_solo_en_la_constitucion :
    seguroUniversalCubre .paternidad false = true ∧ riesgoCubiertoArt3 .paternidad = false :=
  ⟨rfl, rfl⟩

/-- Clases de afiliados del Art. 10. -/
inductive ClaseDeAfiliado where
  | dependiente
  /-- Autónomo, profesional, patrono, dueño de empresa unipersonal o menor
  independiente. -/
  | independiente
  | campesinoJefeDeFamilia
  | campesinoFamiliar
  | trabajoNoRemuneradoDelHogar
  deriving Repr, DecidableEq

/-- Art. 10, literal a: "El trabajador en relación de dependencia estará
protegido contra todas las contingencias enunciadas en el artículo 3 de esta
Ley". Literal b: los independientes que se afilien estarán protegidos contra
todas las contingencias del Art. 3, "excepto la de cesantía Seguro de
Desempleo". Literal c: "Todos los afiliados al Seguro Social Campesino
recibirán prestaciones de salud, incluida maternidad. El jefe de familia estará
protegido contra las contingencias de vejez, muerte, e invalidez que incluye
discapacidad". Literal h: "La persona que realiza trabajo no remunerado del
hogar estará protegida contra las contingencias de vejez, muerte e invalidez
que produzca incapacidad permanente, total y absoluta." -/
def protegido : ClaseDeAfiliado → Contingencia → Bool
  | .dependiente, c => riesgoCubiertoArt3 c
  | .independiente, .cesantia => false
  | .independiente, .desempleo => false
  | .independiente, c => riesgoCubiertoArt3 c
  | .campesinoJefeDeFamilia, c =>
    c == .enfermedad || c == .maternidad || c == .vejez || c == .muerte || c == .invalidez ||
      c == .discapacidad
  | .campesinoFamiliar, c => c == .enfermedad || c == .maternidad
  | .trabajoNoRemuneradoDelHogar, c => c == .vejez || c == .muerte || c == .invalidez

/-- Ninguna clase de afiliado tiene más protección que el dependiente. -/
theorem dependiente_protegido_al_maximo (a : ClaseDeAfiliado) (c : Contingencia)
    (h : protegido a c = true) : protegido .dependiente c = true := by
  cases a <;> cases c <;> simp_all [protegido, riesgoCubiertoArt3]

/-- El independiente no tiene cesantía ni desempleo. -/
example : protegido .independiente .desempleo = false ∧ protegido .dependiente .desempleo = true :=
  ⟨rfl, rfl⟩

/-- La protección del jefe de familia campesino queda dentro de lo que el
Art. 373 de la Constitución manda cubrir al seguro campesino. -/
theorem campesino_dentro_del_art_373 (c : Contingencia)
    (h : protegido .campesinoJefeDeFamilia c = true) : campesinoCubre c = true := by
  cases c <;> simp_all [protegido, campesinoCubre]

/-- Quien hace trabajo no remunerado del hogar no tiene cobertura de
enfermedad en este artículo, aunque el Art. 369 de la Constitución la incluya
en el seguro universal. -/
example : protegido .trabajoNoRemuneradoDelHogar .enfermedad = false := rfl

end LeyesEcuador.LeySeguridadSocial
