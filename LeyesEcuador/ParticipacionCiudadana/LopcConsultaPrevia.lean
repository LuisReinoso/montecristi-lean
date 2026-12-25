import LeyesEcuador.Constitucion.Ambiente

/-!
# Consulta previa y consulta ambiental (Ley Orgánica de Participación Ciudadana, Arts. 81 a 83)

Autor: Daniel Sánchez

A quién hay que consultar, cómo debe ser la consulta y qué debe contener la resolución que ejecuta un
proyecto con oposición mayoritaria. La ley no fija días ni procedimiento. El Decreto 754, que
reglamentó la consulta ambiental, fue declarado inconstitucional por reserva de ley, con efectos
diferidos hasta que haya ley (Sentencia 51-23-IN/23). Las exigencias adicionales de la Corte
Constitucional vienen de las Sentencias 1149-19-JP/21, 273-19-JP/22 y 1296-19-JP/25.
-/

namespace LeyesEcuador.ParticipacionCiudadana

open LeyesEcuador.Constitucion

/-! ## Arts. 81 y 82: qué consulta corresponde -/

/-- Quién puede quedar afectado por una decisión del Estado. -/
inductive ComunidadAfectada where
  /-- Comunas, comunidades, pueblos y nacionalidades indígenas, pueblos afroecuatoriano y
  montubio. -/
  | titularDeDerechosColectivos
  | otraComunidad
  deriving Repr, DecidableEq

/-- Las dos consultas de la ley. -/
inductive ConsultaDebida where
  | previaLibreEInformada
  | ambiental
  | ninguna
  deriving Repr, DecidableEq

/-- Art. 81: "Se reconocerá y garantizará a las comunas, comunidades, pueblos y nacionalidades
indígenas, pueblos afroecuatoriano y montubio, el derecho colectivo a la consulta previa, libre e
informada, dentro de un plazo razonable." Art. 82: "Toda decisión o autorización estatal que pueda
afectar al ambiente deberá ser consultada a la comunidad, para lo cual se informará amplia y
oportunamente."

A los titulares de derechos colectivos se les hace la consulta previa también cuando la decisión
toca el ambiente, y no solo la ambiental (Sentencia 1149-19-JP/21, párr. 280; I-2721).
`afectaDerechosColectivos`
incluye los planes sobre recursos no renovables en sus tierras. -/
def consultaDebida (c : ComunidadAfectada) (afectaDerechosColectivos puedeAfectarAlAmbiente : Bool) :
    ConsultaDebida :=
  match c with
  | .titularDeDerechosColectivos =>
      if afectaDerechosColectivos || puedeAfectarAlAmbiente then .previaLibreEInformada
      else .ninguna
  | .otraComunidad => if puedeAfectarAlAmbiente then .ambiental else .ninguna

/-- Una decisión que puede afectar al ambiente siempre pide alguna consulta. -/
theorem afectar_al_ambiente_siempre_se_consulta (c : ComunidadAfectada) (d : Bool) :
    consultaDebida c d true ≠ .ninguna := by
  cases c <;> cases d <;> decide

/-- Cómo se hizo la consulta. -/
structure ConsultaRealizada where
  /-- La hizo el Estado, no la empresa. -/
  laHizoElEstado : Bool
  /-- Fue anterior a la decisión. -/
  previa : Bool
  /-- Sin presiones. -/
  libre : Bool
  /-- Con información amplia y oportuna. -/
  informada : Bool
  /-- Dentro de un plazo razonable; la ley no fija días. -/
  plazoRazonable : Bool
  /-- Con las autoridades legítimas del sujeto colectivo. -/
  conAutoridadesLegitimas : Bool
  deriving Repr

/-- Art. 81: "La consulta que deban realizar las autoridades competentes será obligatoria y
oportuna." Art. 81: en los recursos no renovables, los pueblos participan "a través de sus
autoridades legítimas". Art. 82: "El sujeto consultante será el Estado." La consulta ambiental no
exige las autoridades legítimas de un sujeto colectivo. -/
def consultaValida (d : ConsultaDebida) (r : ConsultaRealizada) : Bool :=
  match d with
  | .ninguna => true
  | .previaLibreEInformada =>
      r.laHizoElEstado && r.previa && r.libre && r.informada && r.plazoRazonable
        && r.conAutoridadesLegitimas
  | .ambiental => r.laHizoElEstado && r.previa && r.informada

/-- Socializar no es consultar: lo que hace la empresa no cumple ninguna de las dos consultas. -/
theorem la_empresa_no_consulta (d : ConsultaDebida) (r : ConsultaRealizada)
    (hd : d ≠ .ninguna) (h : r.laHizoElEstado = false) : consultaValida d r = false := by
  cases d <;> simp_all [consultaValida]

/-- Una consulta previa válida cumple también la ambiental. -/
theorem previa_valida_cumple_la_ambiental (r : ConsultaRealizada)
    (h : consultaValida .previaLibreEInformada r = true) : consultaValida .ambiental r = true := by
  simp only [consultaValida, Bool.and_eq_true] at *
  exact ⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, h.1.1.2⟩

/-- Art. 81: ante planes sobre recursos no renovables en sus territorios, los pueblos "participarán
en los beneficios que esos proyectos reportarán; así mismo recibirán indemnizaciones por los
eventuales perjuicios sociales, culturales y ambientales que les causen". El primer componente es si
participan en los beneficios; el segundo, si reciben indemnización. -/
def beneficiosEIndemnizacion (recursoNoRenovableEnSuTerritorio hayPerjuicio : Bool) : Bool × Bool :=
  (recursoNoRenovableEnSuTerritorio, recursoNoRenovableEnSuTerritorio && hayPerjuicio)

/-- Participar en los beneficios no depende de que haya perjuicio. -/
theorem beneficios_sin_perjuicio : beneficiosEIndemnizacion true false = (true, false) := rfl

/-! ## Art. 83: oposición mayoritaria -/

/-- La resolución que decide ejecutar un proyecto. -/
structure ResolucionDeEjecucion where
  laDictaLaInstanciaSuperior : Bool
  motivada : Bool
  parametrosQueMinimizanElImpacto : Bool
  mitigacion : Bool
  compensacion : Bool
  reparacion : Bool
  /-- Es posible integrar laboralmente a miembros de la comunidad. -/
  integracionLaboralPosible : Bool
  integracionLaboralDigna : Bool
  deriving Repr

/-- Art. 83: con oposición mayoritaria, "la decisión de ejecutar o no el proyecto será adoptada por
resolución debidamente argumentada y motivada de la instancia administrativa superior
correspondiente; la cual, en el caso de decidir la ejecución, deberá establecer parámetros que
minimicen el impacto sobre las comunidades y los ecosistemas; además, deberá prever métodos de
mitigación, compensación y reparación de los daños, así como, de ser posible, integrar laboralmente
a los miembros de la comunidad en los proyectos respectivos, en condiciones que garanticen la
dignidad humana". -/
def resolucionConforme (r : ResolucionDeEjecucion) : Bool :=
  r.laDictaLaInstanciaSuperior && r.motivada && r.parametrosQueMinimizanElImpacto && r.mitigacion
    && r.compensacion && r.reparacion && (!r.integracionLaboralPosible || r.integracionLaboralDigna)

/-- El Art. 83 solo se activa con oposición mayoritaria, contada como en el Art. 398 de la
Constitución: más de la mitad de quienes participan (I-52). Sin ella, el artículo no agrega
condiciones a la resolución. -/
def ejecucionPermitidaArt83 (enContra participantes : Nat) (r : ResolucionDeEjecucion) : Bool :=
  match quienDecide enContra participantes with
  | .autoridadOrdinaria => true
  | .instanciaAdministrativaSuperior => resolucionConforme r

/-- La oposición mayoritaria no veta: con una resolución conforme el proyecto se ejecuta aunque se
oponga toda la comunidad. -/
theorem oposicion_no_es_veto (n : Nat) (r : ResolucionDeEjecucion)
    (h : resolucionConforme r = true) : ejecucionPermitidaArt83 n n r = true := by
  simp only [ejecucionPermitidaArt83]
  split
  · rfl
  · exact h

/-- Un voto cambia las exigencias: con 50 de 100 en contra basta la autoridad ordinaria; con 51 hace
falta la instancia superior, y una resolución que no prevé la reparación ya no alcanza. -/
theorem un_voto_activa_el_art83 :
    ejecucionPermitidaArt83 50 100 ⟨true, true, true, true, true, false, false, false⟩ = true ∧
      ejecucionPermitidaArt83 51 100 ⟨true, true, true, true, true, false, false, false⟩
        = false := by decide

/-- La integración laboral es la única exigencia que cede, y solo si no es posible. -/
theorem integracion_laboral_de_ser_posible (posible digna : Bool) :
    resolucionConforme ⟨true, true, true, true, true, true, posible, digna⟩
      = (!posible || digna) := by
  cases posible <;> cases digna <;> rfl

/-- Lo que la Corte Constitucional agrega cuando no hay consentimiento en una consulta previa
(Sentencia 273-19-JP/22, párrs. 121 a 125, reiterada en la 1296-19-JP/25, párrs. 170 a 172): la
resolución debe explicar por qué no se pudo acomodar el proyecto a lo que pidió la comunidad y dar
razones objetivas, razonables y proporcionales, sin sacrificios desproporcionados. No es texto del
Art. 83 (I-2722). -/
structure MotivacionReforzada where
  explicaPorQueNoSeAcomodo : Bool
  razonesObjetivasYProporcionales : Bool
  sinSacrificioDesproporcionado : Bool
  deriving Repr

/-- Art. 81: "Si no se obtuviese el consentimiento del sujeto colectivo consultado, se procederá
conforme a la Constitución y la ley." La ley es el Art. 83, con la motivación que exige la Corte. -/
def ejecucionSinConsentimiento (r : ResolucionDeEjecucion) (m : MotivacionReforzada) : Bool :=
  resolucionConforme r && m.explicaPorQueNoSeAcomodo && m.razonesObjetivasYProporcionales
    && m.sinSacrificioDesproporcionado

/-- Cumplir el Art. 83 ya no basta frente a un pueblo que no consintió. -/
theorem art83_solo_no_basta (m : MotivacionReforzada) (h : m.explicaPorQueNoSeAcomodo = false) :
    resolucionConforme ⟨true, true, true, true, true, true, false, false⟩ = true ∧
      ejecucionSinConsentimiento ⟨true, true, true, true, true, true, false, false⟩ m = false := by
  simp [resolucionConforme, ejecucionSinConsentimiento, h]

end LeyesEcuador.ParticipacionCiudadana
