import LeyesEcuador.CodigoMonetario.ComfPrudencia
import LeyesEcuador.CodigoMonetario.ComfEntidades

/-!
# Supervisión y reparto del control (Código Orgánico Monetario y Financiero, Arts. 276, 281 a 284, 286 a 288, 387, 388, 425, 439, 444 y 476)

Autor: Daniel Sánchez

Qué superintendencia controla y sanciona a cada quien, qué tipo de supervisión
corresponde a cada perfil de riesgo, cuánto puede durar un programa de supervisión
intensiva y qué pasa si se incumple.

Los plazos en meses o días se cuentan completos.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Arts. 276, 387, 425 y 444: quién controla y quién sanciona -/

/-- Superintendencias con competencia en este código. -/
inductive Superintendencia where
  | deBancos
  | deEconomiaPopularYSolidaria
  | deCompanias
  deriving Repr, DecidableEq

/-- A quién se controla o se sanciona. -/
inductive Controlado where
  | entidadPublica
  /-- Art. 387: "la entidad financiera pública a la que se refiere la Ley de Economía
  Popular y Solidaria". -/
  | entidadPublicaDeEconomiaPopular
  | entidadPrivada
  | entidadPopularYSolidaria
  /-- Art. 276: "entidades no financieras que otorgan crédito" bajo la Superintendencia de
  Compañías. -/
  | noFinancieraSocietaria
  /-- Art. 276: la que está bajo la "Superintendencia de Economía Popular y Solidaria, según
  el caso". -/
  | noFinancieraPopular
  deriving Repr, DecidableEq

/-- Art. 387: la Superintendencia de Bancos controla las públicas, "con excepción de la
entidad financiera pública a la que se refiere la Ley de Economía Popular y Solidaria".
Art. 425: "tendrá a su cargo el control de las entidades financieras privadas". Art. 444:
las populares y solidarias están sometidas "al control de la Superintendencia de Economía
Popular y Solidaria". Las no financieras siguen el Art. 276. -/
def controlaA : Controlado → Superintendencia
  | .entidadPublica | .entidadPrivada => .deBancos
  | .entidadPublicaDeEconomiaPopular | .entidadPopularYSolidaria | .noFinancieraPopular =>
    .deEconomiaPopularYSolidaria
  | .noFinancieraSocietaria => .deCompanias

/-- Art. 276: la competencia para sancionar a las entidades "de los sectores público y
privado" y a sus accionistas, administradores, auditores y peritos "corresponde a la
Superintendencia de Bancos"; a las populares y solidarias, "a la Superintendencia de la
Economía Popular y Solidaria"; a las no financieras, "a la Superintendencia de Compañías,
Valores y Seguros y a la Superintendencia de Economía Popular y Solidaria, según el caso".
Sanciona quien controla (I-1447). -/
def sancionaA : Controlado → Superintendencia := controlaA

/-- Un crédito no financiero sobre el límite lo controla la misma superintendencia que lo
sanciona (Arts. 78 y 276). -/
theorem control_no_financiero_coincide (popular : Bool) {c v l : Nat} (h : l < c + v) :
    controlDelCreditoNoFinanciero popular c v l =
      some (if sancionaA (if popular then .noFinancieraPopular else .noFinancieraSocietaria) =
        .deCompanias then .superintendenciaDeCompanias else .superintendenciaDeEconomiaPopular) := by
  cases popular <;> simp [controlDelCreditoNoFinanciero, h, sancionaA, controlaA]

/-- Art. 276: la superintendencia inicia la investigación "dentro del plazo de treinta días
contados desde la recepción de cualquier denuncia puesta en su conocimiento por la
Junta". -/
def investigacionIniciadaATiempo (diasDesdeLaDenuncia : Nat) : Bool :=
  decide (diasDesdeLaDenuncia ≤ 30)

/-! ## Art. 388: la Contraloría y las superintendencias -/

/-- Materia de un acto de control sobre una entidad financiera pública. -/
inductive MateriaDeControl where
  | actividadFinanciera
  | gestionAdministrativaDeRecursosPublicos
  deriving Repr, DecidableEq

/-- Organismo que hace el control. -/
inductive OrganoControlador where
  | superintendencia
  | contraloria
  deriving Repr, DecidableEq

/-- Art. 388: la Contraloría controla "exclusivamente en el uso de recursos públicos en la
gestión administrativa de las entidades del sector financiero público" y su control "no
tiene alcance ni abarca las actividades financieras". Los actos "fuera del ámbito y
competencia de cada organismo de control, serán nulos de pleno derecho". -/
def actoDeControlValido (o : OrganoControlador) (m : MateriaDeControl) : Bool :=
  match o, m with
  | .superintendencia, .actividadFinanciera => true
  | .contraloria, .gestionAdministrativaDeRecursosPublicos => true
  | _, _ => false

/-- Cada materia tiene un solo órgano competente. -/
theorem un_solo_competente (m : MateriaDeControl) :
    actoDeControlValido .superintendencia m = !actoDeControlValido .contraloria m := by
  cases m <;> rfl

/-- Un examen de la Contraloría sobre la cartera de créditos es nulo. -/
example : actoDeControlValido .contraloria .actividadFinanciera = false := by decide

/-! ## Arts. 439 y 476: servicios auxiliares -/

/-- Parte del control de una compañía de servicios auxiliares. -/
inductive AspectoDeControl where
  | societario
  | servicioPrestado
  deriving Repr, DecidableEq

/-- Art. 439: "El control societario de estas compañías está a cargo de la
Superintendencia de Compañías, Valores y Seguros" y los servicios los controla la
Superintendencia de Bancos. Art. 476: en el sector popular y solidario el control
societario es de la Superintendencia de Compañías o de la de Economía Popular y Solidaria,
"según el caso", y los servicios "serán controlados por la Superintendencia de Economía
Popular y Solidaria". `organizacionPopular` es si la entidad auxiliar es una organización
de la economía popular y no una compañía. -/
def controlDeAuxiliar (sectorPopular organizacionPopular : Bool) : AspectoDeControl →
    Superintendencia
  | .societario =>
    if sectorPopular && organizacionPopular then .deEconomiaPopularYSolidaria else .deCompanias
  | .servicioPrestado => if sectorPopular then .deEconomiaPopularYSolidaria else .deBancos

/-- Una compañía auxiliar de un banco siempre tiene dos controles distintos. -/
theorem auxiliar_privada_dos_controles (o : Bool) :
    controlDeAuxiliar false o .societario ≠ controlDeAuxiliar false o .servicioPrestado := by
  cases o <;> decide

/-! ## Arts. 281 a 283: tipos de supervisión -/

/-- Perfil de riesgo que asigna el organismo de control. -/
inductive PerfilDeRiesgo where
  | muyBajo
  | bajo
  | medio
  | alto
  | critico
  deriving Repr, DecidableEq

/-- Tipo de supervisión. -/
inductive TipoDeSupervision where
  | preventiva
  | correctiva
  | intensiva
  deriving Repr, DecidableEq

/-- Art. 283: la intensiva se aplica también a las entidades "que registren pérdidas en los
dos últimos trimestres o cuando la proyección de sus negocios indique que dentro de los dos
trimestres siguientes podrían caer por debajo del nivel mínimo de patrimonio técnico
requerido". Hacen falta pérdidas en los dos trimestres (I-1449). -/
def supervisionIntensivaPorResultados (perdidaUltimo perdidaPenultimo proyectaDeficiencia : Bool) :
    Bool :=
  (perdidaUltimo && perdidaPenultimo) || proyectaDeficiencia

/-- Art. 281: la preventiva es para las entidades "de muy bajo o bajo perfil de riesgo".
Art. 282: la correctiva, para las "de perfil de riesgo medio". Art. 283: la intensiva, para
las "de perfil de riesgo alto y crítico" y las que cumplen la condición de resultados. -/
def tipoDeSupervision (p : PerfilDeRiesgo) (porResultados : Bool) : TipoDeSupervision :=
  if porResultados then .intensiva
  else match p with
    | .muyBajo | .bajo => .preventiva
    | .medio => .correctiva
    | .alto | .critico => .intensiva

/-- Una entidad de bajo riesgo con dos trimestres de pérdidas pasa a la intensiva. -/
example : tipoDeSupervision .bajo (supervisionIntensivaPorResultados true true false) = .intensiva ∧
    tipoDeSupervision .bajo (supervisionIntensivaPorResultados true false false) = .preventiva := by
  decide

/-! ## Arts. 284, 286 y 287: programa de supervisión intensiva -/

/-- Quién prepara el programa. -/
inductive AutorDelPrograma where
  | laEntidad
  | laCabezaDelGrupo
  | elOrganismoDeControl
  deriving Repr, DecidableEq

/-- Art. 284: lo prepara la entidad; "En el caso de una subsidiaria, el programa de
supervisión intensiva deberá ser presentado por la entidad que hace cabeza del grupo
financiero." Si no se presenta en el plazo fijado, "el organismo de control lo preparará e
impondrá su implementación". -/
def autorDelPrograma (esSubsidiaria presentadoATiempo : Bool) : AutorDelPrograma :=
  if !presentadoATiempo then .elOrganismoDeControl
  else if esSubsidiaria then .laCabezaDelGrupo
  else .laEntidad

/-- Art. 284: el programa "en ningún caso podrá tener un plazo superior a dos años"; el de
deficiencia patrimonial "no podrá superar, bajo ninguna circunstancia, los trescientos
sesenta días". Plazo en días; dos años son 730. -/
def plazoDelProgramaValido (porDeficienciaPatrimonial : Bool) (dias : Nat) : Bool :=
  decide (dias ≤ if porDeficienciaPatrimonial then 360 else 730)

/-- Situación de una entidad con deficiencia de patrimonio técnico. -/
inductive EstadoDeLaDeficiencia where
  | cubierta
  | enPlazo
  /-- Pasó el plazo del Art. 190.1 sin cubrirla. -/
  | incumplida
  /-- Art. 284: "este hecho constituirá causal de liquidación forzosa de la entidad". -/
  | causalDeLiquidacion
  deriving Repr, DecidableEq

/-- Arts. 190.1 y 284: la deficiencia se cubre "en un plazo máximo de tres meses" (Art.
190.1). El programa puede seguir hasta 360 días; "Cumplido este plazo, y de persistir la
deficiencia patrimonial, este hecho constituirá causal de liquidación forzosa de la entidad"
(Art. 284). Los dos plazos conviven (I-1448). -/
def estadoDeLaDeficiencia (persiste : Bool) (meses diasDelPrograma : Nat) : EstadoDeLaDeficiencia :=
  if !persiste then .cubierta
  else if 360 < diasDelPrograma then .causalDeLiquidacion
  else if deficienciaCubiertaATiempo meses then .enPlazo
  else .incumplida

example : estadoDeLaDeficiencia true 5 150 = .incumplida ∧
    estadoDeLaDeficiencia true 12 361 = .causalDeLiquidacion ∧
    estadoDeLaDeficiencia false 12 361 = .cubierta := by decide

/-- Cómo sigue la entidad después del programa. -/
inductive SalidaDelPrograma where
  /-- Art. 286: "la entidad financiera recobrará su normal funcionamiento". -/
  | normalFuncionamiento
  /-- Art. 286: "podrá terminar de forma anticipada, por disposición del organismo de
  control". -/
  | terminacionAnticipada
  | fusionExtraordinaria
  | exclusionDeActivosYPasivos
  | liquidacionForzosa
  deriving Repr, DecidableEq

/-- Salidas posibles. Art. 286: si cumple los objetivos en plazo, la entidad vuelve a la
normalidad; si incumple, el programa puede terminar antes. Art. 287: "El incumplimiento
sustancial del programa de supervisión intensiva será causal para instrumentar una fusión
extraordinaria, disponer la exclusión de activos y pasivos o la liquidación forzosa de la
entidad financiera." Que sea sustancial lo califica el organismo de control. -/
def salidasDelPrograma (cumplioEnPlazo incumplimientoSustancial : Bool) : List SalidaDelPrograma :=
  if cumplioEnPlazo then [.normalFuncionamiento]
  else if incumplimientoSustancial then
    [.terminacionAnticipada, .fusionExtraordinaria, .exclusionDeActivosYPasivos, .liquidacionForzosa]
  else [.terminacionAnticipada]

/-- Un incumplimiento menor no permite liquidar. -/
example : SalidaDelPrograma.liquidacionForzosa ∉ salidasDelPrograma false false := by decide

/-! ## Art. 288: reserva de la supervisión -/

/-- Art. 288: los programas de supervisión intensiva y su sustento "serán reservados por el
plazo de veinticinco años"; la información de la preventiva y la correctiva, "por el plazo
de quince años". -/
def aniosDeReservaDeSupervision : TipoDeSupervision → Nat
  | .intensiva => 25
  | .preventiva | .correctiva => 15

/-- La información sigue reservada. El plazo corre desde la fecha del programa o del
documento (I-1450). -/
def supervisionReservada (t : TipoDeSupervision) (fecha hoy : CodigoCivil.Fecha) : Bool :=
  CodigoCivil.actoEnPlazo (CodigoCivil.finPlazoAnios fecha (aniosDeReservaDeSupervision t)) hoy

example : supervisionReservada .intensiva ⟨2006, 5, 2⟩ ⟨2026, 5, 2⟩ = true ∧
    supervisionReservada .correctiva ⟨2006, 5, 2⟩ ⟨2026, 5, 2⟩ = false := by decide

/-- La supervisión se reserva más tiempo que un informe de auditoría (Art. 235). -/
theorem supervision_mas_reservada (t : TipoDeSupervision) : 10 < aniosDeReservaDeSupervision t := by
  cases t <;> decide

end LeyesEcuador.CodigoMonetario
