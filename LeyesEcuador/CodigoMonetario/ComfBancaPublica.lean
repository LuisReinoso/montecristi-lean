import LeyesEcuador.CodigoCivil.Prescripcion
import LeyesEcuador.CodigoMonetario.ComfPrudencia
import LeyesEcuador.CodigoMonetario.ComfEntidades

/-!
# Sector financiero público (Código Orgánico Monetario y Financiero, Arts. 373 a 375, 377, 382 a 384 y 386, con los Arts. 410 y 415)

Autor: Daniel Sánchez

El directorio de una entidad financiera pública y su voto dirimente, los requisitos
de delegados y gerente, qué operaciones suben al directorio, los aumentos de
capital, las operaciones que necesitan permiso de la Junta y las exenciones y la
prescripción que favorecen a la banca pública.

Los Arts. 410 y 415 repiten dos de estas reglas para las entidades privadas.
-/

namespace LeyesEcuador.CodigoMonetario

/-! ## Art. 373: directorio -/

/-- Art. 373: "Un delegado permanente del Presidente de la República", "Los titulares de tres
secretarías de Estado" y "El titular de la secretaría de Estado a cargo de la política
económica". Miembros del directorio. -/
def miembrosDirectorioPublico : Nat := 1 + 3 + 1

/-- Es un directorio de tamaño permitido también para una privada (Art. 409). -/
theorem directorio_publico_como_privado : directorioPrivadoValido miembrosDirectorioPublico = true := by
  decide

/-- Art. 373: el delegado del Presidente preside y "tendrá voto dirimente". Con más votos a favor
que en contra se aprueba; en un empate decide el voto de quien preside (I-1452). -/
def aprobadoEnDirectorioPublico (aFavor enContra : Nat) (presidenteAFavor : Bool) : Bool :=
  decide (enContra < aFavor) || (aFavor == enContra && presidenteAFavor)

/-- El voto dirimente no cambia una votación sin empate. -/
theorem dirimente_solo_en_empate {f c : Nat} (h : f ≠ c) (p q : Bool) :
    aprobadoEnDirectorioPublico f c p = aprobadoEnDirectorioPublico f c q := by
  have : (f == c) = false := by simp [h]
  simp [aprobadoEnDirectorioPublico, this]

example : aprobadoEnDirectorioPublico 2 2 true = true ∧
    aprobadoEnDirectorioPublico 2 2 false = false := by decide

/-- Art. 373: la designación de directores y representantes se notifica a la superintendencia
"dentro del plazo de ocho días de su designación", igual que en el Art. 409. -/
def notificacionPublicaATiempo : Nat → Bool := notificacionDesignacionATiempo

/-! ## Arts. 374 y 377: requisitos de delegados y gerente -/

/-- Datos de quien aspira a ser delegado o gerente general. -/
structure CandidatoBancaPublica where
  ecuatoriano : Bool
  /-- Nivel del título en las áreas que pide el artículo: 3 o 4. -/
  nivelDelTitulo : Nat
  aniosDeExperiencia : Nat
  conflictoDeInteres : Bool
  cumpleRequisitosDeServidor : Bool
  deriving Repr, DecidableEq

/-- Requisitos comunes con un nivel de título mínimo. -/
def cumpleRequisitosPublicos (nivel : Nat) (c : CandidatoBancaPublica) : Bool :=
  c.ecuatoriano && decide (nivel ≤ c.nivelDelTitulo) && decide (5 ≤ c.aniosDeExperiencia) &&
    !c.conflictoDeInteres && c.cumpleRequisitosDeServidor

/-- Art. 374: los delegados permanentes necesitan ser profesionales "de tercer nivel" y tener
"Experiencia profesional en áreas relacionadas de por lo menos cinco años". -/
def aptoParaDelegado : CandidatoBancaPublica → Bool := cumpleRequisitosPublicos 3

/-- Art. 377: el Gerente General necesita "Título profesional de cuarto nivel" y "Experiencia
profesional en áreas relacionadas de por lo menos cinco años". -/
def aptoParaGerentePublico : CandidatoBancaPublica → Bool := cumpleRequisitosPublicos 4

/-- Quien puede ser gerente puede ser delegado; al revés, hace falta el cuarto nivel. -/
theorem gerente_apto_para_delegado (c : CandidatoBancaPublica)
    (h : aptoParaGerentePublico c = true) : aptoParaDelegado c = true := by
  simp only [aptoParaGerentePublico, aptoParaDelegado, cumpleRequisitosPublicos, Bool.and_eq_true,
    decide_eq_true_eq] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩, h5⟩

example : aptoParaGerentePublico ⟨true, 3, 12, false, true⟩ = false := by decide

/-! ## Arts. 375 y 410: qué operaciones llegan al directorio -/

/-- Clase de operación para el directorio. -/
inductive ClaseDeOperacion where
  | activaOContingente
  | pasiva
  deriving Repr, DecidableEq

/-- Lo que hace el directorio con una operación. -/
inductive IntervencionDelDirectorio where
  | aprueba
  | conoce
  | ninguna
  deriving Repr, DecidableEq

/-- Art. 375, numeral 5, y Art. 410, numeral 3: el directorio debe "Aprobar las operaciones
activas y contingentes que individualmente excedan el 2% del patrimonio técnico, y sus
garantías, y conocer las operaciones pasivas que superen dicho porcentaje". -/
def intervencionDelDirectorio (c : ClaseDeOperacion) (monto patrimonioTecnico : Nat) :
    IntervencionDelDirectorio :=
  if monto * 100 ≤ patrimonioTecnico * 2 then .ninguna
  else match c with
    | .activaOContingente => .aprueba
    | .pasiva => .conoce

/-- Con patrimonio técnico de US$ 50 millones, el umbral es US$ 1 millón. -/
example : intervencionDelDirectorio .activaOContingente (usd 1000000) (usd 50000000) = .ninguna ∧
    intervencionDelDirectorio .activaOContingente (usd 1000001) (usd 50000000) = .aprueba ∧
    intervencionDelDirectorio .pasiva (usd 1000001) (usd 50000000) = .conoce := by decide

/-- Todo crédito que llega al límite del 10 % del Art. 210 pasó por el directorio. -/
theorem credito_al_limite_pasa_por_directorio {m pt : Nat} (hp : 0 < pt) (h : pt * 10 ≤ m * 100) :
    intervencionDelDirectorio .activaOContingente m pt = .aprueba := by
  have : ¬ m * 100 ≤ pt * 2 := by omega
  simp [intervencionDelDirectorio, this]

/-- Quién ejerce una función del Art. 375. -/
inductive OrganoDeDecision where
  | directorio
  | juntaGeneralDeAccionistas
  deriving Repr, DecidableEq

/-- Art. 375: "En el caso de la entidad financiera pública a cargo del financiamiento a los
Gobiernos Autónomos Descentralizados, las funciones de los numerales 14 y 17 serán resueltas
por la Junta General de Accionistas": designar auditores y repartir utilidades. -/
def quienResuelve375 (financiaGobiernosAutonomos : Bool) (numeral : Nat) : OrganoDeDecision :=
  if financiaGobiernosAutonomos && (numeral == 14 || numeral == 17) then .juntaGeneralDeAccionistas
  else .directorio

example : quienResuelve375 true 17 = .juntaGeneralDeAccionistas ∧
    quienResuelve375 false 17 = .directorio := by decide

/-! ## Arts. 382 a 384 y 415: capital, operaciones e inversiones -/

/-- Art. 382: el capital puede aumentar "por disposición del directorio o por norma de carácter
general que expida la Junta". "Cuando se comprometan recursos del Presupuesto General del
Estado para los aumentos de capital suscrito y pagado, se requerirá dictamen previo del ente
rector de las finanzas públicas." -/
def aumentoDeCapitalPublicoValido (disponeDirectorio normaDeLaJunta usaPresupuestoDelEstado
    dictamen : Bool) : Bool :=
  (disponeDirectorio || normaDeLaJunta) && (!usaPresupuestoDelEstado || dictamen)

example : aumentoDeCapitalPublicoValido true false true false = false := by decide

/-- Art. 383: las públicas hacen las operaciones del Art. 194 "previa autorización del organismo de
control pertinente"; para "aquellas operaciones no determinadas en este Código deberán obtener
la autorización de la Junta". Art. 415: las privadas hacen las del Art. 194 "que fueren
previamente autorizadas por la Superintendencia de Bancos" y necesitan a la Junta para las "no
definidas en este Código". -/
def operacionHabilitada (operacion : Option (LiteralDeOperacion × Nat))
    (autorizaElControl autorizaLaJunta : Bool) : Bool :=
  match operacion with
  | some o => operacionesPublicoYPrivado.contains o && autorizaElControl
  | none => autorizaLaJunta

/-- Una operación nueva (`none`) no se habilita con el permiso de la superintendencia. -/
example : operacionHabilitada none true false = false := by decide
example : operacionHabilitada (some (.activa, 1)) true false = true := by decide

/-- Art. 384: las públicas que "a la fecha de vigencia de este Código posean inversiones en el
capital de entidades financieras de derecho privado, de seguros y valores por un porcentaje
superior al 50% del capital, podrán mantener dichas inversiones" y "deberán consolidar sus
estados financieros". -/
def puedeMantenerInversion (laTeniaAlEntrarEnVigencia : Bool) (participacionPb : Nat) : Bool :=
  laTeniaAlEntrarEnVigencia && decide (5000 < participacionPb)

/-- Toda inversión que se puede mantener es en una subsidiaria (Art. 164); por eso se
consolida. -/
theorem inversion_mantenida_es_subsidiaria {t : Bool} {p : Nat}
    (h : puedeMantenerInversion t p = true) (i : Bool) : relacionSocietaria p i = .subsidiaria := by
  simp only [puedeMantenerInversion, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [relacionSocietaria, h.2]

/-! ## Art. 386: exenciones y prescripción -/

/-- Tributos que nombra el Art. 386. -/
inductive TributoDeBancaPublica where
  | impuestoSobreActosYContratos
  | ivaPorServicios
  | emisionDeTitulos
  | alcabalaYRegistro
  deriving Repr, DecidableEq

/-- Art. 386: las públicas y el Banco Central están exentos "de toda clase de impuestos fiscales,
municipales y especiales con excepción del impuesto al valor agregado por servicios", de los
impuestos "por la emisión de títulos y obligaciones de carácter financiero" y "Del impuesto de
alcabala, de registro y sus respectivos adicionales". -/
def exentaBancaPublica : TributoDeBancaPublica → Bool
  | .ivaPorServicios => false
  | _ => true

/-- Art. 386: "La prescripción de las acciones para la recuperación de sus créditos, se operarán en
el doble del tiempo establecido para la prescripción de las acciones en general." Se duplican los
dos plazos del Art. 2415 del Código Civil (I-1453): diez años para la vía ejecutiva y veinte para
extinguir la acción. Duplicar el plazo es contar cada dos meses como uno. -/
def estadoDeLaAccionPublica (ejecutiva : Bool) (mesesDesdeExigible : Nat) :
    CodigoCivil.EstadoDeLaAccion :=
  CodigoCivil.estadoDeLaAccion ejecutiva (mesesDesdeExigible / 2)

example : estadoDeLaAccionPublica true 119 = .ejecutiva ∧ estadoDeLaAccionPublica true 120 = .ordinaria ∧
    estadoDeLaAccionPublica true 239 = .ordinaria ∧ estadoDeLaAccionPublica true 240 = .prescrita := by
  decide

/-- La acción de un banco público prescribe justo a los veinte años. -/
theorem prescripcion_publica_veinte_anios (e : Bool) (m : Nat) :
    estadoDeLaAccionPublica e m = .prescrita ↔ 240 ≤ m := by
  simp only [estadoDeLaAccionPublica, CodigoCivil.estadoDeLaAccion]
  by_cases h : 240 ≤ m
  · have h' : 120 ≤ m / 2 := by omega
    simp [h, h']
  · have h' : ¬ 120 ≤ m / 2 := by omega
    simp only [h', ↓reduceIte, h, iff_false]
    split <;> simp

end LeyesEcuador.CodigoMonetario
