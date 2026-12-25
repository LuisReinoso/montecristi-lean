import LeyesEcuador.CodigoCivil.CivilAcueducto
import LeyesEcuador.COGEP.Terminos

/-!
# Servidumbres de agua (Ley Orgánica de Recursos Hídricos, Arts. 98 a 104)

Autor: Daniel Sánchez

Cuándo un predio soporta el acueducto de otro, qué se indemniza, qué puede hacer el dueño del predio
sirviente y cuándo se extingue la servidumbre. `CodigoCivil/CivilAcueducto.lean` ya usaba los Arts. 98
y 102 para decir qué queda del Código Civil (I-1543); aquí se prueba en qué coincide con el texto.

Fuente: Ley Orgánica de Recursos Hídricos, Usos y Aprovechamiento del Agua, R.O.-2S. 305,
6-VIII-2014, copia de Ediciones Legales (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.RecursosHidricos

open COGEP (Fecha ultimoDiaDelPlazo)

/-! ## Art. 98: tipos e indemnización -/

/-- Art. 98: dos tipos de servidumbre. -/
inductive TipoDeServidumbre where
  /-- "Las que sin intervención humana hacen que un predio se beneficie del agua". -/
  | natural
  | forzosa
  deriving DecidableEq, Repr

/-- Art. 98: "Todo predio está sujeto a servidumbre de acueducto y sus conexas" "a favor de otro predio
que carezca del agua necesaria, ordenado por las autoridades respectivas". -/
def procedeLaForzosa (careceDelAguaNecesaria laOrdenaLaAutoridad : Bool) : Bool :=
  careceDelAguaNecesaria && laOrdenaLaAutoridad

/-- Lo que paga quien recibe la servidumbre. Art. 98: "El titular de la servidumbre de acueducto y sus
conexas deberá indemnizar al titular del predio en función de los daños que se causen por el
establecimiento de la servidumbre". Se suman los daños, sin recargo; la natural, que existe sin
intervención humana, no se establece ni se indemniza (I-2920). -/
def indemnizacion (t : TipoDeServidumbre) (danios : List Nat) : Nat :=
  match t with
  | .natural => 0
  | .forzosa => danios.sum

/-- `CivilAcueducto.lean` calcula lo mismo que el Art. 98 cuando los daños son el suelo perdido y los
demás perjuicios. -/
theorem indemnizacion_coincide_con_el_civil (suelo otros : Nat) :
    indemnizacion .forzosa [suelo, otros] =
      CodigoCivil.Acueducto.indemnizacionPorAcueducto suelo otros := by
  simp [indemnizacion, CodigoCivil.Acueducto.indemnizacionPorAcueducto]

/-- Sin daños no hay indemnización, aunque el canal cruce el predio. El Art. 904 del Código Civil sí
paga el terreno ocupado más el diez por ciento. -/
example : indemnizacion .forzosa [] = 0 ∧
    CodigoCivil.Acueducto.pagoPorAcueducto (usd 400) 0 0 = usd 440 := by decide

/-! ## Arts. 98 y 101: qué puede usar el dueño del predio sirviente -/

/-- Para qué quiere el agua que pasa por su predio. -/
inductive UsoDelSirviente where
  | domestico
  | abrevadero
  | riego
  | otro
  deriving DecidableEq, Repr

/-- Art. 98: el titular del predio puede utilizar las obras "únicamente para uso doméstico y abrevadero
de animales siempre y cuando no las destruya, cause contaminación o afecte a derechos de terceros". -/
def puedeUsarLasObras (u : UsoDelSirviente) (destruye contamina afectaATerceros : Bool) : Bool :=
  (u == .domestico || u == .abrevadero) && !destruye && !contamina && !afectaATerceros

/-- Art. 101: las aguas que cruzan el predio "podrá utilizarlas únicamente para menesteres domésticos,
sin desviarlas, contaminarlas ni afectar a derechos de terceros". -/
def puedeUsarElAgua (u : UsoDelSirviente) (desvia contamina afectaATerceros : Bool) : Bool :=
  u == .domestico && !desvia && !contamina && !afectaATerceros

/-- Los Arts. 98 y 101 chocan en el ganado: las obras se pueden usar como abrevadero, pero el agua que
corre por ellas solo para menesteres domésticos (I-2921). En lo demás dicen lo mismo. -/
theorem solo_difieren_en_el_abrevadero (u : UsoDelSirviente) :
    puedeUsarLasObras u false false false = puedeUsarElAgua u false false false ↔ u ≠ .abrevadero := by
  cases u <;> decide

/-! ## Art. 100: actividades prohibidas junto al acueducto -/

/-- Lo que se quiere hacer junto al acueducto. -/
inductive ActividadJuntoAlAcueducto where
  | agropecuariaUObraNueva
  | apacentar
  | verterDesechos
  | forestal
  deriving DecidableEq, Repr

/-- Art. 100: no se autorizan "actividades agropecuarias o construcciones y, en general, obras nuevas
en los espacios laterales del acueducto"; se prohíbe "apacentar animales junto a la acequia o
acueductos abiertos" y "verter desechos o aguas contaminadas en las zonas de protección hídrica"; y
las actividades forestales "cuando los acueductos estén entubados o embaulados". -/
def prohibidaPorElArt100 (a : ActividadJuntoAlAcueducto) (acueductoAbierto : Bool) : Bool :=
  match a with
  | .agropecuariaUObraNueva => true
  | .apacentar => acueductoAbierto
  | .verterDesechos => true
  | .forestal => !acueductoAbierto

/-- El ganado y los árboles se prohíben en casos opuestos: el uno junto a la acequia abierta, los otros
sobre el acueducto enterrado. -/
theorem ganado_y_arboles_opuestos (abierto : Bool) :
    prohibidaPorElArt100 .apacentar abierto = !prohibidaPorElArt100 .forestal abierto := by
  cases abierto <;> rfl

/-- Art. 99: la Autoridad dispone "la remediación de las filtraciones, derrames o cualquier otro
perjuicio que se impute a defectos de construcción, conservación, operación y preservación". -/
def correspondeRemediar (hayPerjuicio porDefectoDeLaObra : Bool) : Bool :=
  hayPerjuicio && porDefectoDeLaObra

/-! ## Arts. 102 y 103: extinción -/

/-- Situación de una servidumbre. -/
structure EstadoDeServidumbre where
  obrasNoEjecutadasEnPlazo : Bool := false
  /-- Meses completos sin uso y si pasó algún día más. -/
  mesesSinUso : Nat := 0
  algunDiaMas : Bool := false
  faltaDeUsoJustificada : Bool := false
  objetoCumplido : Bool := false
  usoDistintoDelAutorizado : Bool := false
  esTemporal : Bool := false
  terminoElPlazo : Bool := false
  deriving DecidableEq, Repr

/-- Más de un año sin uso. -/
def masDeUnAnio (meses : Nat) (algunDiaMas : Bool) : Bool :=
  decide (12 < meses) || (meses == 12 && algunDiaMas)

/-- Art. 102: se extinguen por "Falta de ejecución de las obras ordenadas por la autoridad competente en
el plazo establecido"; "Falta injustificada de uso por más de un año"; "Cumplimiento del objeto para el
cual se autorizó la servidumbre"; "Distinta utilización del uso autorizado"; y "Por finalización del
plazo en caso de la servidumbre temporal". -/
def extinguida (s : EstadoDeServidumbre) : Bool :=
  s.obrasNoEjecutadasEnPlazo ||
    (!s.faltaDeUsoJustificada && masDeUnAnio s.mesesSinUso s.algunDiaMas) || s.objetoCumplido ||
    s.usoDistintoDelAutorizado || (s.esTemporal && s.terminoElPlazo)

/-- La misma servidumbre con los campos de `CivilAcueducto.lean`. -/
def comoEnElCivil (s : EstadoDeServidumbre) : CodigoCivil.Acueducto.ExtincionDeAgua where
  obrasNoEjecutadasATiempo := s.obrasNoEjecutadasEnPlazo
  mesesSinUso := s.mesesSinUso
  algunDiaMas := s.algunDiaMas
  faltaDeUsoJustificada := s.faltaDeUsoJustificada
  objetoCumplido := s.objetoCumplido
  usoDistintoDelAutorizado := s.usoDistintoDelAutorizado
  finDelPlazoTemporal := s.esTemporal && s.terminoElPlazo

/-- El modelo del Código Civil y este extinguen las mismas servidumbres. -/
theorem extincion_coincide_con_el_civil (s : EstadoDeServidumbre) :
    extinguida s = CodigoCivil.Acueducto.extinguidaPorLaLeyDeAguas (comoEnElCivil s) := by
  simp only [extinguida, CodigoCivil.Acueducto.extinguidaPorLaLeyDeAguas, comoEnElCivil, masDeUnAnio]
  cases s.obrasNoEjecutadasEnPlazo <;> cases s.objetoCumplido <;>
    cases s.usoDistintoDelAutorizado <;> cases s.esTemporal <;> cases s.terminoElPlazo <;> simp <;> rfl

/-- El fin de un plazo extingue la servidumbre temporal y ninguna otra. -/
theorem el_plazo_solo_extingue_la_temporal :
    extinguida { terminoElPlazo := true } = false ∧
      extinguida { esTemporal := true, terminoElPlazo := true } = true := by
  decide

/-- Doce meses exactos sin uso no la extinguen; un día más, sí. -/
example : extinguida { mesesSinUso := 12 } = false ∧
    extinguida { mesesSinUso := 12, algunDiaMas := true } = true ∧
    extinguida { mesesSinUso := 40, faltaDeUsoJustificada := true } = false := by decide

/-- El mismo borde con fechas: cuándo han pasado más de doce meses desde el último uso. -/
def sinUsoMasDeUnAnio (ultimoUso hoy : Fecha) : Bool :=
  !hoy.noDespuesDe (ultimoDiaDelPlazo ultimoUso 12)

example : sinUsoMasDeUnAnio ⟨2025, 12, 25⟩ ⟨2026, 12, 25⟩ = false ∧
    sinUsoMasDeUnAnio ⟨2025, 12, 25⟩ ⟨2026, 12, 26⟩ = true := by decide

/-- De quién son los bienes que ocupaba la servidumbre. -/
inductive Titular where
  | servidumbre
  | predioSirviente
  deriving DecidableEq, Repr

/-- Art. 103: "Declarada extinguida la servidumbre se revierten los bienes que fueron afectados por ella
a la propiedad y uso exclusivo del predio sirviente". Hace falta la declaración: que se cumpla la causal
no basta. -/
def titularDeLosBienes (s : EstadoDeServidumbre) (declaradaExtinguida : Bool) : Titular :=
  if extinguida s && declaradaExtinguida then .predioSirviente else .servidumbre

/-- Un año y un día sin uso, sin declaración, no devuelve los bienes. -/
example : titularDeLosBienes { mesesSinUso := 12, algunDiaMas := true } false = .servidumbre ∧
    titularDeLosBienes { mesesSinUso := 12, algunDiaMas := true } true = .predioSirviente := by decide

/-! ## Art. 104: quién cobra -/

/-- Art. 104: el valor "será entregado al propietario o al poseedor legítimo del predio". El trámite va
ante el juez de lo civil, no ante la Autoridad del Agua. -/
def cobraLaIndemnizacion (esPropietario esPoseedorLegitimo : Bool) : Bool :=
  esPropietario || esPoseedorLegitimo

end LeyesEcuador.RecursosHidricos
