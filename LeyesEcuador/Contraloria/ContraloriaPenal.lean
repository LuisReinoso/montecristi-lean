import LeyesEcuador.Constitucion.ServicioPublico

/-!
# Indicios de responsabilidad penal (Ley Orgánica de la Contraloría General del Estado, Arts. 65, 66, 66.1, 67 y 68)

Autor: Daniel Sánchez

Qué hace la Contraloría cuando una auditoría encuentra indicios de un delito, por
dónde pasa el informe y qué efectos tiene la sentencia.

El Art. 65 todavía remite a artículos del Código Penal y del Código de Procedimiento Penal;
el COIP mandó leer esos nombres como "Código Orgánico Integral Penal"
(I-2819). La Corte Constitucional resolvió que la acción penal por
peculado y enriquecimiento ilícito no necesita un informe previo de la Contraloría
(5-13-IN/19).
-/

namespace LeyesEcuador.Contraloria

/-! ## Arts. 65, 66 y 67: el camino del informe -/

/-- Quién encuentra los indicios. -/
inductive QuienLosEncuentra where
  | auditorDeLaContraloria
  | auditoriaInterna
  deriving Repr, DecidableEq

/-- Pasos que sigue un informe con indicios. -/
inductive PasoDelInforme where
  /-- El jefe de auditoría interna comunica a la Contraloría. -/
  | comunicarALaContraloria
  | vistoBuenoDelSupervisor
  | aprobacionDelContralorODelegado
  | remisionALaFiscalia
  deriving Repr, DecidableEq

/-- Art. 65, numeral 1: el jefe de equipo, "previo visto bueno del supervisor, dará a conocer
el informe respectivo al Contralor General o a sus delegados, quienes luego de aprobarlo lo
remitirán al Ministerio Público, con la evidencia acumulada". Hoy es la Fiscalía General del
Estado.

Art. 66: si los hechos los evidencia la auditoría interna, "el jefe de la misma comunicará
inmediatamente el particular a la Contraloría General del Estado y, en lo demás, se observará
el procedimiento establecido en el mismo artículo". -/
def caminoDelInforme : QuienLosEncuentra → List PasoDelInforme
  | .auditorDeLaContraloria =>
    [.vistoBuenoDelSupervisor, .aprobacionDelContralorODelegado, .remisionALaFiscalia]
  | .auditoriaInterna =>
    [.comunicarALaContraloria, .vistoBuenoDelSupervisor, .aprobacionDelContralorODelegado,
      .remisionALaFiscalia]

/-- La auditoría interna no va directo a la Fiscalía: su camino es el de la Contraloría con un
paso más al principio. -/
theorem auditoria_interna_pasa_por_la_contraloria :
    caminoDelInforme .auditoriaInterna =
      .comunicarALaContraloria :: caminoDelInforme .auditorDeLaContraloria := rfl

/-- Tipos de delito que un informe puede señalar. -/
inductive TipoDeIndicio where
  /-- Los del Art. 65: peculado, enriquecimiento ilícito y otros. -/
  | delitosDelArt65
  /-- Los del Art. 67. -/
  | otrosContraLaAdministracion
  deriving Repr, DecidableEq

/-- Art. 67: si hay indicios "respecto de delitos contra la administración pública y otros que
afecten a los intereses del Estado y de sus instituciones", los resultados se presentan a la
Fiscalía y "se considerará el trámite previsto en el artículo 65 de esta Ley". El camino no
depende del delito. -/
def caminoSegunElDelito (_t : TipoDeIndicio) (q : QuienLosEncuentra) : List PasoDelInforme :=
  caminoDelInforme q

/-! ## Informe de la Contraloría y acción penal -/

/-- Art. 581.1 del COIP: "En ningún caso estos informes constituyen un requisito de admisibilidad o
procedibilidad para el ejercicio de la acción penal por parte de la Fiscalía." El Art. 65 de esta ley
solo dice qué hacer con un informe que existe. La sentencia 5-13-IN/19 había resuelto lo mismo para el
peculado y el enriquecimiento ilícito. -/
def fiscaliaPuedeActuar (hayElementos : Bool) (_hayInformeDeLaContraloria : Bool) : Bool :=
  hayElementos

/-- Con o sin informe, la respuesta es la misma. -/
theorem el_informe_no_es_requisito (h : Bool) :
    fiscaliaPuedeActuar h true = fiscaliaPuedeActuar h false := rfl

/-! ## Art. 65, numeral 3, y Art. 68: después de la sentencia -/

/-- Art. 65, numeral 3: la copia de la sentencia ejecutoriada se remite al órgano de personal
"para la inhabilitación permanente en el desempeño de cargos y funciones públicas". -/
def inhabilitacionPermanente (condenaEjecutoriada : Bool) : Bool := condenaEjecutoriada

/-- La inhabilitación del Art. 65 es también la del Art. 233 de la Constitución para el empleo
público, si la condena es por uno de los delitos que ella nombra. -/
theorem inhabilitacion_como_art233 (c : Bool) :
    inhabilitacionPermanente c =
      Constitucion.inhabilitadoPorCorrupcion c .empleoOCargoPublico := by
  cases c <;> rfl

/-- Art. 68: ejecutoriada la sentencia penal, el juez liquida los daños "de igual manera que en
los casos en los cuales se hubiere deducido acusación particular, a pesar de que ésta no se
hubiere presentado". -/
def seLiquidanLosDanios (condenaEjecutoriada _huboAcusacionParticular : Bool) : Bool :=
  condenaEjecutoriada

/-! ## Art. 66.1: bienes en paraísos fiscales -/

/-- Lo que resulta del examen especial de una declaración patrimonial. -/
structure ExamenDeParaisosFiscales where
  /-- La persona está sujeta a la ley de la consulta popular del 19-II-2017. -/
  sujetoALaLeyDeLaConsulta : Bool
  /-- La Contraloría pidió información al exterior. -/
  cursoPedidosDeInformacion : Bool
  esPropietarioDirectoOIndirecto : Bool
  hayIndiciosPenales : Bool
  deriving Repr, DecidableEq

/-- Art. 66.1: "luego de que obligatoriamente curse pedidos de información a sus instituciones
pares, a registros públicos o a agentes residentes de jurisdicciones del exterior", si se
detecta que son "propietarios directos e indirectos de bienes o capitales, de cualquier
naturaleza, en jurisdicciones o regímenes considerados como paraísos fiscales" y hay indicios
penales, "se debe poner en conocimiento de la Fiscalía General del Estado". -/
def debeInformarALaFiscalia (e : ExamenDeParaisosFiscales) : Bool :=
  e.sujetoALaLeyDeLaConsulta && e.cursoPedidosDeInformacion &&
    e.esPropietarioDirectoOIndirecto && e.hayIndiciosPenales

/-- Tener el bien no basta: el artículo pide además que se desprendan indicios penales. -/
theorem el_bien_solo_no_basta (e : ExamenDeParaisosFiscales) (h : e.hayIndiciosPenales = false) :
    debeInformarALaFiscalia e = false := by
  simp [debeInformarALaFiscalia, h]

end LeyesEcuador.Contraloria
