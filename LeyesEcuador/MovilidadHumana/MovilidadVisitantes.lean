import LeyesEcuador.MovilidadHumana.MovilidadRetornados

/-!
# Visitantes temporales y protección humanitaria (Ley Orgánica de Movilidad Humana, Arts. 3, 54, 56, 56A, 57, 58 y 66)

Autor: Daniel Sánchez

Cuánto tiempo puede quedarse una persona turista, quien entra por comercio u otras actividades, quien
espera una decisión de refugio y quien recibe una visa humanitaria.

El plazo de permanencia se agota por días dentro del año cronológico, que dura 365 días desde el primer
ingreso (Art. 3, numeral 21). El plazo de la persona transeúnte (Art. 55) lo fija el reglamento.

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025, que sustituyó los Arts. 56 y 56A (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

/-! ## Art. 54: las cuatro categorías -/

/-- Art. 54: "Son categorías migratorias de personas visitantes temporales": transeúntes, turistas,
solicitantes de protección internacional y "Visitantes temporales que ingresan a ejercer actos de comercio y
otras actividades lícitas reconocidos por esta Ley". -/
inductive CategoriaVisitante where
  | transeunte
  | turista
  | solicitanteDeProteccion
  | comercioYOtrasActividades
  deriving DecidableEq, Repr

/-! ## Arts. 3 y 56: turistas -/

/-- Art. 3, numeral 21: el año cronológico es el "Periodo de 365 días contados a partir del ingreso de la
persona extranjera al país". Días numerados desde un origen cualquiera; el día del primer ingreso es el
primero del período. -/
def enElAnioCronologico (primerIngreso dia : Nat) : Bool :=
  decide (primerIngreso ≤ dia) && decide (dia < primerIngreso + 365)

/-- Lo que fija el plazo de una persona turista. -/
structure Turista where
  suramericana : Bool := false
  prorrogaConcedida : Bool := false
  /-- Días que fija un acuerdo internacional específico, si lo hay. -/
  diasPorAcuerdo : Option Nat := none
  deriving DecidableEq, Repr

/-- Días de permanencia en el año cronológico.

Art. 56: "El plazo de permanencia autorizado como turista será de hasta 90 días en el período de un año",
"prorrogable en territorio ecuatoriano, por una sola vez". Art. 56: "Para los turistas suramericanos el plazo
de permanencia será de hasta ciento ochenta días en el periodo de un año cronológico contados a partir de su
primer ingreso." La prórroga es de hasta 90 días más y no se suma a los 180 de la persona suramericana
(I-3106).

Art. 56: "En el caso de acuerdos internacionales específicos, se observará lo determinado por dichos
instrumentos." -/
def diasDeTurista (t : Turista) : Nat :=
  match t.diasPorAcuerdo with
  | some d => d
  | none => if t.suramericana || t.prorrogaConcedida then 180 else 90

/-- Días que le quedan a la persona turista en su año cronológico. -/
def diasDisponibles (t : Turista) (diasUsados : Nat) : Nat := diasDeTurista t - diasUsados

/-- Con la prórroga, la persona no suramericana llega al mismo plazo que la suramericana. -/
theorem prorroga_iguala :
    diasDeTurista { prorrogaConcedida := true } = diasDeTurista { suramericana := true } := by decide

/-- Sin un acuerdo internacional, nadie pasa como turista más de 180 días del año cronológico. -/
theorem turista_maximo_180 (t : Turista) (h : t.diasPorAcuerdo = none) : diasDeTurista t ≤ 180 := by
  simp only [diasDeTurista, h]
  split <;> decide

example : diasDisponibles {} 90 = 0 ∧ diasDisponibles { suramericana := true } 90 = 90 := by decide

/-- Art. 56: las personas turistas "Están prohibidos de realizar actividades laborales o económicas."
Art. 56A: la otra visa de visitante se da a quien ingresa "con el propósito de realizar actos de comercio".
Que una categoría permita actos de comercio es lo que las separa. -/
def permiteActosDeComercio : CategoriaVisitante → Bool
  | .comercioYOtrasActividades => true
  | _ => false

/-! ## Art. 56A: actos de comercio y otras actividades -/

/-- Art. 56A: la visa se otorga una o más veces "sin que el tiempo total de permanencia autorizado exceda
ciento ochenta (180) dias, contados a partir de la fecha de su primera emisión". Se suman los días de las
visas anteriores del mismo año cronológico, y cada otorgamiento pide verificar ese período y justificar la
actividad. -/
def otorgaVisaDeComercio (diasDeVisasAnteriores : List Nat) (diasPedidos : Nat)
    (actividadJustificada : Bool) : Bool :=
  actividadJustificada && decide (diasDeVisasAnteriores.sum + diasPedidos ≤ 180)

/-- Dos visas de 90 días agotan el año cronológico; una tercera, aunque sea de un día, no cabe. -/
example : otorgaVisaDeComercio [90] 90 true = true ∧ otorgaVisaDeComercio [90, 90] 1 true = false := by
  decide

/-! ## Arts. 57, 58 y 66: visa humanitaria -/

/-- Quién pide la visa humanitaria. -/
inductive TitularHumanitario where
  | solicitanteDeProteccion (resolucionFirme : Bool)
  | proteccionHumanitaria (diasTranscurridos : Nat) (persistenLasRazones amenaza : Bool)
  deriving DecidableEq, Repr

/-- Si la persona tiene derecho a estar con visa humanitaria.

Art. 57: a la persona solicitante "se le concederá una visa humanitaria hasta que cuente con una resolución
en firme de su pretensión de reconocimiento de estatus de protección internacional".

Art. 58: por razones humanitarias, la visa es "por un lapso de hasta dos años", "siempre y cuando no sean
considerados una amenaza o riesgo para la seguridad pública y estructura del Estado". Después, "de persistir
las razones por las cuales solicitó la visa humanitaria, esta se podrá prorrogar hasta que cesen los motivos
que dieron origen a la concesión de la visa". -/
def visaHumanitaria : TitularHumanitario → Bool
  | .solicitanteDeProteccion resolucionFirme => !resolucionFirme
  | .proteccionHumanitaria dias persisten amenaza =>
    !amenaza && (decide (dias ≤ diasDeAnios 2) || persisten)

/-- Si las razones persisten, la visa por razones humanitarias no tiene un máximo de días. -/
theorem humanitaria_sin_maximo (d : Nat) : visaHumanitaria (.proteccionHumanitaria d true false) = true := by
  simp [visaHumanitaria]

/-- La condición de no ser una amenaza está en el Art. 58 y no en el Art. 57: a quien pide refugio la visa le
dura hasta la resolución firme. -/
theorem amenaza_solo_en_art58 (d : Nat) (p : Bool) :
    visaHumanitaria (.proteccionHumanitaria d p true) = false ∧
      visaHumanitaria (.solicitanteDeProteccion false) = true := by
  simp [visaHumanitaria]

/-- Art. 66: "Las personas extranjeras que deseen transitar, ingresar y permanecer en el territorio
ecuatoriano deben optar por uno de los siguientes tipos de visa". Son nueve. -/
inductive TipoDeVisa where
  | residenteTemporal
  | residenteTemporalDeExcepcion
  | residentePermanente
  | diplomatica
  | humanitaria
  | turista
  | porConvenio
  | comercioYOtrasActividades
  | transeunte
  deriving DecidableEq, Repr

/-- Visa que corresponde a cada categoría de visitante. Art. 66, numeral 5: la humanitaria se concede "a los
solicitantes de protección internacional hasta que se resuelva su solicitud". -/
def visaDeVisitante : CategoriaVisitante → TipoDeVisa
  | .transeunte => .transeunte
  | .turista => .turista
  | .solicitanteDeProteccion => .humanitaria
  | .comercioYOtrasActividades => .comercioYOtrasActividades

/-- Art. 66, numeral 5: "Esta visa no tendrá costo alguno." La ley solo lo dice de la humanitaria; las tarifas
de las demás las fija un acuerdo ministerial. -/
def gratuitaPorLey (v : TipoDeVisa) : Bool := v == .humanitaria

/-- De las cuatro categorías de visitante, solo la de solicitante de protección internacional tiene una visa
gratuita por ley. -/
theorem solo_solicitante_gratis (c : CategoriaVisitante) :
    gratuitaPorLey (visaDeVisitante c) = decide (c = .solicitanteDeProteccion) := by
  cases c <;> decide

end LeyesEcuador.MovilidadHumana
