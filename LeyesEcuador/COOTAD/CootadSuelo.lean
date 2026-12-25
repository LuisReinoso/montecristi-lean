import LeyesEcuador.Basico
import LeyesEcuador.COOTAD.CootadBienes

/-!
# Fraccionamiento, excedentes, servidumbres y expropiación de suelo (COOTAD, Arts. 475 a 598)

Autor: Daniel Sánchez

Cuánto puede durar la suspensión de autorizaciones de fraccionamiento, la
multa por fraccionar sin autorización, el recargo cuando la municipalidad
protocoliza una urbanización, cómo se tratan los excedentes de terreno, la
adjudicación forzosa de fajas, los plazos de la partición administrativa, el
tope de las servidumbres, las causales de expropiación para vivienda de
interés social, la expropiación especial de asentamientos y la composición de
los consejos cantonales de protección de derechos.
-/

namespace LeyesEcuador.COOTAD

/-! ## Arts. 475, 476 y 479: fraccionamientos y urbanizaciones -/

/-- Art. 475: "El concejo podrá acordar la suspensión hasta por un año, del
otorgamiento de autorizaciones de fraccionamiento de terrenos y de edificación".
Duración en meses. -/
def suspensionValida (meses : Nat) : Bool := meses ≤ 12

/-- Art. 476: "la municipalidad podrá sancionar con una multa equivalente al
avalúo del terreno a los responsables; excepto cuando el concejo municipal o
distrital convalide el fraccionamiento no autorizado de asentamientos de
interés social consolidados." Multa máxima. -/
def multaPorFraccionamientoNoAutorizado (avaluoDelTerreno : Centavos) (convalidado : Bool) :
    Centavos :=
  if convalidado then 0 else avaluoDelTerreno

/-- Art. 479: si los beneficiarios no protocolizan e inscriben la urbanización
"en el término de sesenta días contados desde la entrega de tales documentos,
lo hará la municipalidad. El costo, más un recargo del veinte por ciento (20%),
será cobrado por el gobierno metropolitano o municipal." -/
def loHaceLaMunicipalidad (diasHabilesDesdeLaEntrega : Nat) (inscrito : Bool) : Bool :=
  !inscrito && 60 < diasHabilesDesdeLaEntrega

def cobroPorInscripcionMunicipal (costo : Centavos) : Centavos := costo + porcentaje 20 costo

example : cobroPorInscripcionMunicipal (usd 500) = usd 600 := by decide

/-! ## Arts. 481.1 y 482: excedentes y fajas -/

/-- Art. 481.1: "Los excedentes que no superen el error técnico de medición, se
rectificarán y regularizarán a favor del propietario del lote que ha sido mal
medido". "Si el excedente supera el error técnico de medición previsto en la
respectiva ordenanza del Gobierno Autónomo Descentralizado municipal o
metropolitano, se rectificará la medición y el correspondiente avalúo e
impuesto predial." El error técnico lo fija cada ordenanza y el modelo lo
recibe como dato. -/
inductive TratamientoDelExcedente where
  | regularizarAFavorDelPropietario
  | rectificarMedicionAvaluoEImpuesto
  deriving Repr, DecidableEq

def tratamientoDelExcedente (excedente errorTecnico : Nat) : TratamientoDelExcedente :=
  if excedente ≤ errorTecnico then .regularizarAFavorDelPropietario
  else .rectificarMedicionAvaluoEImpuesto

/-- Art. 482: si ningún colindante se presenta a la subasta de una faja, la
municipalidad expide "el respectivo título de crédito por un valor igual al de
la base de la subasta". "Para tal pago la municipalidad podrá otorgar plazos de
hasta cinco años." -/
def plazoDeAdjudicacionForzosaValido (anios : Nat) : Bool := anios ≤ 5

def tituloPorAdjudicacionForzosa (baseDeLaSubasta : Centavos) : Centavos := baseDeLaSubasta

/-! ## Art. 486: partición administrativa -/

/-- Art. 486, literal b): los interesados "podrán presentar observaciones en el
término de tres días, contados a partir del siguiente día de la notificación
del informe técnico provisional". -/
def observacionesATiempo (diasHabilesDesdeLaNotificacion : Nat) : Bool :=
  1 ≤ diasHabilesDesdeLaNotificacion && diasHabilesDesdeLaNotificacion ≤ 3

/-- Art. 486, literal f): "La acción prevista en este literal prescribirá en el
plazo de diez años contados desde la fecha de inscripción de la resolución
administrativa de partición y adjudicación en el registro de la propiedad." -/
def accionDeParticionPrescrita (aniosDesdeLaInscripcion : Nat) : Bool := 10 ≤ aniosDesdeLaInscripcion

/-! ## Art. 488: servidumbres -/

/-- Art. 488: el municipio puede imponer servidumbres "siempre que dicha
servidumbre no implique la ocupación gratuita de más del diez por ciento de la
superficie del predio afectado." -/
def servidumbreGratuitaValida (areaOcupada superficieDelPredio : Nat) : Bool :=
  areaOcupada * 100 ≤ superficieDelPredio * 10

example : servidumbreGratuitaValida 100 1000 = true := by decide
example : servidumbreGratuitaValida 101 1000 = false := by decide

/-! ## Art. 594: expropiación para vivienda de interés social -/

/-- Art. 594: causales. "a) Predios ubicados en zonas urbanas", "que hayan
permanecido sin edificar y en poder de una misma persona", "por un período de
cinco años o más, y cuyo propietario no proceda a construir, en un plazo de
tres años después de ser notificado"; "b) Predios dentro de los límites urbanos
o de las áreas de expansión. de diez mil metros cuadrados o más de superficie,
cuyos propietarios no lo hubieran urbanizado durante un período de cinco años
o más, tendrán un plazo de tres años a partir de la notificación respectiva";
"c) Las edificaciones deterioradas, que no estén calificadas como patrimonio
cultural, si no fueren reconstruidas o nuevamente construidas, dentro de un
plazo de seis años, a partir de la fecha de la notificación respectiva." -/
inductive CausalDeExpropiacionSocial where
  /-- Predio urbano sin edificar: años sin edificar, años en poder de la
  misma persona y años desde la notificación. -/
  | sinEdificar (aniosSinEdificar aniosEnPoderDeLaMismaPersona aniosDesdeLaNotificacion : Nat)
  /-- Predio grande sin urbanizar: superficie, años sin urbanizar y desde la notificación. -/
  | sinUrbanizar (superficieM2 aniosSinUrbanizar aniosDesdeLaNotificacion : Nat)
  /-- Edificación deteriorada: si es patrimonio cultural y años desde la notificación. -/
  | deteriorada (patrimonioCultural : Bool) (aniosDesdeLaNotificacion : Nat)

def procedeExpropiacionSocial : CausalDeExpropiacionSocial → Bool
  | .sinEdificar a p n => 5 ≤ a && 5 ≤ p && 3 ≤ n
  | .sinUrbanizar s a n => 10000 ≤ s && 5 ≤ a && 3 ≤ n
  | .deteriorada p n => !p && 6 ≤ n

example : procedeExpropiacionSocial (.sinEdificar 5 5 3) = true := by decide
/-- Un lote que cambió de dueño hace dos años no entra todavía. -/
example : procedeExpropiacionSocial (.sinEdificar 8 2 3) = false := by decide
example : procedeExpropiacionSocial (.sinUrbanizar 9999 8 4) = false := by decide
example : procedeExpropiacionSocial (.deteriorada true 10) = false := by decide

/-! ## Art. 596: expropiación especial de asentamientos -/

/-- Art. 596, numeral 4: "El pago del justo precio del inmueble se efectuará
mediante títulos de crédito con vencimientos semestrales a un plazo no mayor a
veinticinco años". Son los títulos del Art. 452. -/
def titulosDeExpropiacionEspecialValidos (meses anios : Nat) : Bool := titulosValidos meses anios

theorem titulos_596_son_los_del_452 (m a : Nat) :
    titulosDeExpropiacionEspecialValidos m a = titulosValidos m a := rfl

/-- Art. 596, numeral 3: "se deberá deducir los créditos a favor de la
municipalidad por conceptos tributarios y no tributarios"; numeral 4: "Previo
al pago del justo precio el Gobierno Autónomo Descentralizado deducirá los pagos
totales o parciales que los posesionarios hubieren realizado a favor del
propietario del terreno". "Si quien alega ser el propietario del inmueble que
pretende regularizarse lo hubiere lotizado, contraviniendo disposiciones
legales, ordenanzas o normas, no tendrá derecho a pago alguno." -/
def justoPrecioAPagar (valor creditosMunicipales pagosDeLosPosesionarios : Centavos)
    (lotizoIlegalmente : Bool) : Centavos :=
  if lotizoIlegalmente then 0 else valor - creditosMunicipales - pagosDeLosPosesionarios

example : justoPrecioAPagar (usd 100000) (usd 5000) (usd 20000) false = usd 75000 := by decide

/-- Art. 596, numeral 5: "Los lotes adjudicados, quedarán constituidos en
patrimonio familiar y no podrán ser enajenados durante un plazo de diez años
contados a partir de la adjudicación; luego de lo cual quedará en libertad de
enajenarse, siempre y cuando no tenga valores de pago pendientes". -/
def loteAdjudicadoEnajenable (aniosDesdeLaAdjudicacion : Nat) (deudaPendiente : Centavos) : Bool :=
  10 ≤ aniosDesdeLaAdjudicacion && deudaPendiente = 0

/-! ## Art. 598: consejos cantonales de protección de derechos -/

/-- Art. 598: "Los Consejos Cantonales para la Protección de Derechos se
constituirán con la participación paritaria de representantes de la sociedad
civil", "del sector público". Paridad entre los representantes de la sociedad
civil y los del sector público (gobierno nacional, municipio y parroquias). -/
def consejoCantonalParitario (sociedadCivil sectorPublico : Nat) : Bool :=
  0 < sociedadCivil && sociedadCivil = sectorPublico

end LeyesEcuador.COOTAD
