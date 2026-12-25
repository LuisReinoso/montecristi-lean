import LeyesEcuador.Constitucion.Asamblea

/-!
# Juntas generales: convocatoria, quórum y mayorías (Ley de Compañías, Arts. 26, 116, 117, 119, 120, 212, 213, 234, 235, 236, 237, 240, 241 y 248)

Autor: Daniel Sánchez

Plazos de convocatoria, quórum de instalación en primera, segunda y tercera
convocatoria y mayoría para resolver en la limitada, la anónima y la
asamblea de la sociedad por acciones simplificada (SAS), y los derechos de la
minoría para pedir juntas e incluir puntos.

Los votos y el capital se cuentan en la misma unidad (dólares, acciones o
participaciones). Las fracciones usan `alMenos` y `mayoriaAbsoluta` de
`Constitucion/Asamblea.lean`: la mitad como mínimo es `alMenos 1 2` y más
de la mitad es `mayoriaAbsoluta`.
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Convocatoria -/

/-- Art. 119 (limitada): "Las juntas generales serán convocadas por correo
electrónico, por lo menos, con cinco días de anticipación, al fijado para la
reunión, a menos que el estatuto establezca un plazo mayor." -/
def anticipacionMinimaLimitada (plazoEstatutario : Nat) : Nat := max 5 plazoEstatutario

/-- Art. 236 (anónima): "Las juntas generales serán convocadas por correo
electrónico, con cinco días de anticipación por lo menos, al fijado para la
reunión, a menos que el estatuto establezca un plazo mayor." Y "En las
sociedades que cotizan sus acciones en bolsa, las juntas generales serán
convocadas con, al menos, veintiún días de anticipación, al fijado para la
reunión." -/
def anticipacionMinimaAnonima (cotizaEnBolsa : Bool) (plazoEstatutario : Nat) : Nat :=
  max (if cotizaEnBolsa then 21 else 5) plazoEstatutario

/- `innumerado-tras-317-31` (SAS): "Las asambleas de accionistas serán
convocadas por correo electrónico, con cinco días de anticipación, por lo
menos, al fijado para la reunión, a menos que el estatuto establezca un plazo
mayor." -/
def anticipacionMinimaSAS (plazoEstatutario : Nat) : Nat := max 5 plazoEstatutario

/-- Si la convocatoria se hizo a tiempo. `dias` es la diferencia entre la fecha
de la reunión y la de la convocatoria, en días calendario (I-1213). -/
def convocadaATiempo (dias minimo : Nat) : Bool := decide (minimo ≤ dias)

/-- Las tres especies parten del mismo mínimo de cinco días. -/
theorem cinco_dias_en_las_tres (e : Nat) :
    anticipacionMinimaLimitada e = anticipacionMinimaAnonima false e ∧
      anticipacionMinimaAnonima false e = anticipacionMinimaSAS e := by
  simp [anticipacionMinimaLimitada, anticipacionMinimaAnonima, anticipacionMinimaSAS]

/-- El estatuto puede alargar el plazo, nunca acortarlo. -/
theorem estatuto_no_acorta (b : Bool) (e : Nat) : 5 ≤ anticipacionMinimaAnonima b e := by
  cases b <;> simp [anticipacionMinimaAnonima] <;> omega

example : convocadaATiempo 5 (anticipacionMinimaAnonima false 0) = true := by decide
example : convocadaATiempo 20 (anticipacionMinimaAnonima true 0) = false := by decide
example : convocadaATiempo 8 (anticipacionMinimaLimitada 8) = true := by decide

/-- Art. 237: la segunda convocatoria "no podrá demorarse más de treinta días de
la fecha fijada para la primera reunión." Días entre la fecha fijada para la
primera reunión y la segunda. -/
def segundaConvocatoriaATiempo (diasDesdeLaPrimera : Nat) : Bool :=
  decide (diasDesdeLaPrimera ≤ 30)

/-- Art. 240: la tercera convocatoria "no podrá demorar más de sesenta días
contados a partir de la fecha fijada para la primera reunión, ni modificar el
objeto de ésta." -/
def terceraConvocatoriaATiempo (diasDesdeLaPrimera : Nat) : Bool :=
  decide (diasDesdeLaPrimera ≤ 60)

/- `innumerado-tras-317-33` (SAS): "La segunda reunión no podrá ser fijada para
una fecha anterior a los diez (10) días hábiles siguientes a la primera
reunión, ni posterior a los treinta (30) días hábiles contados desde ese mismo
momento." -/
def segundaReunionSASATiempo (diasHabilesDesdeLaPrimera : Nat) : Bool :=
  decide (10 ≤ diasHabilesDesdeLaPrimera) && decide (diasHabilesDesdeLaPrimera ≤ 30)

example : segundaReunionSASATiempo 9 = false := by decide
example : segundaReunionSASATiempo 10 = true := by decide
example : segundaReunionSASATiempo 31 = false := by decide

/-! ## Junta ordinaria anual (Arts. 26 y 234) -/

/-- Art. 26: "El ejercicio económico de las compañías terminará cada treinta y
uno de diciembre." Art. 234: "Las juntas generales ordinarias se reunirán por
lo menos una vez al año, dentro de los tres meses posteriores a la
finalización del ejercicio económico de la compañía". Mes del año siguiente
(1 = enero) en que se reúne la junta: hasta marzo (I-1214). -/
def juntaOrdinariaATiempo (mesDelAnioSiguiente : Nat) : Bool :=
  decide (1 ≤ mesDelAnioSiguiente) && decide (mesDelAnioSiguiente ≤ 3)

example : juntaOrdinariaATiempo 3 = true := by decide
example : juntaOrdinariaATiempo 4 = false := by decide

/-! ## Quórum de instalación -/

/-- Convocatoria en que se reúne la junta. -/
inductive Convocatoria where
  | primera
  | segunda
  | tercera
  deriving Repr, DecidableEq

/-- Art. 116 (limitada): "La junta general no podrá considerarse válidamente
constituida para deliberar, en primera convocatoria, si los concurrentes a
ella no representan más de la mitad del capital social. La junta general se
reunirá, en segunda convocatoria, con el número de socios presentes". La
tercera convocatoria no existe en la limitada; el modelo la trata como la
segunda (I-1215). -/
def quorumLimitada (c : Convocatoria) (concurrente capitalSocial : Nat) : Bool :=
  match c with
  | .primera => mayoriaAbsoluta concurrente capitalSocial
  | _ => true

/-- Art. 237 (anónima): "La junta general no podrá considerarse constituida
para deliberar en primera convocatoria si no está representada por los
concurrentes a ella, por lo menos la mitad del capital pagado. Las juntas
generales se reunirán, en segunda convocatoria, con el número de accionistas
presentes." -/
def quorumAnonima (c : Convocatoria) (concurrente capitalPagado : Nat) : Bool :=
  match c with
  | .primera => alMenos 1 2 concurrente capitalPagado
  | _ => true

/-- Art. 240 (anónima, aumento o disminución de capital, transformación,
fusión, escisión, disolución anticipada, reactivación, convalidación y reforma
de estatutos): "habrá de concurrir a ella la mitad del capital pagado. En
segunda convocatoria bastará la representación de la tercera parte del
capital pagado." En tercera, "se constituirá con el número de accionistas
presentes". -/
def quorumAnonimaReforma (c : Convocatoria) (concurrente capitalPagado : Nat) : Bool :=
  match c with
  | .primera => alMenos 1 2 concurrente capitalPagado
  | .segunda => alMenos 1 3 concurrente capitalPagado
  | .tercera => true

/- `innumerado-tras-317-35` (SAS): "la asamblea se instalará, en primera
convocatoria, con uno o varios accionistas que representen, cuando menos, la
mitad del capital social con derecho a voto. En segunda convocatoria, la junta
se instalará con los accionistas presentes y que estuvieren habilitados para
votar, inclusive con uno solo." -/
def quorumSAS (c : Convocatoria) (concurrenteConVoto capitalConVoto : Nat) : Bool :=
  match c with
  | .primera => alMenos 1 2 concurrenteConVoto capitalConVoto
  | _ => true

/-- Con exactamente la mitad del capital, la anónima y la SAS se instalan en
primera convocatoria y la limitada no: la limitada pide "más de la mitad" (Art.
116) y la anónima "por lo menos la mitad" (Art. 237). -/
theorem la_mitad_exacta :
    quorumAnonima .primera 50 100 = true ∧ quorumSAS .primera 50 100 = true ∧
      quorumLimitada .primera 50 100 = false := by decide

/-- Lo que instala una junta de limitada en primera convocatoria instala la de
una anónima con el mismo capital. -/
theorem limitada_instala_anonima (x c : Nat) (h : quorumLimitada .primera x c = true) :
    quorumAnonima .primera x c = true := by
  simp only [quorumLimitada, quorumAnonima, mayoriaAbsoluta, alMenos, decide_eq_true_eq] at *
  omega

/-- Las reformas del Art. 240 piden al menos el quórum ordinario. -/
theorem reforma_pide_al_menos_lo_ordinario (x c : Nat) :
    quorumAnonimaReforma .primera x c = quorumAnonima .primera x c := rfl

/-- En segunda convocatoria, la tercera parte basta para una reforma. -/
example : quorumAnonimaReforma .segunda 34 100 = true := by decide
example : quorumAnonimaReforma .segunda 33 100 = false := by decide
example : quorumAnonimaReforma .tercera 1 100 = true := by decide

/-! ## Mayorías -/

/-- Art. 117 (limitada): "Salvo disposición en contrario de la Ley o del
contrato, las resoluciones se tomarán por mayoría absoluta de los socios
presentes. Los votos en blanco y las abstenciones se sumarán a la mayoría."
Art. 241 (anónima): las decisiones "serán tomadas por mayoría de votos del
capital pagado concurrente a la reunión. Los votos en blanco y las
abstenciones se sumarán a la mayoría numérica." Como los blancos y las
abstenciones van a la mayoría, la resolución se aprueba si los votos a favor
superan a los votos en contra (I-1211). En la limitada también se cuenta por
capital: "cada participación dará al socio el derecho a un voto" (Art. 114). -/
def resolucionAprobada (aFavor enContra : Nat) : Bool := decide (enContra < aFavor)

/-- Con blancos y abstenciones sumados al lado ganador, ese lado tiene la
mayoría absoluta de los presentes. -/
theorem ganador_con_blancos_es_mayoria_absoluta (f c b : Nat)
    (h : resolucionAprobada f c = true) :
    mayoriaAbsoluta (f + b) (f + c + b) = true := by
  simp only [resolucionAprobada, mayoriaAbsoluta, decide_eq_true_eq] at *
  omega

/-- Un empate no aprueba la resolución. -/
example : resolucionAprobada 40 40 = false := by decide

/- `innumerado-tras-317-35` (SAS): "Las resoluciones se adoptarán con el voto
favorable de uno o varios accionistas que representen, cuando menos, la mitad
más uno de las acciones con derecho a voto, presentes en la respectiva
reunión, salvo que en los estatutos se prevea una mayoría decisoria superior
para algunas o todas las decisiones." La mitad más uno se lee como más de la
mitad (I-17, I-1212). Aquí los blancos y las abstenciones no suman: cuentan
como acciones presentes que no votan a favor. -/
def resolucionSASAprobada (aFavor accionesPresentesConVoto : Nat) : Bool :=
  mayoriaAbsoluta aFavor accionesPresentesConVoto

/-- En la SAS, una abstención puede impedir la resolución que en la anónima se
aprobaría: 40 a favor, 30 en contra y 30 abstenciones. -/
theorem sas_mas_exigente_que_anonima :
    resolucionAprobada 40 30 = true ∧ resolucionSASAprobada 40 100 = false := by decide

/-- Lo que aprueba la SAS lo aprueba también la regla de la anónima. -/
theorem sas_implica_anonima (f c b : Nat) (h : resolucionSASAprobada f (f + c + b) = true) :
    resolucionAprobada f c = true := by
  simp only [resolucionSASAprobada, resolucionAprobada, mayoriaAbsoluta,
    decide_eq_true_eq] at *
  omega

/-! ## Derechos de la minoría -/

/-- Art. 213: "El o los accionistas que representen por lo menos el diez por
ciento del capital social podrán pedir" la convocatoria a junta general. Art.
120: los socios de la limitada que representen "por lo menos el diez por
ciento del capital social" tienen el mismo derecho. -/
def puedePedirConvocatoria (capitalDeLosSolicitantes capitalSocial : Nat) : Bool :=
  alMenos 1 10 capitalDeLosSolicitantes capitalSocial

/-- Art. 213: "Si el administrador rehusare hacer la convocatoria o no la
hiciere dentro del plazo de quince días, contados desde el recibo de la
petición, podrán recurrir al Superintendente de Compañías, Valores y Seguros".
Art. 212, cuando la junta no conoció el balance: "si dicha convocatoria no
tuviere lugar en el plazo de quince días, cualquier accionista podrá pedir a la
Superintendencia de Compañías, Valores y Seguros que convoque a la junta
general". -/
def puedeAcudirAlSuperintendente (rehuso : Bool) (diasDesdeElRecibo : Nat) : Bool :=
  rehuso || decide (15 < diasDesdeElRecibo)

example : puedePedirConvocatoria 10 100 = true := by decide
example : puedePedirConvocatoria 9 100 = false := by decide
example : puedeAcudirAlSuperintendente false 15 = false := by decide
example : puedeAcudirAlSuperintendente false 16 = true := by decide

/-- Art. 235: "Los accionistas minoritarios que sean titulares de por lo menos
el cinco por ciento del capital social podrán solicitar, por una sola vez, la
inclusión de asuntos en el orden del día de una junta general ya convocada".
Debe pedirse "dentro del plazo improrrogable de 72 horas, desde que se realizó
el llamamiento a junta general." Y "no se podrá incluir más de cinco puntos
adicionales a los convocados, por junta general." -/
def puedeIncluirPunto (capitalDelSolicitante capitalSocial horasDesdeLaConvocatoria
    puntosYaIncluidos : Nat) (yaPidioUnPunto : Bool) : Bool :=
  alMenos 1 20 capitalDelSolicitante capitalSocial && decide (horasDesdeLaConvocatoria ≤ 72) &&
    decide (puntosYaIncluidos < 5) && !yaPidioUnPunto

/-- Ningún orden del día crece en más de cinco puntos por esta vía. -/
theorem sexto_punto_no_entra (c s h : Nat) (y : Bool) :
    puedeIncluirPunto c s h 5 y = false := by
  cases y <;> simp [puedeIncluirPunto]

example : puedeIncluirPunto 5 100 72 0 false = true := by decide
example : puedeIncluirPunto 4 100 10 0 false = false := by decide
example : puedeIncluirPunto 5 100 73 0 false = false := by decide

/-- Quien puede pedir una junta puede pedir también un punto en una ya
convocada. -/
theorem diez_por_ciento_incluye_cinco (c s : Nat) (h : puedePedirConvocatoria c s = true) :
    alMenos 1 20 c s = true := by
  simp only [puedePedirConvocatoria, alMenos, decide_eq_true_eq] at *
  omega

/-! ## Información antes de la junta (Art. 248) -/

/-- Art. 248: "Hasta el tercer día anterior al previsto para la celebración de
la junta, los accionistas podrán solicitar de los administradores las
información o aclaraciones que estimen precisas acerca de los asuntos
comprendidos en el orden del día". -/
def pedidoDeInformacionATiempo (diasAntesDeLaJunta : Nat) : Bool :=
  decide (3 ≤ diasAntesDeLaJunta)

/-- Art. 248: "No procederá la negación de la información cuando la solicitud
esté constituida por lo menos, con el 50% del capital pagado." -/
def informacionSePuedeNegar (juicioDelAdministrador : Bool) (capitalSolicitante capitalPagado : Nat) :
    Bool :=
  juicioDelAdministrador && !alMenos 1 2 capitalSolicitante capitalPagado

/-- Art. 248: el accionista "podrá pedir que el conocimiento de ellos se
difiera por hasta tres días." Art. 248: "Esta petición solo la podrá hacer el
accionista que haya solicitado información de manera previa" y no haya tenido
respuesta, salvo que la pida la mitad del capital pagado concurrente. Art. 248:
"Si se pidiere término más largo, la moción deberá contar con la mayoría de votos
del capital social pagado concurrente." -/
def diferimientoPermitido (dias : Nat) (pidioInformacionSinRespuesta : Bool)
    (capitalQuePide capitalAFavor capitalConcurrente : Nat) : Bool :=
  (pidioInformacionSinRespuesta || alMenos 1 2 capitalQuePide capitalConcurrente) &&
    (decide (dias ≤ 3) || mayoriaAbsoluta capitalAFavor capitalConcurrente)

example : diferimientoPermitido 3 true 1 0 100 = true ∧
    diferimientoPermitido 3 false 1 0 100 = false ∧
    diferimientoPermitido 4 true 1 51 100 = true ∧
    diferimientoPermitido 4 true 1 50 100 = false := by decide

example : pedidoDeInformacionATiempo 3 = true := by decide
example : pedidoDeInformacionATiempo 2 = false := by decide
example : informacionSePuedeNegar true 50 100 = false := by decide
example : informacionSePuedeNegar true 49 100 = true := by decide

end LeyesEcuador.LeyCompanias
