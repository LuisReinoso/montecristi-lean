import LeyesEcuador.COIP.COIPRangos

/-!
# Delitos contra personas y bienes protegidos por el derecho internacional humanitario (COIP, Arts. 115 a 139)

Autor: Daniel Sánchez

Las penas de la Sección Cuarta del Capítulo Primero. Casi todos los tipos exigen que la conducta
ocurra "con ocasión y en desarrollo de conflicto armado". Dos artículos no traen rango propio: el
116 aumenta en un tercio la pena del delito sexual y el 117 aumenta en un medio la pena máxima de
las lesiones. Los tercios y medios se redondean hacia abajo al día (I-502).
-/

namespace LeyesEcuador.COIP

/-- Art. 115: quien mate a una persona protegida "será sancionada con pena privativa de libertad de
veintidós a veintiséis años." -/
def homicidioPersonaProtegida : Rango := rangoAnios 22 26

/-- Art. 116: el atentado a la integridad sexual de persona protegida "será sancionada conforme con
las penas previstas en cada uno de los delitos contra la integridad sexual y reproductiva, aumentada
en un tercio." Cada extremo del rango del delito sexual sube un tercio (I-518). -/
def atentadoSexualPersonaProtegida (delitoSexual : Rango) : Rango :=
  ⟨delitoSexual.min + delitoSexual.min / 3, delitoSexual.max + delitoSexual.max / 3⟩

/-- Art. 117: las lesiones a persona protegida "será sancionada con las penas máximas previstas en
el delito de lesiones aumentadas en un medio." Recibe la pena máxima del numeral de lesiones que
corresponda. -/
def lesionPersonaProtegida (maximoLesiones : Nat) : Nat := maximoLesiones + maximoLesiones / 2

/-- El aumento del Art. 116 es el mismo que el de una agravante (Art. 44) sobre el máximo. -/
theorem atentado_sexual_como_agravante (r : Rango) :
    (atentadoSexualPersonaProtegida r).max = penaReincidencia r := rfl

/-- El aumento en un medio del Art. 117 pesa más que el tercio de una agravante. -/
theorem lesion_protegida_supera_agravante (r : Rango) :
    penaReincidencia r ≤ lesionPersonaProtegida r.max := by
  simp only [penaReincidencia, lesionPersonaProtegida]
  omega

/-- Lesiones con un máximo de tres años, a persona protegida: cuatro años y medio. -/
example : lesionPersonaProtegida (anios 3) = 1642 := by decide

/-- Art. 118: las mutilaciones o experimentos "será sancionada con pena privativa de libertad de
trece a dieciséis años." -/
def mutilacionPersonaProtegida : Rango := rangoAnios 13 16

/-- Art. 119: la tortura a persona protegida "será sancionada con pena privativa de libertad de trece
a dieciséis años." -/
def torturaPersonaProtegida : Rango := rangoAnios 13 16

/-- Art. 120: los castigos colectivos "será sancionada con pena privativa de libertad de trece a
dieciséis años." -/
def castigosColectivos : Rango := rangoAnios 13 16

/-- Art. 121: quien emplee métodos prohibidos "será sancionada con pena privativa de libertad de
trece a dieciséis años". -/
def metodosProhibidos : Rango := rangoAnios 13 16

/-- Art. 122: las armas prohibidas, "será sancionada con pena privativa de libertad de trece a
dieciséis años." -/
def armasProhibidas : Rango := rangoAnios 13 16

/-- Art. 123: el ataque a bienes protegidos "será sancionada con pena privativa de libertad de trece
a dieciséis años." -/
def ataqueBienesProtegidos : Rango := rangoAnios 13 16

/-- Art. 124: la obstaculización de tareas sanitarias y humanitarias "será sancionada con pena
privativa de libertad de diez a trece años." -/
def obstaculizacionHumanitaria : Rango := rangoAnios 10 13

/-- Art. 125: la privación de libertad de persona protegida "será sancionada con pena privativa de
libertad de diez a trece años." -/
def privacionLibertadProtegida : Rango := rangoAnios 10 13

/-- Art. 126: el ataque con fines terroristas "será sancionada con pena privativa de libertad de
diez a trece años." -/
def ataqueTerroristaProtegida : Rango := rangoAnios 10 13

/-- Art. 127: el reclutamiento de niñas, niños y adolescentes, con o sin conflicto armado, "será
sancionada con pena privativa de libertad de veintidós a veintiséis años." -/
def reclutamientoMenores : Rango := rangoAnios 22 26

/-- Art. 128: la toma de rehenes "será sancionada con pena privativa de libertad de diez a trece
años." -/
def tomaRehenes : Rango := rangoAnios 10 13

/-- Art. 129: las infracciones contra prisioneros de guerra "será sancionada con pena privativa de
libertad de diez a trece años". -/
def infraccionPrisioneros : Rango := rangoAnios 10 13

/-- Art. 130: el traslado arbitrario o ilegal "será sancionada con pena privativa de libertad de
siete a diez años." -/
def trasladoArbitrario : Rango := rangoAnios 7 10

/-- Art. 131: la abolición de derechos de persona protegida "será sancionada con pena privativa de
libertad de siete a diez años." -/
def abolicionDerechos : Rango := rangoAnios 7 10

/-- Art. 132: la modificación ambiental con fines militares "será sancionada con pena privativa de
libertad de siete a diez años." -/
def modificacionAmbientalMilitar : Rango := rangoAnios 7 10

/-- Art. 133: la denegación de garantías judiciales "será sancionada con pena privativa de libertad
de cinco a siete años." -/
def denegacionGarantias : Rango := rangoAnios 5 7

/-- Art. 134: la omisión de socorro "será sancionada con pena privativa de libertad de cinco a
siete años." -/
def omisionSocorro : Rango := rangoAnios 5 7

/-- Art. 135: la omisión de medidas de protección "será sancionada con pena privativa de libertad
de cinco a siete años." -/
def omisionProteccion : Rango := rangoAnios 5 7

/-- Art. 136: quien "imponga contribuciones arbitrarias, será sancionada con pena privativa de
libertad de cinco a siete años." -/
def contribucionesArbitrarias : Rango := rangoAnios 5 7

/-- Art. 137: la prolongación de hostilidades "será sancionada con pena privativa de libertad de
cinco a siete años." -/
def prolongacionHostilidades : Rango := rangoAnios 5 7

/-- Art. 138: la destrucción de bienes de la parte adversa "será sancionada con pena privativa de
libertad de tres a cinco años." -/
def destruccionBienesAdversa : Rango := rangoAnios 3 5

/-- Art. 139: el abuso de emblemas "será sancionada con pena privativa de libertad de uno a tres
años." -/
def abusoEmblemas : Rango := rangoAnios 1 3

def derechoHumanitario : List Rango :=
  [homicidioPersonaProtegida, mutilacionPersonaProtegida, torturaPersonaProtegida,
    castigosColectivos, metodosProhibidos, armasProhibidas, ataqueBienesProtegidos,
    obstaculizacionHumanitaria, privacionLibertadProtegida, ataqueTerroristaProtegida,
    reclutamientoMenores, tomaRehenes, infraccionPrisioneros, trasladoArbitrario,
    abolicionDerechos, modificacionAmbientalMilitar, denegacionGarantias, omisionSocorro,
    omisionProteccion, contribucionesArbitrarias, prolongacionHostilidades,
    destruccionBienesAdversa, abusoEmblemas]

/-- Todos los rangos de los Arts. 115 a 139 están bien formados y caben en el Art. 59. -/
theorem derecho_humanitario_valido : rangosValidos derechoHumanitario = true := by decide

/-- Todos tienen numeral en la tabla del Art. 70. -/
theorem derecho_humanitario_con_multa : rangosConMulta derechoHumanitario = true := by decide

/-- Matar a una persona protegida en conflicto armado se castiga más que el homicidio simple
(Art. 144): su mínimo pasa del máximo de este. -/
theorem homicidio_protegida_mas_grave : homicidio.max < homicidioPersonaProtegida.min := by decide

end LeyesEcuador.COIP
