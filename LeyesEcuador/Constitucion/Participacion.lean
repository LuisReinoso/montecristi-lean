import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea

/-!
# Iniciativa ciudadana, silla vacía y reforma de la Constitución (Arts. 101, 103, 104, 441, 442 y 444)

Autor: Daniel Sánchez

Cuántas firmas necesita la ciudadanía para cada pedido, como fracción del
registro electoral, y qué mayorías necesitan la Asamblea y los gobiernos
autónomos descentralizados para lo mismo.

Los porcentajes se escriben en centésimas de punto: 25 es 0,25 % y 1200 es
12 %. Así la comparación es exacta, sin redondeo.
-/

namespace LeyesEcuador.Constitucion

/-- Lo que la ciudadanía puede pedir con firmas. -/
inductive PedidoCiudadano where
  /-- Art. 103: crear, reformar o derogar normas. -/
  | iniciativaNormativa
  /-- Art. 104: consulta popular nacional. -/
  | consultaNacional
  /-- Art. 104: consulta popular local. -/
  | consultaLocal
  /-- Art. 104: consulta de ecuatorianos en el exterior. -/
  | consultaExterior
  /-- Arts. 103 y 442: reforma parcial de la Constitución. -/
  | reformaParcial
  /-- Art. 441.1: enmienda por referéndum. -/
  | enmiendaReferendum
  /-- Art. 444: consulta para convocar una asamblea constituyente. -/
  | asambleaConstituyente
  deriving Repr, DecidableEq

/-- Respaldo mínimo, en centésimas de punto porcentual del registro electoral
que corresponde.

* Art. 103: "un número no inferior al cero punto veinte y cinco por ciento de
  las personas inscritas en el registro electoral de la jurisdicción
  correspondiente".
* Art. 104: "cuando sea de carácter local el respaldo será de un número no
  inferior al diez por ciento del correspondiente registro electoral"; cinco
  por ciento para la consulta nacional y para la del exterior.
* Art. 442: "a solicitud de la ciudadanía con el respaldo de al menos el uno
  por ciento de ciudadanas y ciudadanos inscritos en el registro electoral".
* Art. 441.1: "por la ciudadanía con el respaldo de al menos el ocho por
  ciento de las personas inscritas en el registro electoral".
* Art. 444: "por el doce por ciento de las personas inscritas en el registro
  electoral". -/
def respaldoMinimo : PedidoCiudadano → Nat
  | .iniciativaNormativa => 25
  | .consultaNacional => 500
  | .consultaLocal => 1000
  | .consultaExterior => 500
  | .reformaParcial => 100
  | .enmiendaReferendum => 800
  | .asambleaConstituyente => 1200

/-- Las firmas alcanzan si son al menos el porcentaje del registro. "No
inferior a" y "al menos" incluyen la igualdad. -/
def alcanza (p : PedidoCiudadano) (firmas registro : Nat) : Bool :=
  registro * respaldoMinimo p ≤ firmas * 10000

/-- El menor número de firmas que alcanza: el porcentaje del registro,
redondeado hacia arriba. -/
def firmasNecesarias (p : PedidoCiudadano) (registro : Nat) : Nat :=
  (registro * respaldoMinimo p + 9999) / 10000

/-- `firmasNecesarias` es exactamente el umbral de `alcanza`. -/
theorem alcanza_iff (p : PedidoCiudadano) (firmas registro : Nat) :
    alcanza p firmas registro = true ↔ firmasNecesarias p registro ≤ firmas := by
  have h : ∀ n : Nat, (n + 9999) / 10000 ≤ firmas ↔ n ≤ firmas * 10000 := fun n => by omega
  simp only [alcanza, firmasNecesarias, decide_eq_true_eq]
  exact (h _).symm

/-- Con un registro de 13 millones de personas (cifra de ejemplo), convocar
una asamblea constituyente pide 1 560 000 firmas. -/
example : firmasNecesarias .asambleaConstituyente 13000000 = 1560000 := by decide
example : alcanza .asambleaConstituyente 1559999 13000000 = false := by decide

/-- Mientras más profundo el cambio, más firmas: proponer una norma, reformar
parcialmente la Constitución, pedir una consulta nacional, enmendarla por
referéndum y convocar una constituyente. -/
theorem mas_profundo_mas_firmas :
    respaldoMinimo .iniciativaNormativa < respaldoMinimo .reformaParcial ∧
      respaldoMinimo .reformaParcial < respaldoMinimo .consultaNacional ∧
      respaldoMinimo .consultaNacional < respaldoMinimo .enmiendaReferendum ∧
      respaldoMinimo .enmiendaReferendum < respaldoMinimo .asambleaConstituyente := by
  decide

/-- Las firmas que alcanzan para pedir una constituyente alcanzan para
cualquier otro pedido en el mismo registro. -/
theorem constituyente_alcanza_todo (firmas registro : Nat)
    (h : alcanza .asambleaConstituyente firmas registro = true) (p : PedidoCiudadano) :
    alcanza p firmas registro = true := by
  have hp : respaldoMinimo p ≤ respaldoMinimo .asambleaConstituyente := by
    cases p <;> decide
  simp only [alcanza, decide_eq_true_eq] at *
  exact Nat.le_trans (Nat.mul_le_mul_left registro hp) h

/-- Art. 103: "Para la presentación de propuestas de reforma constitucional
se requerirá el respaldo de un número no inferior al uno por ciento de las
personas inscritas en el registro electoral." -/
def reformaConstitucionalArt103 : Nat := 100

/-- El Art. 103 y el Art. 442 piden el mismo uno por ciento. -/
theorem art103_coincide_art442 :
    reformaConstitucionalArt103 = respaldoMinimo .reformaParcial := rfl

/-- Art. 103: si la Asamblea no trata la propuesta en un año, se puede pedir
la consulta "sin necesidad de presentar el ocho por ciento de respaldo de los
inscritos en el registro electoral". Ese ocho por ciento es el del Art.
441.1. -/
def omitidoArt103 : Nat := 800

theorem art103_cita_art441 : omitidoArt103 = respaldoMinimo .enmiendaReferendum := rfl

/-! ## Mayorías de órganos -/

/-- Art. 104: los gobiernos autónomos descentralizados piden una consulta
"con la decisión de las tres cuartas partes de sus integrantes". -/
def gadPuedePedirConsulta (votos integrantes : Nat) : Bool := alMenos 3 4 votos integrantes

/-- Art. 441.2: la enmienda la inicia "un número no inferior a la tercera
parte de los miembros de la Asamblea Nacional" y "sólo se aprobará si obtiene
el respaldo de las dos terceras partes de los miembros de la Asamblea
Nacional". -/
def iniciaEnmienda (firmantes miembros : Nat) : Bool := alMenos 1 3 firmantes miembros

def apruebaEnmienda (votos miembros : Nat) : Bool := alMenos 2 3 votos miembros

/-- Art. 442: la reforma parcial puede iniciarse "mediante resolución
aprobada por la mayoría de los integrantes de la Asamblea Nacional". -/
def iniciaReformaParcial (votos miembros : Nat) : Bool := mayoriaDeLaAsamblea votos miembros

/-- Art. 444: la consulta para una constituyente la pueden pedir "las dos
terceras partes de la Asamblea Nacional". -/
def asambleaPideConstituyente (votos miembros : Nat) : Bool := alMenos 2 3 votos miembros

/-- La Asamblea que puede aprobar una enmienda puede también iniciar una
reforma parcial. -/
theorem enmienda_basta_para_reforma (votos miembros : Nat) (hm : 4 ≤ miembros)
    (h : apruebaEnmienda votos miembros = true) :
    iniciaReformaParcial votos miembros = true :=
  dos_tercios_es_mayoria_de_la_asamblea votos miembros hm h

/-- Arts. 442 y 444: en el referéndum se aprueba con "la mitad más uno de los
votos válidos". Se lee como más de la mitad (I-17). -/
def apruebaReferendum (si validos : Nat) : Bool := validos < si * 2

example : apruebaReferendum 51 100 = true := by decide
example : apruebaReferendum 50 100 = false := by decide
example : apruebaReferendum 51 101 = true := by decide

/-! ## Art. 101: silla vacía -/

/-- Art. 101: en las sesiones de los gobiernos autónomos descentralizados "existirá la silla
vacía que ocupará una representante o un representante ciudadano en función de los temas a
tratarse, con el propósito de participar en su debate y en la toma de decisiones". El modelo
cuenta el voto de quien ocupa la silla vacía como uno más en la votación (I-55). -/
def votantesConSillaVacia (integrantes : Nat) (sillaOcupada : Bool) : Nat :=
  integrantes + if sillaOcupada then 1 else 0

/-- En un concejo de 11 integrantes, 6 votos son mayoría absoluta. Con la silla vacía ocupada
votan 12, y 6 votos ya no alcanzan. -/
example : mayoriaAbsoluta 6 (votantesConSillaVacia 11 false) = true := by decide
example : mayoriaAbsoluta 6 (votantesConSillaVacia 11 true) = false := by decide


/-! ## Art. 100: instancias de participación -/

/-- Art. 100: en todos los niveles de gobierno se conformarán instancias de participación
"integradas por autoridades electas, representantes del régimen dependiente y representantes de
la sociedad del ámbito territorial de cada nivel de gobierno". Se exigen los tres grupos (I-252). -/
def instanciaParticipacionConforme (autoridadesElectas regimenDependiente sociedad : Nat) : Bool :=
  decide (0 < autoridadesElectas) && decide (0 < regimenDependiente) && decide (0 < sociedad)

example : instanciaParticipacionConforme 2 1 3 = true := by decide
example : instanciaParticipacionConforme 2 0 3 = false := by decide
end LeyesEcuador.Constitucion
