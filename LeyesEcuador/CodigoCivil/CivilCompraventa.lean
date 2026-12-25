import LeyesEcuador.CodigoCivil.CivilArrendamiento
import LeyesEcuador.CodigoCivil.Personas

/-!
# Compraventa: arras, cabida, saneamiento y pactos accesorios (Código Civil, Arts. 1733 a 1826)

Autor: Daniel Sánchez

> Art. 1806: "La acción redhibitoria dura seis meses respecto de las cosas
> muebles y un año respecto de los bienes raíces".

Los montos están en centavos y cada división se redondea hacia abajo (I-01).
Los plazos de meses y años se cuentan en meses completos (I-1505); los de días
y horas, sin el día inicial (I-1503).

Lean prueba, entre otras cosas, que la preferencia entre dos compradores
(Art. 1757) es la misma que entre dos arrendatarios (Art. 1863), que la
acción de rebaja del precio dura más que la redhibitoria (Arts. 1806 y 1809)
y que el pacto comisorio y el de retroventa nunca pasan de cuatro años.
-/

namespace LeyesEcuador.CodigoCivil.Compraventa

open LeyesEcuador.CodigoCivil

/-! ## Arts. 1733 y 1735: calificación y capacidad -/

/-- Art. 1733: "Cuando el precio consiste parte en dinero y parte en otra
cosa, se entenderá permuta si la cosa vale más que el dinero, y venta en el
caso contrario." -/
def esPermuta (dinero valorDeLaCosa : Nat) : Bool := decide (dinero < valorDeLaCosa)

/-- Art. 1735: "Es nulo el contrato de venta entre cónyuges, y entre padres e
hijos, mientras éstos sean incapaces." -/
def ventaNulaPorParentesco (entreConyuges entrePadreEHijo : Bool) (edadDelHijo : Nat)
    (hijoIncapazPorOtraCausa : Bool) : Bool :=
  entreConyuges || (entrePadreEHijo && (esMenorDeEdad edadDelHijo || hijoIncapazPorOtraCausa))

/-! ## Arts. 1742 y 1743: arras -/

/-- Art. 1742: cada contratante puede retractarse, "el que ha dado las arras,
perdiéndolas; y el que las ha recibido, restituyéndolas dobladas." Lo que
pierde quien las dio o lo que restituye quien las recibió. De lo restituido, la
mitad ya era del otro: a los dos les cuesta un tanto de las arras. -/
def costoDeRetractarse (arras : Nat) (dioLasArras : Bool) : Nat :=
  if dioLasArras then arras else 2 * arras

/-- Art. 1743: sin plazo pactado, "no habrá lugar a la retractación después de
los dos meses subsiguientes a la convención, ni después de otorgada escritura
pública de la venta o de principiada la entrega." -/
def puedeRetractarse (mesesDesdeLaConvencion : Nat) (plazoPactado : Option Nat)
    (escrituraOEntrega : Bool) : Bool :=
  !escrituraOEntrega && decide (mesesDesdeLaConvencion < plazoPactado.getD 2)

/-! ## Art. 1757: venta de una misma cosa a dos personas -/

/-- Art. 1757: "Si alguno vende separadamente una misma cosa a dos personas,
el comprador que haya entrado en posesión será preferido al otro. Si ha hecho
la entrega a los dos, aquél a quien se haya hecho primero será preferido. Si
no se ha entregado a ninguno, prevalecerá el título más antiguo." -/
def prefiereAlPrimerComprador (a b : Arrendamiento.Arrendatario) : Bool :=
  match a.fechaDeEntrega, b.fechaDeEntrega with
  | some _, none => true
  | none, some _ => false
  | some x, some y => decide (x ≤ y)
  | none, none => decide (a.fechaDelTitulo ≤ b.fechaDelTitulo)

/-- La regla es la misma del Art. 1863 para dos arrendatarios. -/
theorem compradores_como_arrendatarios (a b : Arrendamiento.Arrendatario) :
    prefiereAlPrimerComprador a b = Arrendamiento.prefiereAlPrimero a b := rfl

/-! ## Arts. 1772 y 1774: venta de un predio por su cabida -/

/-- Ajuste del precio cuando la cabida real difiere de la declarada. -/
structure AjusteDeCabida where
  /-- Lo que el comprador paga de más o el vendedor rebaja. -/
  ajuste : Nat
  /-- Si el comprador puede, además, desistir del contrato. -/
  puedeDesistir : Bool
  deriving Repr, DecidableEq

/-- Art. 1772: si la cabida real es mayor, "deberá el comprador aumentar
proporcionalmente el precio; salvo que el precio de la cabida que sobre,
alcance a más de una décima parte del precio de la cabida real". Si es menor,
el vendedor sufre "una disminución proporcional del precio; pero si el precio
de la cabida que falte alcanza a más de una décima parte del precio de la
cabida completa", el comprador puede desistir. Precio por unidad de medida. -/
def ajusteDeCabida (precioPorUnidad declarada real : Nat) : AjusteDeCabida :=
  if declarada < real then
    let sobra := real - declarada
    ⟨precioPorUnidad * sobra, decide (real < 10 * sobra)⟩
  else
    let falta := declarada - real
    ⟨precioPorUnidad * falta, decide (declarada < 10 * falta)⟩

/-- Un predio de 100 hectáreas declaradas: con 108 reales se aumenta el precio
sin derecho a desistir; con 115 reales, el comprador puede desistir. -/
example : ajusteDeCabida 1000 100 108 = ⟨8000, false⟩ ∧
    (ajusteDeCabida 1000 100 115).puedeDesistir = true := by decide

/-- Art. 1774: "Las acciones dadas en los dos artículos precedentes expiran al
cabo de un año contado desde la entrega." -/
def accionDeCabidaVigente (mesesDesdeLaEntrega : Nat) : Bool := decide (mesesDesdeLaEntrega < 12)

/-! ## Arts. 1787, 1790 y 1796: saneamiento por evicción -/

/-- Art. 1787, numeral 5: el saneamiento comprende "El aumento de valor que la
cosa evicta haya tomado en poder del comprador". Art. 1790: "El aumento de
valor debido a causas naturales o al tiempo, no se abonará en lo que
excediere a la cuarta parte del precio de la venta; a menos de probarse mala
fe en el vendedor". -/
def aumentoNaturalAbonado (aumento precio : Nat) (malaFe : Bool) : Nat :=
  if malaFe then aumento else min aumento (precio / 4)

theorem aumento_tope (a p : Nat) : aumentoNaturalAbonado a p false ≤ p / 4 := Nat.min_le_right _ _

/-- Art. 1796: "La acción de saneamiento por evicción prescribe en cuatro
años; mas por lo tocante a la sola restitución del precio, prescribe según las
reglas generales." La regla general de la acción ordinaria son diez años (Art.
2415). Meses desde la sentencia de evicción o desde la restitución. -/
def saneamientoPorEviccionVigente (meses : Nat) (soloRestitucionDelPrecio : Bool) : Bool :=
  decide (meses < if soloRestitucionDelPrecio then 120 else 48)

example : saneamientoPorEviccionVigente 60 false = false := by decide
example : saneamientoPorEviccionVigente 60 true = true := by decide

/-! ## Arts. 1806, 1809 y 1810: vicios redhibitorios -/

/-- Art. 1806: la acción redhibitoria dura "seis meses respecto de las cosas
muebles y un año respecto de los bienes raíces". "El tiempo se cuenta desde la
entrega real." Plazo en meses, salvo ley especial o pacto. -/
def mesesRedhibitoria (raiz : Bool) (pactado : Option Nat) : Nat :=
  pactado.getD (if raiz then 12 else 6)

/-- Art. 1809: "La acción para pedir rebaja del precio, sea en el caso del Art.
1798, o en el del Art. 1808, prescribe en un año para los bienes muebles y en
dieciocho meses para los bienes raíces." -/
def mesesRebajaDelPrecio (raiz : Bool) : Nat := if raiz then 18 else 12

/-- Sin pacto, la rebaja dura seis meses más que la redhibitoria. -/
theorem rebaja_dura_mas (r : Bool) : mesesRedhibitoria r none + 6 = mesesRebajaDelPrecio r := by
  cases r <;> rfl

/-- Art. 1810: si la cosa se remite a lugar distante, la rebaja "prescribirá en
un año contado desde la entrega al consignatario, con más el término de
emplazamiento que corresponda a la distancia." Días desde la entrega al
consignatario, días del año (Art. 33) y del emplazamiento. -/
def rebajaPorRemesaVigente (dias diasDelAnio diasDeEmplazamiento : Nat) : Bool :=
  decide (dias ≤ diasDelAnio + diasDeEmplazamiento)

/-! ## Arts. 1815, 1819 y 1820: falta de pago y pacto comisorio -/

/-- Art. 1815: resuelta la venta por falta de pago, se restituyen al vendedor
los frutos "ya en su totalidad, si ninguna parte del precio se le hubiere
pagado, ya en la proporción que corresponda a la parte del precio que no
hubiere sido pagada." -/
def frutosRestituidos (frutos precio pagado : Nat) : Nat :=
  frutos * (precio - pagado) / precio

theorem sin_pago_todos_los_frutos (f p : Nat) (h : 0 < p) : frutosRestituidos f p 0 = f := by
  simp [frutosRestituidos, Nat.mul_div_cancel _ h]

/-- Art. 1819: con pacto comisorio de resolución ipso facto, "el comprador
podrá, sin embargo, hacerlo subsistir, pagando el precio, lo más tarde, en las
veinticuatro horas subsiguientes a la notificación judicial de la demanda." -/
def salvaLaVenta (horasDesdeLaNotificacion : Nat) (pagoElPrecio : Bool) : Bool :=
  pagoElPrecio && decide (horasDesdeLaNotificacion ≤ 24)

/-- Art. 1820: "El pacto comisorio prescribe en el plazo prefijado por las
partes, si no pasare de cuatro años, contados desde la fecha del contrato."
"Transcurridos estos cuatro años, prescribe necesariamente, sea que se haya
estipulado un plazo más largo o ninguno." Meses. -/
def mesesDelPactoComisorio (pactado : Option Nat) : Nat := min (pactado.getD 48) 48

/-! ## Arts. 1825 y 1826: retroventa y mejor comprador -/

/-- Art. 1825: "El tiempo para intentar la acción de retroventa no podrá pasar
de cuatro años, contados desde la fecha del contrato." -/
def mesesDeRetroventa (pactado : Nat) : Nat := min pactado 48

theorem comisorio_y_retroventa_cuatro_anios (p : Nat) :
    mesesDelPactoComisorio (some p) = mesesDeRetroventa p := rfl

/-- Ninguno de los dos pactos pasa de cuatro años. -/
theorem pactos_hasta_cuatro_anios (p : Option Nat) (q : Nat) :
    mesesDelPactoComisorio p ≤ 48 ∧ mesesDeRetroventa q ≤ 48 :=
  ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

/-- Art. 1825: el comprador tiene derecho a "noticia anticipada, que no bajará
de seis meses para los bienes raíces, ni de quince días para las cosas
muebles." Días de anticipación, con los días de los seis meses calculados
según el Art. 33. -/
def noticiaSuficiente (diasDeAnticipacion : Nat) (raiz : Bool) (diasDeSeisMeses : Nat) : Bool :=
  decide ((if raiz then diasDeSeisMeses else 15) ≤ diasDeAnticipacion)

/-- Art. 1826: el pacto de resolver si se presenta quien mejore la compra vale
"dentro de cierto tiempo, que no podrá pasar de un año". Meses. -/
def mesesDelPactoDeMejorComprador (pactado : Nat) : Nat := min pactado 12

end LeyesEcuador.CodigoCivil.Compraventa
