import LeyesEcuador.LeyCompanias.CompaniasDeberesDelAdministrador

/-!
# Comisarios, balances, comandita por acciones y economía mixta (Ley de Compañías, Arts. 275, 284, 288, 289, 291, 292, 299, 300, 304, 306, 307 y 312)

Autor: Daniel Sánchez

Quién no puede ser comisario, los plazos para preparar y conocer el balance, el perito que pide un
accionista, las anónimas del Estado (`innumerado-tras-300-1`), la remuneración y el veto de los
comanditados, y el directorio de la economía mixta.

Los plazos llegan ya contados (I-1227).
-/

namespace LeyesEcuador.LeyCompanias

open Constitucion

/-! ## Comisarios (Arts. 275, 284 y 288) -/

/-- Lo que el Art. 275 mira de quien va a ser comisario. -/
structure AspiranteAComisario where
  inhabilitadoParaElComercio : Bool
  empleadoORetribuido : Bool
  /-- Accionista o tenedor de partes beneficiarias. -/
  accionistaOBeneficiario : Bool
  parentescoConAdministrador : Parentesco
  dependeDeUnAdministrador : Bool
  domiciliadoEnElPais : Bool

/-- Art. 275: no pueden serlo los inhabilitados para el comercio; los empleados y quienes reciban retribuciones de la compañía,
"salvo los accionistas y tenedores de las partes beneficiarias"; "Los cónyuges de los administradores y quienes estén con
respecto a los administradores o directores dentro del cuarto grado civil de consanguinidad o segundo de afinidad"; sus
dependientes; ni "Las personas que no tuvieren su domicilio dentro del país." El conviviente no aparece en esta lista, a
diferencia de la del Art. 261. -/
def puedeSerComisario (a : AspiranteAComisario) : Bool :=
  !a.inhabilitadoParaElComercio && (!a.empleadoORetribuido || a.accionistaOBeneficiario) &&
    (!parienteCercano a.parentescoConAdministrador ||
      a.parentescoConAdministrador == .convivienteReconocido) &&
    !a.dependeDeUnAdministrador && a.domiciliadoEnElPais

example : puedeSerComisario ⟨false, false, false, .afinidad 2, false, true⟩ = false := by decide
example : puedeSerComisario ⟨false, false, false, .afinidad 3, false, true⟩ = true := by decide
example : puedeSerComisario ⟨false, false, false, .ninguno, false, false⟩ = false := by decide

/-- Art. 284: denuncian al comisario negligente "accionistas que representen por lo menos la quinta parte del capital pagado". -/
def puedenDenunciarAlComisario (capital capitalPagado : Nat) : Bool := alMenos 1 5 capital capitalPagado

/-- Quien reúne la quinta parte reúne también el diez por ciento del Art. 213, al que el Art. 284 remite. -/
theorem denunciante_puede_convocar (c p : Nat) (h : puedenDenunciarAlComisario c p = true) :
    puedePedirConvocatoria c p = true := by
  simp only [puedenDenunciarAlComisario, puedePedirConvocatoria, alMenos, decide_eq_true_eq] at *
  omega

/-- Art. 288: la omisión del comisario se sanciona "con multa de hasta doce salarios básicos unificados del trabajador en
general." Es el tope general del Art. 457. -/
def multaAlComisarioValida (anio multa : Nat) : Bool := multaDentroDelTope anio multa

example : multaAlComisarioValida 2026 (usd 5784) = true := by decide

/-! ## Preparación y conocimiento del balance (Arts. 289, 291 y 292) -/

/-- Art. 289: los administradores elaboran el balance "en el plazo máximo de tres meses contados desde el cierre del ejercicio
económico anual". Mes del año siguiente en que se termina (1 = enero): el cierre es el 31 de diciembre (I-1214). -/
def balanceDeAnonimaATiempo (mesDelAnioSiguiente : Nat) : Bool := juntaOrdinariaATiempo mesDelAnioSiguiente

/-- Art. 291: los comisarios informan "dentro de los quince días siguientes a la fecha de dicha entrega". -/
def informeDelComisarioATiempo (diasDesdeLaEntrega : Nat) : Bool := decide (diasDesdeLaEntrega ≤ 15)

/-- Art. 292: los estados financieros se ponen a disposición "por lo menos cinco días antes de la fecha de reunión de la junta
general que deba conocerlos"; en las que cotizan en bolsa, "con por lo menos veintiún días de anticipación a la fecha de la
reunión." Son los mismos días que pide la convocatoria. -/
def informacionFinancieraATiempo (cotizaEnBolsa : Bool) (diasAntes : Nat) : Bool :=
  convocadaATiempo diasAntes (anticipacionMinimaAnonima cotizaEnBolsa 0)

example : informacionFinancieraATiempo false 5 = true ∧ informacionFinancieraATiempo true 20 = false := by
  decide

/-- Si el comisario usa sus quince días y luego se convoca con cinco, el balance debe entregarse al menos veinte días antes de
la junta: con la junta el 31 de marzo (día 90), hasta el día 70. -/
example : 90 - (15 + 5) = 70 := rfl

/-! ## Perito y rectificaciones (Arts. 299 y 300) -/

/-- Art. 299: el perito se pide, "bajo pena de caducidad del derecho, dentro del mes contado desde la entrega del balance y más
documentos por el administrador." -/
def puedePedirPerito (mesesCompletosDesdeLaEntrega : Nat) : Bool := decide (mesesCompletosDesdeLaEntrega < 1)

/-- Art. 300: si las cifras no son exactas, la Superintendencia concede "el plazo de hasta treinta días para que se proceda a las
rectificaciones o se formulen los descargos pertinentes", y "podrá ampliar dicho plazo." -/
def rectificacionATiempo (dias plazoConcedido ampliacion : Nat) : Bool :=
  decide (dias ≤ min plazoConcedido 30 + ampliacion)

example : rectificacionATiempo 30 45 0 = true ∧ rectificacionATiempo 31 45 0 = false ∧
    rectificacionATiempo 45 30 15 = true := by decide

/-! ## Anónimas del Estado -/

/-- `innumerado-tras-300-1`: solo en lo societario, siguen esta sección "las sociedades anónimas cuyo capital societario esté
integrado única o mayoritariamente con recursos provenientes de" entidades del sector público, empresas públicas o anónimas
del Estado. "Para los demás efectos, dichas empresas se sujetarán a las disposiciones contenidas en la Ley Orgánica de
Empresas Públicas." -/
inductive RegimenDeLaAnonima where
  | leyDeCompanias
  | leyDeEmpresasPublicas
  deriving Repr, DecidableEq

def regimenAplicable (capitalPublico capitalTotal : Nat) (asuntoSocietario : Bool) : RegimenDeLaAnonima :=
  if mayoriaAbsoluta capitalPublico capitalTotal && !asuntoSocietario then .leyDeEmpresasPublicas
  else .leyDeCompanias

example : regimenAplicable 51 100 false = .leyDeEmpresasPublicas := by decide
example : regimenAplicable 51 100 true = .leyDeCompanias := by decide
example : regimenAplicable 50 100 false = .leyDeCompanias := by decide

/-! ## Comandita por acciones (Arts. 304, 306 y 307) -/

/-- Art. 304: los comanditados que administran reciben lo que fije el contrato "y, en caso de no fijarlo, a una cuarta parte de las
que se distribuyan entre los socios. Si fueren varios, esta participación se dividirá entre ellos según convenio, y, a falta de
éste, en partes iguales." La cuarta parte sale de las utilidades que se van a repartir (I-1239). Devuelve lo que recibe cada
administrador y lo que queda para los socios. -/
def remuneracionDeComanditados (utilidadARepartir administradores : Nat) (pactada : Option Nat) :
    Nat × Nat :=
  let total := min (pactada.getD (utilidadARepartir / 4)) utilidadARepartir
  let cadaUno := total / administradores
  (cadaUno, utilidadARepartir - cadaUno * administradores)

example : remuneracionDeComanditados (usd 1000) 2 none = (usd 125, usd 750) := by decide
example : remuneracionDeComanditados (usd 1000) 1 (some (usd 100)) = (usd 100, usd 900) := by decide

/-- Lo pagado a los administradores y el resto suman la utilidad. -/
theorem remuneracion_suma (u n : Nat) (p : Option Nat) :
    (remuneracionDeComanditados u n p).1 * n + (remuneracionDeComanditados u n p).2 = u := by
  simp only [remuneracionDeComanditados]
  have h1 := Nat.div_mul_le_self (min (p.getD (u / 4)) u) n
  have h2 := Nat.min_le_right (p.getD (u / 4)) u
  omega

/-- Art. 306: "El socio comanditado si sólo fuere uno, o la mitad más uno de ellos si fueren varios, tienen derecho de veto sobre las
resoluciones de la junta general." Más de la mitad de las personas (I-1240). -/
def comanditadosVetan (vetan comanditados : Nat) : Bool := mayoriaAbsoluta vetan comanditados

example : comanditadosVetan 1 1 = true ∧ comanditadosVetan 1 2 = false ∧ comanditadosVetan 2 3 = true := by
  decide

/-- Art. 307: el comanditario que es sociedad extranjera y no presenta su certificación "por dos o más años consecutivos podrá ser
excluido de la compañía". Y puede ser empleado, "pero no puede dársele el uso de la firma social ni aún por poder." -/
def comanditarioExtranjeroExcluible (aniosSinPresentar : Nat) : Bool := sociaExtranjeraExcluible aniosSinPresentar

/-! ## Economía mixta (Art. 312) -/

/-- Art. 312: en el directorio "deberán estar representados necesariamente tanto los accionistas del sector público como los del
sector privado, en proporción al capital aportado por uno y otro." El modelo admite los puestos públicos que quedan a menos de
un puesto de la proporción exacta, con al menos uno por sector (I-1241). -/
def directorioMixtoValido (puestosPublicos puestosPrivados capitalPublico capitalPrivado : Nat) : Bool :=
  let puestos := puestosPublicos + puestosPrivados
  let capital := capitalPublico + capitalPrivado
  decide (0 < puestosPublicos) && decide (0 < puestosPrivados) &&
    decide (puestos * capitalPublico < (puestosPublicos + 1) * capital) &&
    decide (puestosPublicos * capital < puestos * capitalPublico + capital)

example : directorioMixtoValido 3 2 60 40 = true := by decide
example : directorioMixtoValido 2 3 60 40 = false := by decide
example : directorioMixtoValido 5 0 95 5 = false ∧ directorioMixtoValido 4 1 95 5 = true := by decide

/-- Art. 312: "Cuando la aportación del sector público exceda del cincuenta por ciento del capital de la compañía, uno de los directores
de este sector será presidentes del directorio." -/
def presideElSectorPublico (capitalPublico capitalTotal : Nat) : Bool :=
  mayoriaAbsoluta capitalPublico capitalTotal

example : presideElSectorPublico 50 100 = false ∧ presideElSectorPublico 51 100 = true := by decide

end LeyesEcuador.LeyCompanias
