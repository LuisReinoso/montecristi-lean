import LeyesEcuador.Constitucion.FinanzasPublicas
import LeyesEcuador.Constitucion.Territorio

/-!
# Comité de Deuda, emisiones y garantías soberanas (COPLAFIP, Arts. 138 a 142 y 144 a 147)

Autor: Daniel Sánchez

Qué operaciones pasan por el Comité de Deuda y Financiamiento, los umbrales del
0,15 % del Presupuesto General, dónde se negocian los títulos y cuándo puede el
Estado garantizar una deuda ajena.
-/

namespace LeyesEcuador.Coplafip

open Constitucion

/-! ## Arts. 138 a 140: Comité de Deuda y Financiamiento -/

/-- Art. 138: el Comité "estará integrado por el Presidente(a) de la República o su delegado, quien lo
presidirá; el Ministro(a) a cargo de las finanzas públicas o su delegado y el Secretario(a)
Nacional de Planificación y Desarrollo o su delegado." El Subsecretario de Endeudamiento es solo
secretario. El quórum y la votación los fija el reglamento del propio Comité. -/
def integrantesDelComite : List String :=
  ["Presidencia", "Ministerio de Finanzas", "Secretaría de Planificación"]

theorem comite_de_tres : integrantesDelComite.length = 3 := rfl

/-- Quién autoriza una operación de endeudamiento. -/
inductive QuienAutoriza where
  | comiteDeDeuda
  | juntaDePoliticaFinancieraYMonetaria
  /-- Bajo el monto que fija el propio Comité no hace falta autorización. -/
  | nadieBajoElMontoExento
  deriving Repr, DecidableEq

/-- Art. 139: el Comité "autorizará mediante resolución, la contratación o novación de operaciones de
endeudamiento público en el Presupuesto General del Estado", y "Cada entidad del sector público
que tenga la calidad de persona jurídica de derecho público, con la autorización previa del
Comité de Deuda y Financiamiento podrá resolver en forma definitiva sobre el endeudamiento
correspondiente".
Art. 139: "Se exceptúan las líneas contingentes contratadas por el Banco Central del Ecuador por
cuenta propia, para atender necesidades de liquidez, las cuales serán reguladas y autorizadas por
la Junta de Política y Regulación Financiera y Monetaria."
Art. 140, numeral 6: al Comité le toca "Establecer el monto máximo de contratación de deuda pública,
por tipo, que no requiere autorización del comité, en casos no contemplados en este Código." -/
def quienAutorizaLaDeuda (lineaContingenteDelBancoCentral bajoElMontoDelArt140 : Bool) :
    QuienAutoriza :=
  if lineaContingenteDelBancoCentral then .juntaDePoliticaFinancieraYMonetaria
  else if bajoElMontoDelArt140 then .nadieBajoElMontoExento
  else .comiteDeDeuda

/-- El comité del Art. 289 de la Constitución es el que autoriza toda deuda que no sea la línea
del Banco Central ni quede bajo el monto exento del Art. 140: sin su autorización no se contrata. -/
theorem sin_comite_no_hay_deuda (planificada : Bool) :
    quienAutorizaLaDeuda false false = .comiteDeDeuda ∧ deudaContratable planificada false = false := by
  cases planificada <;> decide

/-- Art. 140, numeral 2: del deber de aprobar los términos financieros "Se excluyen los contratos de
mutuo de deuda pública interna de los Gobiernos Autónomos Descentralizados y la deuda
flotante." -/
def comiteApruebaTerminos (mutuoInternoDeGad deudaFlotante : Bool) : Bool :=
  !mutuoInternoDeGad && !deudaFlotante

/-- Art. 140, numeral 2: los mutuos con multilaterales, gobiernos, bancos o proveedores "cuyo monto no
supere el 0.15% del Presupuesto General del Estado, que no requiera garantía soberana, no deberá
contar con el análisis y recomendación del Comité de Deuda y Financiamiento previo al proceso de
negociación formal con el prestamista." El 0,15 % son quince diezmilésimas. -/
def requiereAnalisisPrevioDelComite (monto presupuestoGeneral : Nat) (garantiaSoberana : Bool) :
    Bool :=
  decide (presupuestoGeneral * 15 < monto * 10000) || garantiaSoberana

/-- Con un presupuesto de 36.000 millones el umbral son 54 millones. -/
example : requiereAnalisisPrevioDelComite 54 36000 false = false := by decide
example : requiereAnalisisPrevioDelComite 55 36000 false = true := by decide

/-- La garantía soberana exige el análisis sea cual sea el monto. -/
theorem garantia_siempre_se_analiza (m p : Nat) :
    requiereAnalisisPrevioDelComite m p true = true := by
  simp [requiereAnalisisPrevioDelComite]

/-! ## Art. 141: verificación previa -/

structure SolicitudDeDeuda where
  saldoActual : Nat
  nuevaDeuda : Nat
  /-- Límite del Código. -/
  limiteDelCodigo : Nat
  /-- Límite fijado por la Asamblea para el ejercicio. -/
  limiteDeLaAsamblea : Nat
  sostenibleYConveniente : Bool
  proyectoPrioritario : Bool
  deriving Repr, DecidableEq

/-- Art. 141: el ente rector verifica "Que con la operación no se exceda el límite de endeudamiento
previsto en este Código ni el fijado por la Asamblea Nacional, para el respectivo ejercicio
fiscal anual" y "Que el endeudamiento público sea sostenible y conveniente al Estado". Antes de
usar los recursos hay que verificar "que el proyecto o programa haya sido declarado
prioritario". -/
def superaLaVerificacion (s : SolicitudDeDeuda) : Bool :=
  decide (s.saldoActual + s.nuevaDeuda ≤ s.limiteDelCodigo) &&
    decide (s.saldoActual + s.nuevaDeuda ≤ s.limiteDeLaAsamblea) && s.sostenibleYConveniente

def puedeUsarLosRecursos (s : SolicitudDeDeuda) : Bool :=
  superaLaVerificacion s && s.proyectoPrioritario

/-- Manda el menor de los dos límites. -/
theorem rige_el_limite_menor (s : SolicitudDeDeuda) (h : superaLaVerificacion s = true) :
    s.saldoActual + s.nuevaDeuda ≤ min s.limiteDelCodigo s.limiteDeLaAsamblea := by
  simp only [superaLaVerificacion, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.le_min.mpr h.1

example : superaLaVerificacion ⟨90, 10, 120, 99, true, true⟩ = false := by decide

/-! ## Arts. 142, 144 y 145: emisión, negociación y pago de títulos -/

/-- Art. 142: "En el caso de emisiones de títulos valores de la banca pública cuyo monto anual supere
el 0.15% del Presupuesto General del Estado deberá contar con el análisis y recomendación del ente
rector de las finanzas públicas." -/
def bancaPublicaRequiereRecomendacion (emisionAnual presupuestoGeneral : Nat) : Bool :=
  decide (presupuestoGeneral * 15 < emisionAnual * 10000)

/-- Es el mismo umbral que el del Art. 140 para los mutuos sin garantía. -/
theorem mismo_umbral_que_140 (m p : Nat) :
    bancaPublicaRequiereRecomendacion m p = requiereAnalisisPrevioDelComite m p false := by
  simp [bancaPublicaRequiereRecomendacion, requiereAnalisisPrevioDelComite]

/-- Art. 144: "Toda emisión de bonos, en moneda de curso legal o extranjera, se negociará en forma
universal, a través de las bolsas de valores y/o plataformas de negociación. Se exceptúan de la
negociación en forma universal a las transacciones que se realicen en forma directa entre
entidades y organismos del sector público." -/
def debeNegociarseEnBolsa (vendedorPublico compradorPublico : Bool) : Bool :=
  !(vendedorPublico && compradorPublico)

/-- El Estado no puede colocar bonos directamente con un inversionista privado. -/
example : debeNegociarseEnBolsa true false = true := by decide

/-- Art. 145: el pago de capital e intereses "se hará por medio del Banco Central del Ecuador, como
agente oficial del Estado", y "Esta disposición no será aplicable a las obligaciones de emisión
propias de las entidades de banca pública competentes." -/
def seInstrumentaPorElBancoCentral (emisionPropiaDeBancaPublica : Bool) : Bool :=
  !emisionPropiaDeBancaPublica

/-! ## Arts. 146 y 147: garantías soberanas -/

inductive Garantizado where
  | entidadPublica
  | bancaPublica
  /-- Empresa de derecho privado, con su porcentaje de acciones del Estado. -/
  | empresaPrivada (accionesDelEstado : Nat)
  | otraPersonaPrivada
  deriving Repr, DecidableEq

/-- Art. 146: "En ningún caso se otorgará garantías por parte del Estado o de sus entidades a favor de
personas naturales o jurídicas de derecho privado, inclusive las que no tengan finalidad de
lucro, con excepción de la banca pública y aquellas empresas de derecho privado con al menos un
70% de acciones del Estado." -/
def puedeSerGarantizado : Garantizado → Bool
  | .entidadPublica | .bancaPublica => true
  | .empresaPrivada acciones => decide (70 ≤ acciones)
  | .otraPersonaPrivada => false

structure PedidoDeGarantia where
  beneficiario : Garantizado
  /-- Infraestructura, o rentabilidad suficiente para servir la deuda. -/
  destino : DestinoDeuda
  capacidadDePago : Bool
  plazoEnDias : Nat
  /-- Hay mecanismos para restituir lo que el Estado pague como garante. -/
  mecanismoDeRestitucion : Bool
  deriving Repr, DecidableEq

/-- Art. 146: la garantía es para "proyectos y programas de inversión en infraestructura, o para
proyectos, programas de inversión que generen la rentabilidad necesaria para el servicio de la
deuda", solo cuando la entidad evidencie "que cuentan con capacidad de pago de la deuda
respectiva"; "No se podrán emitir garantías soberanas a las otras entidades, organismos y
entidades del Sector Público, para operaciones de endeudamiento con plazo menor a 360 días"; y
"se deberá establecer e instrumentar los mecanismos necesarios para la restitución de los valores
que el Estado pudiere llegar a pagar en su calidad de garante". -/
def garantiaProcede (p : PedidoDeGarantia) : Bool :=
  puedeSerGarantizado p.beneficiario && destinoPermitido p.destino && p.capacidadDePago &&
    decide (360 ≤ p.plazoEnDias) && p.mecanismoDeRestitucion

/-- Con mayoría estatal del 69 % no hay garantía. -/
example : garantiaProcede ⟨.empresaPrivada 69, .infraestructura, true, 3650, true⟩ = false := by
  decide
example : garantiaProcede ⟨.empresaPrivada 70, .infraestructura, true, 3650, true⟩ = true := by
  decide

/-- La capacidad de pago se exige también para la infraestructura. -/
theorem infraestructura_tambien_paga (b : Garantizado) (d : Nat) (m : Bool) :
    garantiaProcede ⟨b, .infraestructura, false, d, m⟩ = false := by
  simp [garantiaProcede]

/-- Art. 147: el ente rector cancela lo que no pague la entidad garantizada y toma de sus cuentas los
recursos "en pago de valores que hubiere cancelado, con los costos financieros que se hubiere
pactado en el respectivo convenio de restitución de valores." -/
def restitucionAlGarante (pagadoPorElEstado costosFinancieros : Nat) : Nat :=
  pagadoPorElEstado + costosFinancieros

/-- La garantía no es una donación: el Estado recupera al menos lo que pagó. -/
theorem garante_recupera_lo_pagado (p c : Nat) : p ≤ restitucionAlGarante p c :=
  Nat.le_add_right p c

end LeyesEcuador.Coplafip
