import LeyesEcuador.ContratacionPublica.ContratacionAmbito
import LeyesEcuador.COOTAD.CootadReformaGestion

/-!
# Preferencias y régimen especial (LOSNCP, Arts. 35, 35.1, 37 y 38)

Autor: Daniel Sánchez

A quién se prefiere y en qué orden, el 80 % local de la Amazonía y de los gobiernos autónomos, y los
límites de la contratación entre entidades del Estado.

El Art. 35.1 lo agregó la Ley Reformatoria del COOTAD (R.O.-3S. 425, 9-XII-2026). Remite al Art. 278.1
del COOTAD, que ya tiene su regla en `CootadReformaGestion.lean`: aquí se usa la misma.
-/

namespace LeyesEcuador.ContratacionPublica

/-! ## Art. 35: orden de prelación -/

/-- Tamaño o clase del proveedor para el orden del Art. 35. -/
inductive Preferido where
  | economiaPopularYSolidaria
  | negocioPopular
  | artesano
  | micro
  | pequena
  | agriculturaFamiliarCampesina
  /-- Emprendimiento que consta en el Registro Nacional de Emprendimiento. -/
  | emprendimientoRegistrado
  | mediana
  | sinPreferencia
  deriving Repr, DecidableEq

/-- Art. 35: "Para la aplicación de las medidas de preferencia se utilizará el siguiente orden de
prelación": en el primer nivel, "Actores de la economía popular y solidaria, negocios populares,
artesanos, micro y pequeñas empresas o productores, agricultura familiar campesina, y
emprendimientos"; en el segundo, las medianas empresas. -/
def nivelDePrelacion : Preferido → Option Nat
  | .mediana => some 2
  | .sinPreferencia => none
  | _ => some 1

/-- `a` se prefiere a `b` por su clase. Dentro del primer nivel la Ley no ordena a unos sobre
otros. -/
def prefierePorClase (a b : Preferido) : Bool :=
  match nivelDePrelacion a, nivelDePrelacion b with
  | some i, some j => decide (i < j)
  | some _, none => true
  | none, _ => false

theorem micro_y_cooperativa_empatan :
    prefierePorClase .micro .economiaPopularYSolidaria = false ∧
      prefierePorClase .economiaPopularYSolidaria .micro = false := by decide

/-- Nadie se prefiere a sí mismo y la preferencia no vuelve: es un orden estricto. -/
theorem prelacion_asimetrica (a b : Preferido) (h : prefierePorClase a b = true) :
    prefierePorClase b a = false := by
  cases a <;> cases b <;> simp_all [prefierePorClase, nivelDePrelacion]

/-- Art. 35: "los proveedores participantes solo podrán beneficiarse de una única medida de preferencia
que le resulte más ventajosa". Margen, en puntos, de quien reúne varias medidas: el mayor, no la suma
(I-2104). -/
def margenAplicable (margenes : List Nat) : Nat := margenes.foldl max 0

example : margenAplicable [5, 10, 3] = 10 := by decide

/-! ## Art. 37: Amazonía -/

/-- Art. 37: en la Circunscripción Territorial Especial Amazónica, "al menos el ochenta por ciento
(80%) de los servicios contratados y de la mano de obra empleada deberá provenir de dicha
jurisdicción, salvo que exista una justificación técnica debidamente motivada." Es la misma regla que
el COOTAD da a los gobiernos autónomos, y se mide aparte en servicios y en mano de obra, como allí
(I-739). -/
def cumpleLocalEnLaAmazonia (serviciosLocales servicios trabajadoresLocales trabajadores : Nat)
    (justificacionTecnica : Bool) : Bool :=
  COOTAD.cumpleContratacionLocal serviciosLocales servicios trabajadoresLocales trabajadores
    justificacionTecnica

example : cumpleLocalEnLaAmazonia 80 100 16 20 false = true ∧
    cumpleLocalEnLaAmazonia 80 100 15 20 false = false := by decide

/-- Sin justificación, una mano de obra sin nadie de la Amazonía incumple siempre. -/
theorem sin_trabajadores_locales_incumple (sl s t : Nat) (ht : 0 < t) :
    cumpleLocalEnLaAmazonia sl s 0 t false = false := by
  have : ¬ 80 * t ≤ 100 * 0 := by omega
  simp only [cumpleLocalEnLaAmazonia, COOTAD.cumpleContratacionLocal, Bool.false_or, this,
    decide_false, Bool.and_false]

/-! ## Art. 35.1: gobiernos autónomos -/

/-- Art. 35.1: los pliegos de los GAD llevan preferencias "a favor de los proveedores locales y de
aquellos oferentes que garanticen que al menos el ochenta por ciento (80%) de los servicios contratados
y de la mano de obra empleada provenga de la respectiva circunscripción territorial, salvo que exista
una justificación técnica debidamente motivada". Recibe el puntaje quien es local o quien garantiza el
80 %. La justificación técnica libera del 80 % a la contratación, no da puntaje (I-2105). -/
def recibeMargenTerritorial (proveedorLocal : Bool)
    (serviciosLocales servicios trabajadoresLocales trabajadores : Nat) : Bool :=
  proveedorLocal ||
    COOTAD.cumpleContratacionLocal serviciosLocales servicios trabajadoresLocales trabajadores false

/-- Quien garantiza el 80 % recibe el margen y además cumple la obligación del Art. 278.1 del COOTAD.
Un proveedor local puede recibir el margen sin cumplirla. -/
theorem garantizar_el_80_sirve_para_las_dos (sl s tl t : Nat) (j : Bool)
    (h : COOTAD.cumpleContratacionLocal sl s tl t false = true) :
    recibeMargenTerritorial false sl s tl t = true ∧
      COOTAD.cumpleContratacionLocal sl s tl t j = true := by
  refine ⟨by simp [recibeMargenTerritorial, h], ?_⟩
  simp only [COOTAD.cumpleContratacionLocal, Bool.false_or] at h ⊢
  rw [h, Bool.or_true]

example : recibeMargenTerritorial true 0 10 0 10 = true ∧
    COOTAD.cumpleContratacionLocal 0 10 0 10 false = false := by decide

/-! ## Art. 38: régimen especial -/

/-- Art. 38, numeral 6: contrata por este régimen la empresa "cuyo capital suscrito pertenezca, por lo
menos en el 50% a entidades de derecho público o sus subsidiarias, nacionales o internacionales". -/
def empresaPuedeSerInteradministrativa (capitalPublico capital : Nat) : Bool :=
  decide (0 < capital) && decide (50 * capital ≤ 100 * capitalPublico)

/-- Art. 38, numeral 7: para las sociedades en que el Estado tenga "participación accionaria o de
capital superior al cincuenta (50%) por ciento, exclusivamente para actividades específicas en
sectores estratégicos". -/
def sociedadPuedeUsarNumeralSiete (capitalPublico capital : Nat) (actividadEstrategica : Bool) :
    Bool :=
  decide (50 * capital < 100 * capitalPublico) && actividadEstrategica

/-- Con la mitad exacta del capital, el numeral 6 admite a la empresa y el numeral 7 no. -/
example : empresaPuedeSerInteradministrativa 50 100 = true ∧
    sociedadPuedeUsarNumeralSiete 50 100 true = false := by decide

/-- Art. 38, numeral 6: la entidad contratada subcontrata "en actividades complementarias y no
esenciales, y no podrá exceder del 30% del valor total del contrato. Cualquier subcontratación deberá
ser debidamente justificada y autorizada por el Servicio Nacional de Contratación Pública." -/
def subcontratacionInteradministrativaValida (contrato subcontratado : Nat)
    (complementariaYNoEsencial justificadaYAutorizada : Bool) : Bool :=
  decide (100 * subcontratado ≤ 30 * contrato) && complementariaYNoEsencial &&
    justificadaYAutorizada

/-- La misma norma prohíbe subcontratar "la totalidad o la mayor parte del contrato" (Art. 38). Con el
tope del 30 % esa prohibición ya está cumplida: queda más de la mitad en la entidad contratada. -/
theorem tope_del_30_impide_la_mayor_parte (c s : Nat) (a b : Bool) (hc : 0 < c)
    (h : subcontratacionInteradministrativaValida c s a b = true) : 2 * s < c := by
  simp only [subcontratacionInteradministrativaValida, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

end LeyesEcuador.ContratacionPublica
