/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.PushforwardBiduality
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorComparisonIso
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorUnit

/-!
# The canonical morphisms into internal Homs and the choice of the internal Hom

The internal Hom `𝐑𝓗om(E, -)` of `D_qc` of an algebraic space is a right adjoint of `- ⊗^L E`, and
so is determined up to a unique isomorphism.  This file compares, for two choices of the right
adjoints, the canonical morphism `𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))` and the canonical
morphism `E ⟶ 𝐑𝓗om(𝐑𝓗om(E, A), A)`, and characterizes the first one by its adjoint.

## Main results

* `DCAG.RelativelyQuasiPerfect.tensorComparison_comp_rightAdjointUniq`,
  `DCAG.RelativelyQuasiPerfect.eq_tensorComparison_iff`: the first morphism for two right
  adjoints, and its characterization, in symmetric monoidal categories.
* `DCAG.RelativelyQuasiPerfect.exists_tensorComparisonQc_of_isQuasiPerfect`: the first
  morphism on `D_qc`, for any right adjoint of `E ⊗^L -` with `E` relatively quasi-perfect.
* `DCAG.RelativelyQuasiPerfect.exists_qcReflexMapOfAdj_comp_eq`: the second morphism for two
  choices of the right adjoints.

## References

* [GL26, Propositions 5.12 and 5.16].

## Tags

internal Hom, projection formula, quasi-perfect complex, algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
  CategoryTheory.Functor.OplaxMonoidal AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace DCAG.Duality DCAG.Mates DCAG.Reflexivity
  DCAG.RelativelyPerfect

section Monoidal

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory C] [SymmetricCategory D]
  {F : C ⥤ D} [F.Braided] {G : D ⥤ C} (adj : F ⊣ G) {a : C ⥤ D} (adj' : G ⊣ a) {E : D}
  [∀ (E : D) (K : C), IsIso (projectionMapRight adj E K)]

/-- The canonical morphism `H (a G) ⊗ F B ⟶ H (a (G ⊗ B))` for two right adjoints `H`, `H'` of
`- ⊗ E`: the two morphisms correspond to each other under `H ≅ H'`. -/
theorem tensorComparison_comp_rightAdjointUniq {H H' : D ⥤ D} (adjE : tensorRight E ⊣ H)
    (adjE' : tensorRight E ⊣ H') (G₀ B : C) :
    tensorComparison adj adj' adjE G₀ B ≫ (adjE.rightAdjointUniq adjE').hom.app _ =
      (adjE.rightAdjointUniq adjE').hom.app _ ▷ F.obj B ≫
        tensorComparison adj adj' adjE' G₀ B := by
  apply ((adjE'.comp adj').homEquiv _ _).symm.injective
  have h {X : D} (x : X ⟶ H.obj (a.obj (G₀ ⊗ B))) :
      ((adjE'.comp adj').homEquiv _ _).symm (x ≫ (adjE.rightAdjointUniq adjE').hom.app _) =
        ((adjE.comp adj').homEquiv _ _).symm x := by
    simp only [Adjunction.homEquiv_counit, Adjunction.comp_counit_app, Functor.comp_map,
      Functor.map_comp, Category.assoc]
    rw [← G.map_comp_assoc, ← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc]
    exact congrArg (fun φ ↦ G.map ((tensorRight E).map x ≫ φ) ≫ adj'.counit.app (G₀ ⊗ B))
      (adjE.rightAdjointUniq_hom_app_counit adjE' _)
  rw [h, homEquiv_symm_tensorComparison_eq_pushTensorIso, Adjunction.homEquiv_naturality_left_symm,
    homEquiv_symm_tensorComparison_eq_pushTensorIso, ← Iso.eq_inv_comp]
  have h₁ := pushTensorIso_inv_naturality_assoc adj E
    ((adjE.rightAdjointUniq adjE').hom.app (a.obj G₀)) B
    ((pushTensorIso adj E (H'.obj (a.obj G₀)) B).hom ≫ (adjE'.comp adj').counit.app G₀ ▷ B)
  rw [Iso.inv_hom_id_assoc, ← comp_whiskerRight] at h₁
  refine Eq.trans ?_ h₁
  congr 1
  simp only [Adjunction.comp_counit_app]
  rw [← G.map_comp_assoc]
  exact congrArg (fun φ ↦ G.map φ ≫ _) (adjE.rightAdjointUniq_hom_app_counit adjE' _).symm

/-- If the canonical morphism `H' (a G) ⊗ F B ⟶ H' (a (G ⊗ B))` is an isomorphism for one right
adjoint `H'` of `- ⊗ E`, it is one for every right adjoint `H`. -/
theorem isIso_tensorComparison_of_rightAdjoint {H H' : D ⥤ D} (adjE : tensorRight E ⊣ H)
    (adjE' : tensorRight E ⊣ H') (G₀ B : C) (h : IsIso (tensorComparison adj adj' adjE' G₀ B)) :
    IsIso (tensorComparison adj adj' adjE G₀ B) := by
  have h' : IsIso (tensorComparison adj adj' adjE G₀ B ≫
      (adjE.rightAdjointUniq adjE').hom.app (a.obj (G₀ ⊗ B))) := by
    rw [tensorComparison_comp_rightAdjointUniq adj adj' adjE adjE' G₀ B]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((adjE.rightAdjointUniq adjE').hom.app _)

/-- **The canonical morphism is determined by its adjoint**: for a right adjoint `H` of `E ⊗ -`, a
morphism `c : H (a G) ⊗ F B ⟶ H (a (G ⊗ B))` is the canonical one if and only if the projection map
`G' (E ⊗ H (a G)) ⊗ B ⟶ G' ((E ⊗ H (a G)) ⊗ F B)`, followed by `G' (E ⊗ c)` and the counit of
`G' (E ⊗ -) ⊣ H (a (-))` at `G ⊗ B`, is the counit at `G` tensored with `B`; here `G'` is the right
adjoint of `F` and the left adjoint of `a`. -/
theorem eq_tensorComparison_iff {H : D ⥤ D} (adjE : tensorLeft E ⊣ H) (G₀ B : C)
    (c : H.obj (a.obj G₀) ⊗ F.obj B ⟶ H.obj (a.obj (G₀ ⊗ B))) :
    c = tensorComparison adj adj' (adjE.ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight E))
        G₀ B ↔
      projectionMapRight adj (E ⊗ H.obj (a.obj G₀)) B ≫
          G.map ((α_ E (H.obj (a.obj G₀)) (F.obj B)).hom ≫ E ◁ c ≫ adjE.counit.app _) ≫
          adj'.counit.app _ =
        (G.map (adjE.counit.app _) ≫ adj'.counit.app G₀) ▷ B := by
  set adjR := adjE.ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight E)
  let M := H.obj (a.obj G₀)
  have hc (X : D) : adjR.counit.app X = (β_ E (H.obj X)).inv ≫ adjE.counit.app X := by
    simp [adjR, Adjunction.ofNatIsoLeft]
  have hβ : (interchange M (F.obj B) E).inv ≫ (β_ E (M ⊗ F.obj B)).inv =
      (β_ E M).inv ▷ F.obj B ≫ (α_ E M (F.obj B)).hom := by
    rw [Iso.inv_comp_eq, BraidedCategory.braiding_tensor_right_inv]
    simp [interchange_hom, SymmetricCategory.braiding_swap_eq_inv_braiding E (F.obj B)]
  have hs : ((adjR.comp adj').homEquiv _ _).symm c =
      G.map ((β_ E (M ⊗ F.obj B)).inv ≫ E ◁ c ≫ adjE.counit.app _) ≫ adj'.counit.app _ := by
    rw [Adjunction.homEquiv_counit, Adjunction.comp_counit_app, hc, Functor.comp_map,
      ← G.map_comp_assoc]
    exact congrArg (fun φ ↦ G.map φ ≫ adj'.counit.app (G₀ ⊗ B))
      (BraidedCategory.braiding_inv_naturality_left_assoc c E (adjE.counit.app _))
  have hr : (adjR.comp adj').counit.app G₀ ▷ B =
      G.map (β_ E M).inv ▷ B ≫ (G.map (adjE.counit.app _) ≫ adj'.counit.app G₀) ▷ B := by
    rw [Adjunction.comp_counit_app, hc, G.map_comp, Category.assoc, comp_whiskerRight]
  rw [← ((adjR.comp adj').homEquiv _ _).symm.injective.eq_iff,
    homEquiv_symm_tensorComparison_eq_pushTensorIso,
    ← Iso.inv_comp_eq, pushTensorIso_inv, hs, hr, Category.assoc, ← G.map_comp_assoc,
    reassoc_of% hβ, G.map_comp ((β_ E M).inv ▷ F.obj B), Category.assoc,
    ← reassoc_of% projectionMapRight_naturality_left adj (β_ E M).inv B, cancel_epi]

end Monoidal

section Qc

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-- **The canonical morphism of [GL26, Proposition 5.12]**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`) for any right adjoint
`H = 𝐑𝓗om(E, -)` of `E ⊗^L -` on `D_qc(Y)`, `E` being `f`-quasi-perfect: there is a unique family of
morphisms `c G A : H (f^×G) ⊗^L Lf^*A ⟶ H (f^×(G ⊗^L A))` adjoint to the counit of
`Rf_*(E ⊗^L -) ⊣ H (f^×(-))` tensored with `A`, by the projection formula (Stacks 08IN).  It is
natural in `G` and `A`, and it consists of isomorphisms. -/
theorem exists_tensorComparisonQc_of_isQuasiPerfect {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) (E : (Dqc Y).FullSubcategory)
    (hE : IsQuasiPerfect f E.obj)
    {H : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQc E ⊣ H) :
    ∃ c : ∀ G A : (Dqc X).FullSubcategory,
        (tensorQcRight ((pullQc f).obj A)).obj (H.obj ((Duality.upperTimes f hf).obj G)) ⟶
          H.obj ((Duality.upperTimes f hf).obj ((tensorQcRight A).obj G)),
      (∀ G A c', c' = c G A ↔
        smallEtaleProjectionFormulaMap B S hS f
            ((tensorQc E).obj (H.obj ((Duality.upperTimes f hf).obj G))).obj A.obj ≫
          (push f).map ((smallEtaleDerivedTensorAssociator Y E.obj
              (H.obj ((Duality.upperTimes f hf).obj G)).obj ((pull f).obj A.obj)).hom ≫
            ((tensorQc E).map c' ≫ adjE.counit.app _).hom) ≫
          ((Duality.upperTimesAdj f hf).counit.app _).hom =
        ((tensorQcRight A).map ((pushQc f hf.qc hf.qs).map (adjE.counit.app _) ≫
          (Duality.upperTimesAdj f hf).counit.app G)).hom) ∧
      (∀ {G G' : (Dqc X).FullSubcategory} (g : G ⟶ G') (A : (Dqc X).FullSubcategory),
        (tensorQcRight ((pullQc f).obj A)).map (H.map ((Duality.upperTimes f hf).map g)) ≫ c G' A =
          c G A ≫ H.map ((Duality.upperTimes f hf).map ((tensorQcRight A).map g))) ∧
      (∀ (G : (Dqc X).FullSubcategory) {A A' : (Dqc X).FullSubcategory} (a : A ⟶ A'),
        (tensorQc (H.obj ((Duality.upperTimes f hf).obj G))).map ((pullQc f).map a) ≫ c G A' =
          c G A ≫ H.map ((Duality.upperTimes f hf).map ((tensorQc G).map a))) ∧
      ∀ G A, IsIso (c G A) := by
  let _ := monoidalDqc X
  let _ := monoidalDqc Y
  let _ := symmetricDqc X
  let _ := symmetricDqc Y
  let _ := pullQcBraided f
  have hπ : ∀ (E : (Dqc Y).FullSubcategory) (K : (Dqc X).FullSubcategory),
      IsIso (projectionMapRight (pullQcPushQcAdj f hf.qc hf.qs) E K) :=
    isIso_projectionMapRight f hf.qc hf.qs
  let adjL : tensorLeft E ⊣ H := adjE
  let adjR : tensorRight E ⊣ H :=
    adjL.ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight E)
  let c (G A : (Dqc X).FullSubcategory) := tensorComparison (pullQcPushQcAdj f hf.qc hf.qs)
    (Duality.upperTimesAdj f hf) adjR G A
  refine ⟨c, fun G A c' ↦ ?_, fun g A ↦ tensorComparison_naturality_left _ _ adjR g A,
    fun G _ _ a ↦ tensorComparison_naturality _ _ adjR G a, fun G A ↦ ?_⟩
  · refine (eq_tensorComparison_iff (pullQcPushQcAdj f hf.qc hf.qs) (Duality.upperTimesAdj f hf)
    adjL G A
      c').trans ?_
    refine (Dqc X).ι.map_injective.eq_iff.symm.trans (Iff.of_eq (congrArg₂ Eq ?_ rfl))
    exact congrArg (· ≫ (push f).map ((smallEtaleDerivedTensorAssociator Y E.obj
        (H.obj ((Duality.upperTimes f hf).obj G)).obj ((pull f).obj A.obj)).hom ≫
          ((tensorQc E).map c' ≫ adjE.counit.app _).hom) ≫
            ((Duality.upperTimesAdj f hf).counit.app _).hom)
      (projectionMapRight_hom f hf.qc hf.qs
        ((tensorQc E).obj (H.obj ((Duality.upperTimes f hf).obj G))) A)
  · let aY := coheratorAdj Y hf.srcQc hf.srcQs
    have h := (isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect f hf.srcQc
      hf.srcQs hXqc hf.tgtQs aY (coheratorAdj X hXqc hf.tgtQs) E hE).1 G
    exact isIso_tensorComparison_of_rightAdjoint (pullQcPushQcAdj f hf.qc hf.qs)
      (Duality.upperTimesAdj f hf) adjR (tensorQcRightQcHomAdj aY E) G A
      (inferInstanceAs (IsIso ((tensorComparisonQcNatTrans f hf aY E G).app A)))

/-- **The canonical morphism `E ⟶ 𝐑𝓗om(𝐑𝓗om(E, A), A)`** of [GL26, Proposition 5.16] does not
depend, up to an isomorphism of its target, on the right adjoints that represent the internal
Homs. -/
theorem exists_qcReflexMapOfAdj_comp_eq {E A : (Dqc X).FullSubcategory}
    {H H₁ H' H₁' : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adj : tensorQcRight E ⊣ H)
    (adj₁ : tensorQcRight E ⊣ H₁) (adj' : tensorQcRight (H.obj A) ⊣ H')
    (adj₁' : tensorQcRight (H₁.obj A) ⊣ H₁') :
    ∃ e : H'.obj A ≅ H₁'.obj A,
      qcReflexMapOfAdj adj A adj' ≫ e.hom = qcReflexMapOfAdj adj₁ A adj₁' := by
  let r := adj.rightAdjointUniq adj₁
  let m := tensorQcRightMapIso (r.app A)
  let adj₂ := adj₁'.ofNatIsoLeft m.symm
  refine ⟨(adj'.rightAdjointUniq adj₂).app A, (adj₂.homEquiv _ _).symm.injective ?_⟩
  have hc : adj₂.counit.app A = m.hom.app _ ≫ adj₁'.counit.app A := by
    simp [adj₂, Adjunction.ofNatIsoLeft]
  have h₁ : (adj₂.homEquiv _ _).symm (qcReflexMapOfAdj adj A adj' ≫
      (adj'.rightAdjointUniq adj₂).hom.app A) = (braidQc E).hom.app _ ≫ adj.counit.app A := by
    rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
      Adjunction.rightAdjointUniq_hom_app_counit, ← Adjunction.homEquiv_counit]
    exact homEquiv_symm_qcReflexMapOfAdj _ _ _
  have h₂ : (adj₁'.homEquiv _ _).symm (qcReflexMapOfAdj adj₁ A adj₁') =
      (braidQc E).hom.app _ ≫ adj₁.counit.app A :=
    homEquiv_symm_qcReflexMapOfAdj _ _ _
  have h₃ : m.hom.app E ≫ (braidQc E).hom.app _ =
      (braidQc E).hom.app (H.obj A) ≫ (tensorQcRight E).map (r.hom.app A) :=
    (congrArg (· ≫ (braidQc E).hom.app _) (tensorQcRightMapIso_hom_app (r.app A) E)).trans
      ((braidQc E).hom.naturality (r.hom.app A))
  refine h₁.trans (Eq.symm ?_)
  rw [Adjunction.homEquiv_counit, hc, NatTrans.naturality_assoc, ← Adjunction.homEquiv_counit, h₂]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ adj₁.counit.app A) h₃)).trans
    ((Category.assoc _ _ _).trans (congrArg ((braidQc E).hom.app (H.obj A) ≫ ·)
      (adj.rightAdjointUniq_hom_app_counit adj₁ A)))

end Qc

end DCAG.RelativelyQuasiPerfect
