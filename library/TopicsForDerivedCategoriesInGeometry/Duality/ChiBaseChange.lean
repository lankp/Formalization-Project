/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.DualityPullbackComparisonBaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.BaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.Characterizations

/-!
# The base change map of `g^×` at a tensor product

Let `W = X ×_Z Y` be a cartesian square of algebraic spaces with `v : Y ⟶ Z` flat, and let
`Φ : Lu^*g^× ⟶ f^×Lv^*` be its base change map.  For `E` perfect, the map `Φ` at `E ⊗^L F` is
invertible, after any pullback, if and only if `Lf^*Lv^*E ⊗^L Φ_F` is.  This follows from the
compatibility of `χ(g, E, F) : Lg^*E ⊗^L g^×F ⟶ g^×(E ⊗^L F)` with `Φ` ([Nee23, Lemma 4.7]), since
`χ` is an isomorphism for `E` perfect.

## Main results

* `isIso_upperTimesBaseChange_app_tensor_iff`: this equivalence;
* `chiIsoOfPerf`: for `E` perfect, `χ(g, E, -)` as an isomorphism of functors.

## References

* [Nee23, Lemma 4.7, Proposition 6.8]
* [Stacks Project, Tags 0E5Q, 0E5R]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- For `E ∈ D_qc(Z)` perfect and a morphism `r : U ⟶ W`, the pullback along `r` of the base change
map `Φ` at `E ⊗^L F` is an isomorphism if and only if the pullback of `Lf^*Lv^*E ⊗^L Φ_F` is
([Nee23, Lemma 4.7]). -/
theorem isIso_upperTimesBaseChange_app_tensor_iff {U : AlgebraicSpaces B S hS} (r : U ⟶ W)
    (sq : IsPullback u f g v) (hg : IsQcqsHom g) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) (hv : IsFlat B S hS v.hom)
    (E F : (AlgebraicSpace.Dqc Z).FullSubcategory) (hE : AlgebraicSpace.Perf Z E.obj) :
    IsIso ((pullQc r).map ((upperTimesBaseChange sq hg hYqc hYqs hv).app
        (((tensorQcBi B S hS Z).obj E).obj F))) ↔
      IsIso ((pullQc r).map (((tensorQcBi B S hS W).obj
        ((pullQc f).obj ((pullQc v).obj E))).map
          ((upperTimesBaseChange sq hg hYqc hYqs hv).app F))) := by
  rw [upperTimesBaseChange_eq]
  exact isIso_map_quasicoherentDerivedRightAdjointBaseChangeMap_app_tensor_iff sq hg.srcQc hg.srcQs
    hg.tgtQs hYqc hYqs (torIndependent_of_isFlat g hv) (quasicoherentDerivedModulePullback r) E F hE

/-- For `E ∈ D_qc(Z)` perfect, `χ(g, E, -) : Lg^*E ⊗^L g^×(-) ≅ g^×(E ⊗^L -)`. -/
def chiIsoOfPerf {X Z : AlgebraicSpaces B S hS} (g : X ⟶ Z) (hg : IsQcqsHom g)
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) (hE : AlgebraicSpace.Perf Z E.obj) :
    upperTimes g hg ⋙ (tensorQcBi B S hS X).obj ((pullQc g).obj E) ≅
      (tensorQcBi B S hS Z).obj E ⋙ upperTimes g hg :=
  NatIso.ofComponents (fun F ↦ @asIso _ _ _ _ (chi g hg E F) (isIso_chi_of_perf g hg E F hE))
    fun {F F'} φ ↦ by
      have h := chi_naturality g hg (𝟙 E) φ
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
      exact h

end DCAG.Duality
