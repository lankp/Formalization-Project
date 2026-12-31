/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.Duality.Defs
public import TriangulatedCategories.WeakApproximability.Transport

/-!
# The recollement of `D_qc(X)` along a quasi-compact open immersion

For a quasi-compact open immersion `j : U ⟶ X` into a quasi-compact quasi-separated algebraic
space, `Lj^* ⊣ Rj_* ⊣ j^×` and the inclusion of `D_{qc,Z}(X)`, `Z = |X| ∖ |U|`, are part of a
recollement of `D_qc(X)`.

## Main results

* `DCAG.WeakApproximability.Recollement.exists_of_isEquivalence`: a recollement transports
  along triangulated equivalences of its first two categories.
* `DCAG.Duality.exists_recollement_dqc_of_isOpenImmersion`: the recollement of
  `D_qc(X)`, with `j^×` the right adjoint of `Rj_*`.

## References

* [GL26, Lemma A.4]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.WeakApproximability.Recollement

universe vZ uZ vD uD vU uU vZ' uZ' vD' uD'

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU} {DZ' : Type uZ'} {D' : Type uD'}
  [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU] [Category.{vZ'} DZ'] [Category.{vD'} D']
  [Preadditive DZ] [Preadditive D] [Preadditive DU] [Preadditive DZ'] [Preadditive D']
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU] [HasZeroObject DZ'] [HasZeroObject D']
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ] [HasShift DZ' ℤ] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor DZ n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor DU n).Additive] [∀ n : ℤ, (shiftFunctor DZ' n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated DZ] [Pretriangulated D]
  [Pretriangulated DU] [Pretriangulated DZ'] [Pretriangulated D']
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU] [CategoryTheory.IsTriangulated DZ']
  [CategoryTheory.IsTriangulated D']

/-- **Transport of a recollement** `D_Z → D → D_U` along triangulated equivalences
`F : D_Z ⥤ D_Z'` and `G : D ⥤ D'`: there is a recollement `D_Z' → D' → D_U` whose `i_*`, `i^*` and
`j_!` correspond to those of the given one. -/
theorem exists_of_isEquivalence (R : Recollement DZ D DU) (F : DZ ⥤ DZ') (G : D ⥤ D')
    [F.IsEquivalence] [G.IsEquivalence] [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated]
    [G.IsTriangulated] :
    ∃ R' : Recollement DZ' D' DU, Nonempty (R'.iLower ≅ F.inv ⋙ R.iLower ⋙ G) ∧
      Nonempty (R'.iStar ≅ G.inv ⋙ R.iStar ⋙ F) ∧ Nonempty (R'.jShriek ≅ R.jShriek ⋙ G) := by
  let eF := F.asEquivalence
  let eG := G.asEquivalence
  let e₀ : DU ≌ DU := CategoryTheory.Equivalence.refl
  let : eF.functor.CommShift ℤ := (inferInstance : F.CommShift ℤ)
  let : eG.functor.CommShift ℤ := (inferInstance : G.CommShift ℤ)
  let : e₀.functor.CommShift ℤ := (inferInstance : (𝟭 DU).CommShift ℤ)
  have : eF.functor.IsTriangulated := (inferInstance : F.IsTriangulated)
  have : eG.functor.IsTriangulated := (inferInstance : G.IsTriangulated)
  have : e₀.functor.IsTriangulated := (inferInstance : (𝟭 DU).IsTriangulated)
  let := eF.commShiftInverse ℤ
  let := eG.commShiftInverse ℤ
  let := e₀.commShiftInverse ℤ
  have := eF.commShift_of_functor ℤ
  have := eG.commShift_of_functor ℤ
  have := e₀.commShift_of_functor ℤ
  have : eF.inverse.IsTriangulated := eF.toAdjunction.isTriangulated_rightAdjoint
  have : eG.inverse.IsTriangulated := eG.toAdjunction.isTriangulated_rightAdjoint
  have : e₀.inverse.IsTriangulated := e₀.toAdjunction.isTriangulated_rightAdjoint
  exact ⟨Recollement.transport eF eG e₀ R, ⟨eqToIso (R.transport_iLower eF eG e₀)⟩,
    ⟨eqToIso (R.transport_iStar eF eG e₀)⟩, ⟨eqToIso (R.transport_jShriek eF eG e₀)⟩⟩

end DCAG.WeakApproximability.Recollement

namespace DCAG.Duality

open _root_.AlgebraicGeometry AlgebraicGeometry.Space DCAG.AlgebraicSpace
  DCAG.WeakApproximability

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The inclusion of `D_{qc,|X|}(X)` in `D_qc(X)` is an equivalence. -/
theorem isEquivalence_ι_supportedOn_univ (X : AlgebraicSpaces B S hS) :
    (quasicoherentDerivedSupportedOn X (Set.univ : Set (Pts X))).ι.IsEquivalence :=
  { essSurj := ⟨fun E ↦ ⟨⟨E, fun _ ↦ Set.subset_univ _⟩, ⟨Iso.refl _⟩⟩⟩ }

/-- **Lemma A.4** (`lem:spacey_recollement`), the first recollement: for a quasi-compact open
immersion `j : U ⟶ X` into a quasi-compact quasi-separated algebraic space and `Z = |X| ∖ |U|`,
there is a recollement of `D_qc(X)` with `Rj_*`, its left adjoint `Lj^*`, its right adjoint `j^×`,
and the inclusion of `D_{qc,Z}(X)`. -/
theorem exists_recollement_dqc_of_isOpenImmersion {U X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (hjq : IsQcqsHom j) :
    ∃ R : Recollement (Space.QuasicoherentDerivedCategory.{u, u} B S hS U.1 U.2)
        (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
        (quasicoherentDerivedSupportedOn X (Set.range (ptsMap j))ᶜ).FullSubcategory,
      Nonempty (R.iLower ⋙ (Dqc X).ι ≅ (Dqc U).ι ⋙ push j) ∧
        Nonempty (R.iStar ⋙ (Dqc U).ι ≅ (Dqc X).ι ⋙ pull j) ∧
        Nonempty (R.iShriek ≅ upperTimes j hjq) ∧
        Nonempty (R.jShriek ⋙ (Dqc X).ι ≅
          (quasicoherentDerivedSupportedOn X _).ι ⋙ (Dqc X).ι) := by
  have h := WeakApproximability.exists_recollement_dqcZ_of_isOpenImmersion hXqc hXqs j hj hjqc
    Set.univ
    isClosed_univ (by rw [Set.compl_univ]; exact isCompact_empty)
  rw [Set.univ_inter] at h
  obtain ⟨R, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := h
  let ιU := (quasicoherentDerivedSupportedOn U (ptsMap j ⁻¹' Set.univ)).ι
  let ιX := (quasicoherentDerivedSupportedOn X (Set.univ : Set (Pts X))).ι
  have : ιU.IsEquivalence := isEquivalence_ι_supportedOn_univ U
  have : ιX.IsEquivalence := isEquivalence_ι_supportedOn_univ X
  let : ιU.CommShift ℤ := inferInstance
  let : ιX.CommShift ℤ := inferInstance
  have : ιU.IsTriangulated := inferInstance
  have : ιX.IsTriangulated := inferInstance
  have h := Recollement.exists_of_isEquivalence (F := ιU) (G := ιX) (R := R)
  obtain ⟨R', ⟨f₁⟩, ⟨f₂⟩, ⟨f₃⟩⟩ := h
  let f : R'.iLower ⋙ (Dqc X).ι ≅ (Dqc U).ι ⋙ push j :=
    Functor.isoWhiskerRight f₁ (Dqc X).ι ≪≫ Functor.isoWhiskerLeft ιU.inv e₁ ≪≫
      (Functor.isoWhiskerRight ιU.asEquivalence.counitIso ((Dqc U).ι ⋙ push j) :)
  let g : pushQc j hjq.qc hjq.qs ≅ R'.iLower :=
    ((Dqc X).fullyFaithfulι.whiskeringRight _).preimageIso ((Dqc X).liftCompιIso _ _ ≪≫ f.symm)
  exact ⟨R', ⟨f⟩, ⟨Functor.isoWhiskerRight f₂ (Dqc U).ι ≪≫ Functor.isoWhiskerLeft ιX.inv e₂ ≪≫
      (Functor.isoWhiskerRight ιX.asEquivalence.counitIso ((Dqc X).ι ⋙ pull j) :)⟩,
    ⟨R'.iLowerAdj.rightAdjointUniq ((upperTimesAdj j hjq).ofNatIsoLeft g)⟩,
    ⟨Functor.isoWhiskerRight f₃ (Dqc X).ι ≪≫ e₃⟩⟩

end DCAG.Duality
