/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/TwistedInverseImageRestrictionConjugate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.TwistedInverseImageRestriction

/-!
# The base change of the twisted inverse image to an open as a conjugate

In the cartesian square of an open immersion `j : V ⟶ Y` and `f : X ⟶ Y`, the transformation
`ξ : Rj'_* ∘ a' ⟶ a ∘ Rj_*` of [Stacks, Tag 0A9K] is the conjugate of the comparison
`Rf_* ⋙ j^* ⟶ (j')^* ⋙ Rf'_*` of [Stacks, Tag 08FE]. So one is invertible if and only if the other
is.

## Main definitions

* `DCAG.Duality.OpenImmersion.quasiCoherentDerivedRestrictBaseChangeSquare`: the comparison
  `Rf_* ⋙ j^* ⟶ (j')^* ⋙ Rf'_*`.

## Main results

* `DCAG.Duality.OpenImmersion.twistedInverseImagePushforwardBaseChange_eq_conjugateEquiv_restrict`:
  `ξ` is the conjugate of that comparison.
* `DCAG.Duality.OpenImmersion.isIso_twistedInverseImagePushforwardBaseChange_iff_restrict`: the
  equivalence of the two invertibilities.

## References

* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
* [Stacks Project, Tag 0A9K](https://stacks.math.columbia.edu/tag/0A9K)
-/

-- The locally small model of `D(𝒪_X)`, not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace DCAG.Duality.OpenImmersion

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j'] [IsOpenImmersion j]
  (hpushj' : ∀ (K : quasiCoherentDerivedCategory U) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DCAG.Duality.derivedPushforward j').obj K.obj)).IsQuasicoherent)
  (hpushf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((DCAG.Duality.derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (hpushf' : ∀ (K : quasiCoherentDerivedCategory U) (i : ℤ),
    ((DerivedCategory.homologyFunctor V.Modules i).obj
      ((DCAG.Duality.derivedPushforward f').obj K.obj)).IsQuasicoherent)
  (hpushj : ∀ (K : quasiCoherentDerivedCategory V) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((DCAG.Duality.derivedPushforward j).obj K.obj)).IsQuasicoherent)
  (hresj : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor V.Modules i).obj
      ((derivedRestrict j).obj K.obj)).IsQuasicoherent)
  (hresj' : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor U.Modules i).obj
      ((derivedRestrict j').obj K.obj)).IsQuasicoherent)

/-- The comparison `(Rf_* K)|_V ⟶ Rf'_* (K|_U)` of [Stacks, Tag 08FE] on the quasi-coherent derived
categories: the mate of `Rj'_* ⋙ Rf_* ≅ Rf'_* ⋙ Rj_*` across the adjunctions `(j')^* ⊣ Rj'_*` and
`j^* ⊣ Rj_*`. -/
def quasiCoherentDerivedRestrictBaseChangeSquare (w : j' ≫ f = f' ≫ j) :
    DCAG.Duality.quasiCoherentDerivedPushforward f hpushf ⋙ quasiCoherentDerivedRestrict j hresj ⟶
      quasiCoherentDerivedRestrict j' hresj' ⋙
        DCAG.Duality.quasiCoherentDerivedPushforward f' hpushf' :=
  (mateEquiv (quasiCoherentDerivedRestrictAdjunction j' hresj' hpushj')
      (quasiCoherentDerivedRestrictAdjunction j hresj hpushj)).symm
    (TwoSquare.mk _ _ _ _ (DCAG.Duality.quasiCoherentDerivedPushforwardSquareIso j' f' f j
      hpushj' hpushf hpushf' hpushj w).hom)

/-- The mate of `quasiCoherentDerivedRestrictBaseChangeSquare` is the isomorphism
`Rj'_* ⋙ Rf_* ≅ Rf'_* ⋙ Rj_*`. -/
theorem mateEquiv_quasiCoherentDerivedRestrictBaseChangeSquare (w : j' ≫ f = f' ≫ j) :
    mateEquiv (quasiCoherentDerivedRestrictAdjunction j' hresj' hpushj')
        (quasiCoherentDerivedRestrictAdjunction j hresj hpushj)
        (TwoSquare.mk _ _ _ _ (quasiCoherentDerivedRestrictBaseChangeSquare j' f' f j hpushj'
          hpushf hpushf' hpushj hresj hresj' w)) =
      TwoSquare.mk _ _ _ _ (DCAG.Duality.quasiCoherentDerivedPushforwardSquareIso j' f' f j
        hpushj' hpushf hpushf' hpushj w).hom :=
  Equiv.apply_symm_apply _ _

section Conjugate

variable [(DCAG.Duality.quasiCoherentDerivedPushforward f hpushf).IsLeftAdjoint]
  [(DCAG.Duality.quasiCoherentDerivedPushforward f' hpushf').IsLeftAdjoint]

/-- The transformation `ξ : Rj'_* ∘ a' ⟶ a ∘ Rj_*` is the conjugate of
`quasiCoherentDerivedRestrictBaseChangeSquare`, for the composite adjunctions
`(j')^* ⋙ Rf'_* ⊣ a' ⋙ Rj'_*` and `Rf_* ⋙ j^* ⊣ Rj_* ⋙ a`. -/
theorem twistedInverseImagePushforwardBaseChange_eq_conjugateEquiv_restrict
    (sq : IsPullback j' f' f j) :
    DCAG.Duality.twistedInverseImagePushforwardBaseChange j' f' f j hpushj' hpushf hpushf'
        hpushj sq =
      conjugateEquiv
        ((quasiCoherentDerivedRestrictAdjunction j' hresj' hpushj').comp
          (DCAG.Duality.twistedInverseImageAdjunction f' hpushf'))
        ((DCAG.Duality.twistedInverseImageAdjunction f hpushf).comp
          (quasiCoherentDerivedRestrictAdjunction j hresj hpushj))
        (quasiCoherentDerivedRestrictBaseChangeSquare j' f' f j hpushj' hpushf hpushf' hpushj
          hresj hresj' sq.w) := by
  have h := iterated_mateEquiv_conjugateEquiv
    (quasiCoherentDerivedRestrictAdjunction j' hresj' hpushj')
    (quasiCoherentDerivedRestrictAdjunction j hresj hpushj)
    (DCAG.Duality.twistedInverseImageAdjunction f hpushf)
    (DCAG.Duality.twistedInverseImageAdjunction f' hpushf')
    (TwoSquare.mk _ _ _ _ (quasiCoherentDerivedRestrictBaseChangeSquare j' f' f j hpushj' hpushf
      hpushf' hpushj hresj hresj' sq.w))
  rw [mateEquiv_quasiCoherentDerivedRestrictBaseChangeSquare] at h
  exact h

/-- The transformation `ξ : Rj'_* ∘ a' ⟶ a ∘ Rj_*` is invertible if and only if
`quasiCoherentDerivedRestrictBaseChangeSquare` is. -/
theorem isIso_twistedInverseImagePushforwardBaseChange_iff_restrict (sq : IsPullback j' f' f j) :
    IsIso (DCAG.Duality.twistedInverseImagePushforwardBaseChange j' f' f j hpushj' hpushf
        hpushf' hpushj sq) ↔
      IsIso (quasiCoherentDerivedRestrictBaseChangeSquare j' f' f j hpushj' hpushf hpushf' hpushj
        hresj hresj' sq.w) := by
  rw [twistedInverseImagePushforwardBaseChange_eq_conjugateEquiv_restrict j' f' f j hpushj' hpushf
    hpushf' hpushj hresj hresj' sq]
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  exact conjugateEquiv_of_iso
    ((quasiCoherentDerivedRestrictAdjunction j' hresj' hpushj').comp
      (DCAG.Duality.twistedInverseImageAdjunction f' hpushf'))
    ((DCAG.Duality.twistedInverseImageAdjunction f hpushf).comp
      (quasiCoherentDerivedRestrictAdjunction j hresj hpushj)) _

end Conjugate

end DCAG.Duality.OpenImmersion

end
