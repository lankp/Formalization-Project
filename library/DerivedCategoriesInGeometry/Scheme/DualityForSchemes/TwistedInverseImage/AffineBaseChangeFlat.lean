/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/AffineBaseChangeFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonFlat
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.AffineBaseChange

/-!
# Affine base change of the twisted inverse image of a proper flat morphism

For a cartesian square of schemes with `g : Y' ⟶ Y` a morphism of affine schemes, `f : X ⟶ Y`
proper, flat and of finite presentation and `f`, `g` Tor independent, the base change map
`L(g')^*a(K) ⟶ a'(Lg^*K)` ([Stacks, Tag 0AA6]) is invertible for every `K ∈ D_QCoh(𝒪_Y)`
([Stacks, Tag 0AA8], part (1)).

## Main results

* `DCAG.Duality.isIso_twistedInverseImageBaseChangeMap_app_of_flat`: the base change map is
  invertible.

## References

* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
* [Stacks Project, Tag 0AA8](https://stacks.math.columbia.edu/tag/0AA8)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace DCAG.Duality

variable {X' X Y' Y : Scheme.{u}} [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace X]
  [QuasiSeparatedSpace X] [CompactSpace Y'] [QuasiSeparatedSpace Y'] [CompactSpace Y]
  [QuasiSeparatedSpace Y] {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- **Affine base change of a proper flat morphism** ([Stacks, Tag 0AA8], part (1)). For a cartesian
square with `g : Y' ⟶ Y` a morphism of affine schemes, `f : X ⟶ Y` proper, flat and of finite
presentation and `f`, `g` Tor independent, the base change map `L(g')^*a(K) ⟶ a'(Lg^*K)`
([Stacks, Tag 0AA6]) is invertible for every `K ∈ D_QCoh(𝒪_Y)`. -/
@[stacks 0AA8 "part (1)"]
theorem isIso_twistedInverseImageBaseChangeMap_app_of_flat (sq : IsPullback g' f' f g)
    [IsAffine Y] [IsAffine Y'] [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hTor : TorIndependent f g) (K : quasiCoherentDerivedCategory Y) :
    haveI := isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent sq hTor
    IsIso ((twistedInverseImageBaseChangeMap g' f' f g
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
      sq).app K) := by
  refine isIso_twistedInverseImageBaseChangeMap_app_of_isIso_compareWithPullbackTensor sq
    hTor K ?_
  rw [compareWithPullbackTensor_eq_comparisonMap f _ _ (fun _ _ ↦ rfl)]
  have := isIso_comparisonMap_of_isAffine_of_flat f
    ((quasiCoherentDerivedPushforward g (isQuasicoherent_homology_derivedPushforward_of_qcqs g)).obj
      (𝟙_ (quasiCoherentDerivedCategory Y'))) K
  infer_instance

end DCAG.Duality
