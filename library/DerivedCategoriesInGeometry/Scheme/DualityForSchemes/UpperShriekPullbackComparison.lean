/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekPullbackComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import SchemeTheory.Descent.FlatBaseChange

/-!
# Upper shriek on morphisms

For a morphism `f` of schemes separated and of finite type over `S`, with compactification `f = f̄
∘ j`, the functor `f^!` is `Lj^* ∘ f̄^×`.

## Main results

* `DCAG.Duality.upperShriek_map`: the value of `f^!` on a morphism.
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Duality.DerivedPushforward

universe u

namespace DCAG.Duality

variable {S : Scheme.{u}} {X Y : AlgebraicGeometry.FTS S} (f : X ⟶ Y)
  (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left))

variable [CompactSpace S] [QuasiSeparatedSpace S]

/-- The functor `f^!` maps a morphism `h` to `Lj^*(f̄^×(h))`. -/
theorem upperShriek_map {K K' : quasiCoherentDerivedCategory Y.left} (h : K ⟶ K') :
    (schemeShriek f j).map h =
      (quasiCoherentDerivedPullback' j.immersion).map
        ((twistedInverseImage j.toBase
          (isQuasicoherent_homology_derivedPushforward_of_qcqs j.toBase)).map h) :=
  rfl

end DCAG.Duality
