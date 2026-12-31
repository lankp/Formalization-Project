/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSiteFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSite

/-!
# The inverse image on a larger big fppf site is fully faithful

## Main results

* `AlgebraicGeometry.inclusionOver_full_and_faithful_sheafPullback`

## References

* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU)
* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- The inverse image of sheaves of sets along the inclusion of a big fppf site of `S` into a larger
one is fully faithful.  See [Stacks, Tag 00XU]. -/
theorem inclusionOver_full_and_faithful_sheafPullback :
    ((inclusionOver h S hS).sheafPullback (Type u) (overTopology .fppf B S hS)
      (overTopology .fppf B' S (largerContains h hS))).Full ∧
    ((inclusionOver h S hS).sheafPullback (Type u) (overTopology .fppf B S hS)
      (overTopology .fppf B' S (largerContains h hS))).Faithful := by
  let i := inclusionOver h S hS
  have : i.IsCocontinuous (overTopology .fppf B S hS)
      (overTopology .fppf B' S (largerContains h hS)) :=
    inclusionOver_isCocontinuous (τ := .fppf) B B' h S hS
  have : i.Full := inclusionOver_full h S hS
  have : i.Faithful := inclusionOver_faithful h S hS
  have : ∀ F : (Over (base (τ := .fppf) B S hS))ᵒᵖ ⥤ Type u,
      i.op.HasPointwiseRightKanExtension F := fun F Y ↦
    have : HasLimitsOfShape (StructuredArrow Y i.op) (Type u) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    inferInstanceAs (HasLimit (StructuredArrow.proj Y i.op ⋙ F))
  exact Functor.full_and_faithful_sheafPullback i (Type u) _ _

end AlgebraicGeometry
