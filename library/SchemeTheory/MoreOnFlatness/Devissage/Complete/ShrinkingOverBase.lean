/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/ShrinkingOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.BaseChangeAt
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.StandardShrinking

/-!
# Shrinking a complete dévissage over a standard open of the base

Restricting a complete dévissage at a point to a standard open neighbourhood of the image of
that point in the base gives a standard shrinking. At every stage the restricted closed
subscheme and smooth scheme are the corresponding base changes.

## Implementation notes

The open source is the inverse image of the chosen base open, so the restriction square is
cartesian and the stagewise base change of Stacks 05HK applies verbatim. A base change along
an open immersion whose range is a standard open *is* a standard restriction: the two
conditions on the free-module maps are the same equation, because the comparison morphism of
a standard restriction is the base-change morphism of its commuting square, and the open
subschemes cut out at each stage are the inverse images of the chosen basic open, hence
basic opens themselves.

## References

* [Stacks Project, Tag 05HM](https://stacks.math.columbia.edu/tag/05HM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The base of a complete dévissage is affine: every stage of the chain says so. -/
lemma isAffine_of_devissageChain {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {s : S}
    {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent} {ht : F.IsFiniteType}
    (C : DevissageChain s X f F hl hq ht) : IsAffine S := by
  cases C with
  | last stage _ => exact stage.oneStep.affine_S
  | more stage _ _ _ _ => exact stage.oneStep.affine_S

end AlgebraicGeometry

end
