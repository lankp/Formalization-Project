/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/ConstructingInvariantOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.InvariantSubscheme.Basic

/-!
# Constructing invariant opens in a groupoid scheme

For a groupoid scheme `(U, R, s, t, c)` the saturation `t(s⁻¹(W))` of a subset `W ⊆ U` is the
set of points of `U` equivalent to a point of `W` for the equivalence relation that the source
and target maps induce on points.

## Main results

* `AlgebraicGeometry.GroupoidScheme.isInvariantSet_compl`: the complement of an invariant set is
  invariant.
* `AlgebraicGeometry.GroupoidScheme.subset_target_image_source_preimage`: a set lies in its
  saturation.

## References

* [Stacks Project, Tag 03LO](https://stacks.math.columbia.edu/tag/03LO)
* [Stacks Project, Tag 03BC](https://stacks.math.columbia.edu/tag/03BC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Groupoids

universe u

namespace AlgebraicGeometry.GroupoidScheme

variable {S : Scheme.{u}} (G : DCAG.Groupoids.GroupoidScheme S)

/-- An arrow is related to its own source and target. -/
theorem sourceTargetRel_target_source (r : G.arrows.left) :
    Function.SourceTargetRel G.source.left.base G.target.left.base
      (G.target.left.base r) (G.source.left.base r) :=
  ⟨r, rfl, rfl⟩

/-- An invariant subset has equal source and target preimages in the arrow scheme. -/
theorem source_preimage_eq_target_preimage {E : Set G.objects.left}
    (hE : IsInvariantSet G E) :
    G.source.left.base ⁻¹' E = G.target.left.base ⁻¹' E :=
  Set.Subset.antisymm hE fun r hr ↦
    (congrArg (· ∈ E) (target_inverse_apply G r)).mp
      (hE (G.inverse.left.base r) ((congrArg (· ∈ E) (source_inverse_apply G r)).mpr hr))

/-- The complement of an invariant subset is invariant. -/
theorem isInvariantSet_compl {E : Set G.objects.left} (hE : IsInvariantSet G E) :
    IsInvariantSet G Eᶜ :=
  fun r hr hr' ↦ hr ((Set.ext_iff.1 (source_preimage_eq_target_preimage G hE) r).2 hr')

/-- A subset is contained in its saturation. -/
theorem subset_target_image_source_preimage (W : Set G.objects.left) :
    W ⊆ G.target.left.base '' (G.source.left.base ⁻¹' W) := by
  have hs (x : G.objects.left) : G.source.left.base (G.identity.left.base x) = x :=
    congrArg (fun q : G.objects.left ⟶ G.objects.left ↦ q x) (identity_left_comp_source_left G)
  have ht (x : G.objects.left) : G.target.left.base (G.identity.left.base x) = x :=
    congrArg (fun q : G.objects.left ⟶ G.objects.left ↦ q x) (identity_left_comp_target_left G)
  exact fun x hx ↦ ⟨G.identity.left.base x, (congrArg (· ∈ W) (hs x)).mpr hx, ht x⟩

end AlgebraicGeometry.GroupoidScheme

end
