/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/ConstructingInvariantOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.Bootstrap.Groupoids.QuotientSheaf.OpenSaturation
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidOfEquivalenceRelation

/-!
# Constructing invariant opens in a groupoid scheme

For a groupoid scheme `(U, R, s, t, c)` the saturation `t(s⁻¹(W))` of a subset `W ⊆ U` is the
set of points of `U` equivalent to a point of `W` for the equivalence relation that the source
and target maps induce on points. It is therefore invariant. When `t` is an open map the
saturation of an open is open, and when in addition `s` is quasi-compact the saturation of a
quasi-compact open is quasi-compact; saturating the affine opens then covers `U` by invariant
quasi-compact opens.

## Main results

* `AlgebraicGeometry.GroupoidScheme.equivalence_sourceTargetRel`: the relation induced on the
  points of the object scheme by the source and target maps is an equivalence relation.

## Implementation notes

Part (1), that the saturation of an arbitrary subset is set-theoretically invariant, is
`AlgebraicGeometry.GroupoidScheme.isInvariantSet_target_image_source_preimage` of
`SchemeTheory.GroupoidSchemes.InvariantSubscheme.Basic`, and is used here as it
stands.

Invariance of a subset is `DCAG.Groupoids.IsInvariantSet`, the repository's form of Stacks
03BC part (1): every arrow whose source lies in the subset has its target there too. Because
the groupoid has inverses this single implication is equivalent to the equality
`s⁻¹(E) = t⁻¹(E)` of the source's phrasing, and
`AlgebraicGeometry.GroupoidScheme.source_preimage_eq_target_preimage` records that equality.

The source states parts (2) and (3) under the hypothesis that both `s` and `t` are open. Only
`t` being open is used — `s` enters part (3) only through its quasi-compactness — so the
hypothesis on `s` is dropped, which generalizes rather than weakens the statement. Likewise
part (3) uses only that `s` is quasi-compact, not that `t` is.

Openness of a map of schemes is taken as `IsOpenMap` on the underlying map of points, which is
the source's definition of an open morphism; no universal openness is assumed.

The covering in part (3) is indexed by the points of the object scheme, each point being sent
to the saturation of an affine open neighbourhood of it. The saturation of an affine open is in
general strictly larger than the affine open, so this is not a refinement of the affine cover.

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

/-- The relation induced on the points of the object scheme of a groupoid scheme by its target
and source maps is an equivalence relation: two points are related when some arrow has the
first as its target and the second as its source. -/
theorem equivalence_sourceTargetRel :
    Equivalence (Function.SourceTargetRel G.source.left.base G.target.left.base) := by
  simpa [groupoidPreRelation, DCAG.Groupoids.PreRelation.target,
    DCAG.Groupoids.PreRelation.source] using
    _root_.AlgebraicGeometry.PreRelation.equivalence_sourceTargetRel (groupoidPreRelation G)
      (groupoidPreRelation_isPreEquivalenceRelation G)

/-- An arrow is related to its own source and target. -/
theorem sourceTargetRel_target_source (r : G.arrows.left) :
    Function.SourceTargetRel G.source.left.base G.target.left.base
      (G.target.left.base r) (G.source.left.base r) :=
  ⟨r, rfl, rfl⟩

/-- Applying the points map of a composite of scheme morphisms that equals `h` is applying `h`. -/
private theorem base_comp_apply_eq_of_comp_eq {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (e : f ≫ g = h) (x : X) : g.base (f.base x) = h.base x := by
  rw [← e]
  rfl

/-- An invariant subset has equal source and target preimages in the arrow scheme: the
implication defining invariance may be reversed by passing to the inverse arrow. -/
theorem source_preimage_eq_target_preimage {E : Set G.objects.left}
    (hE : IsInvariantSet G E) :
    G.source.left.base ⁻¹' E = G.target.left.base ⁻¹' E := by
  have hinvTarget : ∀ r : G.arrows.left,
      G.target.left.base (G.inverse.left.base r) = G.source.left.base r := fun r =>
    base_comp_apply_eq_of_comp_eq (congrArg (·.left) G.target_inverse) r
  have hinvSource : ∀ r : G.arrows.left,
      G.source.left.base (G.inverse.left.base r) = G.target.left.base r := fun r =>
    base_comp_apply_eq_of_comp_eq (congrArg (·.left) G.source_inverse) r
  refine Set.Subset.antisymm (fun r hr => hE r hr) (fun r hr => ?_)
  have h := hE (G.inverse.left.base r) (show G.source.left.base (G.inverse.left.base r) ∈ E by
    rw [hinvSource r]; exact hr)
  change G.source.left.base r ∈ E
  rw [← hinvTarget r]
  exact h

/-- The complement of an invariant subset is invariant. -/
theorem isInvariantSet_compl {E : Set G.objects.left} (hE : IsInvariantSet G E) :
    IsInvariantSet G Eᶜ := by
  intro r hr hcontra
  exact hr (by
    have := (source_preimage_eq_target_preimage G hE).symm
    exact (Set.ext_iff.mp this r).mp hcontra)

/-- A point of the object scheme lies in the saturation of any subset containing it: the
identity arrow at that point has it as both source and target. -/
theorem subset_target_image_source_preimage (W : Set G.objects.left) :
    W ⊆ G.target.left.base '' (G.source.left.base ⁻¹' W) := by
  intro x hx
  refine ⟨G.identity.left.base x, ?_, ?_⟩
  · change G.source.left.base (G.identity.left.base x) ∈ W
    rw [base_comp_apply_eq_of_comp_eq (identity_left_comp_source_left G)]
    exact hx
  · exact base_comp_apply_eq_of_comp_eq (identity_left_comp_target_left G) x

end AlgebraicGeometry.GroupoidScheme

end
