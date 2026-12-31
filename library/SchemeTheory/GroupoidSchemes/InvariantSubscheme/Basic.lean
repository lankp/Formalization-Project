/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/InvariantSubscheme/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.MonoSubgroupoid
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidOfEquivalenceRelation
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations

/-!
# Invariant subsets and invariant opens of a groupoid scheme

A subset of the objects of a groupoid scheme is *invariant* when every arrow whose source lies
in it has its target there too, and an open is invariant when its underlying set is.  The
*saturation* of a subset is the image under the target map of its inverse image under the source
map; it is always invariant, because the relation on points cut out by the source and target
maps of a groupoid scheme is an equivalence relation.  If the target map is open, the saturation
of an open is open, so saturating an affine open neighborhood of a point produces an invariant
open neighborhood; it is quasi-compact as soon as the source map is.

## Main definitions

* `DCAG.Groupoids.IsInvariantSet`: set-theoretic invariance under the arrows of a groupoid
  scheme.
* `DCAG.Groupoids.IsInvariantOpen`: invariance of an open subscheme of the object scheme.

## Main results

* `AlgebraicGeometry.GroupoidScheme.isInvariantSet_target_image_source_preimage`: the
  saturation of any subset is invariant.

## References

* [Stacks Project, Tag 03BC](https://stacks.math.columbia.edu/tag/03BC)
* [Stacks Project, Tag 03LO](https://stacks.math.columbia.edu/tag/03LO)
-/

@[expose] public section

open CategoryTheory

universe u

namespace DCAG.Groupoids

/-- **Stacks Project, Tag 03BC, part (1).**  A subset of the objects of a groupoid scheme is
invariant if every arrow starting in it also ends in it. -/
@[stacks 03BC "part (1): set-theoretic invariance"]
abbrev IsInvariantSet {S : AlgebraicGeometry.Scheme.{u}} (G : GroupoidScheme S)
    (W : Set G.objects.left) : Prop :=
  ∀ r : G.arrows.left, G.source.left.base r ∈ W → G.target.left.base r ∈ W

/-- **Stacks Project, Tag 03BC, part (2).**  An open subscheme of the objects of a groupoid
scheme is invariant if its underlying set is. -/
@[stacks 03BC "part (2): invariant opens"]
abbrev IsInvariantOpen {S : AlgebraicGeometry.Scheme.{u}} (G : GroupoidScheme S)
    (W : G.objects.left.Opens) : Prop :=
  IsInvariantSet G W.1

end DCAG.Groupoids

namespace AlgebraicGeometry.GroupoidScheme

open DCAG.Groupoids

variable {S : Scheme.{u}} (G : GroupoidScheme S)

/-- The source of the inverse of an arrow is the target of that arrow. -/
theorem source_inverse_apply (r : G.arrows.left) :
    G.source.left.base (G.inverse.left.base r) = G.target.left.base r := by
  rw [← G.source_inverse, Over.comp_left, Scheme.Hom.comp_apply]

/-- The target of the inverse of an arrow is the source of that arrow. -/
theorem target_inverse_apply (r : G.arrows.left) :
    G.target.left.base (G.inverse.left.base r) = G.source.left.base r := by
  rw [← G.target_inverse, Over.comp_left, Scheme.Hom.comp_apply]

/-- Being the target and the source of one arrow is an equivalence relation on the points of the
object scheme. -/
theorem equivalence_sourceTargetRel :
    Equivalence (Function.SourceTargetRel G.source.left.base G.target.left.base) := by
  simpa [groupoidPreRelation, DCAG.Groupoids.PreRelation.target,
    DCAG.Groupoids.PreRelation.source] using
    PreRelation.equivalence_sourceTargetRel (groupoidPreRelation G)
      (groupoidPreRelation_isPreEquivalenceRelation G)

/-- **Stacks Project, Tag 03LO (1).** The saturation of any subset by the arrows of a groupoid
scheme is invariant. -/
@[stacks 03LO "part (1): set-theoretic invariance"]
theorem isInvariantSet_target_image_source_preimage (W : Set G.objects.left) :
    IsInvariantSet G (G.target.left.base '' (G.source.left.base ⁻¹' W)) := by
  rintro r ⟨a, haW, has⟩
  obtain ⟨b, hbt, hbs⟩ := (equivalence_sourceTargetRel G).trans ⟨r, rfl, rfl⟩ ⟨a, has, rfl⟩
  exact ⟨b, Set.mem_preimage.2 (hbs ▸ haW), hbt⟩

end AlgebraicGeometry.GroupoidScheme

end
