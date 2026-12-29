/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/EquivalenceRelation/Slice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
import Preliminaries.Tags.EgaSgaAttribute

/-!
# An internal equivalence relation in a slice category, read on the underlying morphisms

A pre-relation `j : R ⟶ U ×_S U` of schemes over `S` is an internal equivalence relation as soon
as the pair of *underlying* morphisms `R.left ⟶ U.left` is one in the category of schemes. The
converse is immediate — `CategoryTheory.Over.forget` is faithful and preserves what is needed —
but this direction is the useful one: an equivalence relation is almost always built in the
ambient category, where the relation object is a coproduct or a disjoint union of graphs, and
then has to be read in the slice category, which is where
`DCAG.Groupoids.IsEtaleEquivalenceRelation` lives.

The statement allows the relation object to be presented through an isomorphism `R' ≅ R.left`,
because the ambient-category construction usually produces a coproduct taken in the ambient
category while `R.left` is the underlying object of a coproduct taken in the slice category, and
those two are isomorphic rather than equal.

## Main results

* `DCAG.Groupoids.equivalence_of_equivalenceRelation_hom`: an internal equivalence relation
  induces an equivalence relation on the `T`-valued points of its target, for every `T`.

## Implementation notes

The proof goes through the pointwise characterisation
`DCAG.Groupoids.isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation` (Stacks 043C,
parts (2)-(4)) rather than through the structure fields. Transporting the fields directly would
require a limiting pullback cone in the slice category, hence a construction of pullbacks there;
the pointwise route needs only that a morphism of the ambient category between objects of the
slice category which commutes with one of the two projections already lies over `S`, which is
`CategoryTheory.Over.w`.

## References

* [Stacks Project, Tag 043C](https://stacks.math.columbia.edu/tag/043C)
* [Stacks Project, Tag 022P](https://stacks.math.columbia.edu/tag/022P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Groupoids

open AlgebraicGeometry

/-- **An internal equivalence relation induces an equivalence relation on points.** For an
internal equivalence relation `p, q : R ⟶ U` and any object `T`, the relation on `T ⟶ U` which
holds of `x` and `y` when some `T ⟶ R` has images `x` and `y` is an equivalence relation. -/
theorem equivalence_of_equivalenceRelation_hom {C : Type*} [Category C] {R U : C}
    {p q : R ⟶ U} (e : EquivalenceRelation p q) (T : C) :
    Equivalence (fun x y : T ⟶ U => ∃ r : T ⟶ R, r ≫ p = x ∧ r ≫ q = y) := by
  constructor
  · intro x
    exact ⟨x ≫ e.r, by simp, by simp⟩
  · rintro x y ⟨r, hr₁, hr₂⟩
    exact ⟨r ≫ e.s, by rw [Category.assoc, e.symmetry₁, hr₂],
      by rw [Category.assoc, e.symmetry₂, hr₁]⟩
  · rintro x y z ⟨r, hr₁, hr₂⟩ ⟨r', hr₁', hr₂'⟩
    let l := PullbackCone.IsLimit.lift e.isLimit r r' (hr₂.trans hr₁'.symm)
    refine ⟨l ≫ e.t, ?_, ?_⟩
    · rw [Category.assoc, e.transitivity₁, ← Category.assoc,
        PullbackCone.IsLimit.lift_fst, hr₁]
    · rw [Category.assoc, e.transitivity₂, ← Category.assoc,
        PullbackCone.IsLimit.lift_snd, hr₂']

end DCAG.Groupoids

end
