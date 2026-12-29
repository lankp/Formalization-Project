/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/WeilCohomology/ChernClasses/Situation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic

/-!
# The standing situation for Chern classes in a Weil cohomology theory

Section 45.12 of the Stacks Project fixes a category `𝒞` of schemes, a contravariant functor `A`
from `𝒞` to graded algebras, and an additive first Chern class `c₁^A : Pic(X) ⟶ A¹(X)`, subject
to five conditions; every statement of the section is read in that situation. This file writes the
situation down.

The two pieces of data are `DCAG.WeilCohomology.BundleDatum`, the projective bundle `𝐏(ℰ)` of a
finite locally free module with its projection and its tautological sequence, and
`DCAG.WeilCohomology.ChernSetup`, the graded invariant together with the conditions.

## Which clauses of the source are transcribed

The source's standing situation has three clauses on `𝒞` and five conditions on `A`. Transcribed
here are clause (3)(a) — the projection `𝐏(ℰ) ⟶ X` is a morphism of `𝒞` — as the `bundle` and
`proj` fields, condition (1) — `c₁^A(ℒ)` is central — as `c₁_central`, and condition (4) — the
projective bundle formula — as `bijective_bundleFormula`, together with the graded ring structure
of `A(X)` and the functoriality of `f^*`.

Not transcribed are clause (1) (objects are quasi-compact and quasi-separated), clause (2) and
condition (2) (open and closed subobjects, and the splitting `A(U ⨿ V) = A(U) × A(V)` they index),
clauses (3)(b) and (3)(c) (functoriality of `𝐏` and the closed immersion `𝐏(𝓕) ⟶ 𝐏(ℰ)`), condition
(3) (`f^*c₁^A(ℒ) = c₁^A(f^*ℒ)`) and condition (5) (the vanishing on an effective Cartier divisor).
Omitting a condition only makes the results below more general; what it costs is recorded with
each of them. Concretely, condition (2) is what the source uses to reduce an arbitrary finite
locally free module to one of constant rank, so results that the source states for an arbitrary
module are stated here for one of constant rank.

## Implementation notes

The tautological sequence is a **field** of `BundleDatum` rather than a construction. The reason
is that `𝒪_{𝐏(ℰ)}(1)` has no name in this repository: Tag 01NR's twist datum
`DCAG.AlgebraicGeometry.RelativeProjTwists.TwistData` is stated but has no inhabitant, so the
relative twists of a projective bundle do not exist as terms, and neither does the surjection
`p^*ℰ ⟶ 𝒪_{𝐏(ℰ)}(1)` or the local freeness of its kernel. The projective bundle itself does
exist — `DCAG.RelativeProj.projectiveBundleToBase`, which carries Tag 01OB — but without the
twist it cannot be given a `BundleDatum`. The source presupposes all of this; so the situation
carries it, and a reader must supply it to use the results.

Flatness of the projection is likewise a field. It is not decoration: extending a filtration of
the tautological kernel to one of `p^*ℰ` requires the tautological sequence to stay exact after a
further pullback, which is exactness of flat pullback, Tag 02N4.

The category `𝒞` is presented as a functor `S : 𝒞 ⥤ Scheme` rather than as a subcategory of
schemes, which is how the source's "category of schemes" is read: the objects of `𝒞` are indexed
by `𝒞` and their schemes by `S`, and a morphism of `𝒞` has an underlying morphism of schemes.

The grading of `A(X)` is recorded by the family of additive subgroups `grade X i` together with
`one_mem` and `mul_mem`; the source's further assertion that `A(X)` is the internal direct sum of
them is not needed below and is not required. `A(X)` is a ring and not an algebra over a
commutative ring, which is the source's "unital, associative, not necessarily commutative
`𝐙`-algebra".

Invertibility is `AlgebraicGeometry.SheafOfModules.IsInvertible`, the class carrying Tag 01CS in
which short exact sequences of module sheaves are stated; `DCAG.SheafOfModules.IsInvertible` is
the class the Picard group of Tag 01CX is built from, and the two are exchanged by
`DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible`, which is what
`BundleDatum.twistClass` does.

## References

* [Stacks Project, Tag 0FI4](https://stacks.math.columbia.edu/tag/0FI4)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v v₁ w

namespace DCAG.WeilCohomology

/-! ### The Picard class of an invertible module -/

/-- **The class in `Pic(X)` of an invertible `𝒪_X`-module**, at the spelling of invertibility in
which short exact sequences of module sheaves are stated. Both classes carry Tag 01CS; the
Picard group of Tag 01CX is built from the other one, and this is where the two are exchanged. -/
def picardClassOf (X : Scheme.{u}) (L : X.Modules)
    (hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L) :
    X.picardGroup :=
  X.picardClass L
    ((DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      X.presheaf X.ringCatIsSheaf L).mpr hL)

end DCAG.WeilCohomology

end
