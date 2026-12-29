/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/RelativelyPure/FinitePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.Divisors.AssociatedPoints.RelativeWeakAssassin
public import SchemeTheory.Divisors.RelativeWeakAssassin.FinitePushforward
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MoreOnFlatness.RelativelyPure.BaseChange

/-!
# Purity along a fibre under a closed immersion

Let `i : Z ⟶ X` be a closed immersion, let `f : X ⟶ S` be of finite type and let `ℱ` be a
finite type quasi-coherent module on `Z`. Purity of `ℱ` along the fibre of `i ≫ f` over a point
of `S` is the same as purity of its direct image `i_*ℱ` along the fibre of `f` over that point,
and likewise for universal purity.

The mechanism is that base change carries the closed immersion `i` to a closed immersion between
the two base-changed total spaces, that the relative assassin of a finite direct image is the
image of the relative assassin upstairs, and that a closed embedding over the base neither
creates nor destroys the meeting of the closure of a point with a fibre.

## Main results

* `AlgebraicGeometry.relativeAssassin_pushforward_eq_image`: the relative assassin of a finite
  direct image is the image of the relative assassin of the module itself.

## Implementation notes

The relative assassin of a finite direct image is obtained from the corresponding statement for
the relative weak assassin, which the two are equal to for a morphism locally of finite type.

The two equivalences are proved from a single pair of transport lemmas, one in each direction,
which produce an impurity diagram over the *same* base datum `(T, g, t', t)` as the given one.
Keeping that datum fixed is what lets both the plain and the universal statement reuse them: the
étale neighbourhood tested by `AlgebraicGeometry.IsPureAlong` is built from exactly those
fields, so it is literally unchanged by the transport. The transported diagram is therefore
returned as an explicit structure literal rather than as an abstract diagram together with
equalities of its fields.

## References

* [Stacks Project, Tag 05K1](https://stacks.math.columbia.edu/tag/05K1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry

/-- The relative assassin of a finite direct image is the image of the relative assassin of the
module itself. This is the relative-assassin form of [Stacks, Tag 0CUD]. -/
theorem relativeAssassin_pushforward_eq_image {Z X T : Scheme.{u}} (q : Z ⟶ X) (h : X ⟶ T)
    [IsFinite q] [LocallyOfFiniteType h] [LocallyOfFiniteType (q ≫ h)] (G : Z.Modules)
    [G.IsQuasicoherent] :
    DCAG.Divisors.relativeAssassin h ((Scheme.Modules.pushforward q).obj G) =
      q '' DCAG.Divisors.relativeAssassin (q ≫ h) G := by
  rw [← relativeWeaklyAssociatedPoints_eq_relativeAssassin h,
    relativeWeaklyAssociatedPoints_pushforward_eq_image,
    relativeWeaklyAssociatedPoints_eq_relativeAssassin]

end AlgebraicGeometry

end
