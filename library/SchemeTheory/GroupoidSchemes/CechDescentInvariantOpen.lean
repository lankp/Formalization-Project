/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/CechDescentInvariantOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import SchemeTheory.Descent.Scheme.DescentData
public import SchemeTheory.Descent.PullbackFullyFaithful.GluingAction
public import SchemeTheory.Descent.Scheme.SingleMorphism
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidOfEquivalenceRelation
public import SchemeTheory.GroupoidSchemes.Stabilizer.Compose
public import SchemeTheory.GroupoidSchemes.Stabilizer.Equivariant.EquivariantScheme
public import SchemeTheory.GroupoidSchemes.Stabilizer.Equivariant.ActionArrows
public import SchemeTheory.GroupoidSchemes.Stabilizer.Equivariant.ActionGroupoid
public import SchemeTheory.GroupoidSchemes.InvariantSubscheme.Basic

/-!
# Invariance for a descent datum and for the groupoid scheme it presents

A descent datum `(V, φ)` for a morphism `f : X ⟶ Y` of schemes over `S` is the same thing as a
groupoid scheme cartesian over the Čech groupoid of `f`, whose scheme of objects is `V`. There
are then two notions of invariance for a subset of `V`: the *descent-datum* one, that `φ`
carries the part of `V ×_Y X` over it onto the part of `X ×_Y V` over it, and the *groupoid*
one, that every arrow of the cartesian groupoid scheme whose source lies in the subset has its
target there too. This file identifies the two.

Both notions turn out to be equalities of preimages along two maps out of one scheme, and the
identification is the comparison of those maps. On the groupoid side invariance, written as an
implication, is automatically an equality of the preimages along the source and the target map,
because inversion exchanges the two. On the descent side the two maps out of `V ×_Y X` are the
projection to `V` and the gluing action `AlgebraicGeometry.DescentData.actOn`, and the
involution exchanging them is again the one sending an arrow to its inverse.

## Main definitions

* `AlgebraicGeometry.cartesianOverObjectsComparison` identifies the object scheme of a groupoid
  scheme cartesian over `G` with the scheme of an equivariant scheme presenting it.
* `AlgebraicGeometry.DescentData.actSwap` is the involution of `V ×_S X` carrying a pair
  `(v, x)` to the pair consisting of the action of `x` on `v` and the image of `v` in `X`.
* `AlgebraicGeometry.DescentData.IsInvariantSet` is set-theoretic invariance of a subset of `V`
  under a descent datum for a single morphism.
* `AlgebraicGeometry.cechDescentObjectsIso` is the object scheme of the cartesian groupoid
  scheme of a descent datum, identified with `V` as a scheme over `S`.

## Implementation notes

The equivalence between groupoid schemes cartesian over `G` and equivariant schemes for `G` is
only available through `AlgebraicGeometry.cartesianOverEquivalenceEquivariantScheme` and the
three equations characterizing it, so the source map of a cartesian groupoid scheme is reached
through `AlgebraicGeometry.cartesianOverEquivalenceEquivariantScheme_descentIso_hom`: feeding
the target map and the map on arrows into that equation returns the source map, which is
therefore the action. Nothing else about the arrow scheme is needed, and in particular its
comparison with a fibre product is not: the comparison
`AlgebraicGeometry.cechDescentArrowComparison` to `V ×_Y X` is written down directly from the
target map and the map on arrows, and all that is used of it is that it is a split epimorphism.
Its section is produced from the cartesian square of the structure morphism, which exhibits the
arrow scheme as a fibre product along the *source* map; the involution
`AlgebraicGeometry.DescentData.actSwap` converts between the two.

The scheme of arrows of the Čech groupoid is a fibre product and its source and target maps are
the two projections, but only up to unfolding the definition of the groupoid; the elaborator
will do that unfolding while typechecking a statement and refuse to do it while building the
motive of a rewrite. The two composites of the map on arrows with those projections are
therefore named, as `AlgebraicGeometry.cechDescentArrowSourceBase` and
`AlgebraicGeometry.cechDescentArrowTargetBase`, and every statement below uses the names.

## References

* [Stacks Project, Tag 023W](https://stacks.math.columbia.edu/tag/023W)
* [Stacks Project, Tag 03LO](https://stacks.math.columbia.edu/tag/03LO)
* [Stacks Project, Tag 0APE](https://stacks.math.columbia.edu/tag/0APE)
* [Stacks Project, Tag 0APF](https://stacks.math.columbia.edu/tag/0APF)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Groupoids

variable {S : Scheme.{u}} (G : GroupoidScheme S)

/-- On points, the source of the inverse of an arrow is the target of that arrow. -/
theorem source_inverse_apply (r : G.arrows.left) :
    G.source.left (G.inverse.left r) = G.target.left r := by
  simpa [Scheme.Hom.comp_apply] using
    congrArg (fun k : G.arrows ⟶ G.objects ↦ k.left r) G.source_inverse

end DCAG.Groupoids

end

end
