/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatQuotient/ArrowDescentDatum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Scheme.SingleMorphismAction
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.QuotientArrows
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidOfEquivalenceRelation

/-!
# The descent datum carried by the arrow scheme of a groupoid along a quotient of its objects

Let `G = (U, R, s, t, c)` be a groupoid scheme over `S`, let `q : U ⟶ Ū` be a morphism, and let
`K` be a system of quotient arrows for `q`, i.e. an identification of the kernel pair `U ×_Ū U`
with a subgroupoid of `R`.  Then the arrow scheme `R`, viewed as a scheme over `U ×_S U` through
`j = (t, s)`, carries a canonical descent datum relative to the morphism
`q × q : U ×_S U ⟶ Ū ×_S Ū`: its gluing isomorphism sends a pair consisting of an arrow `r` and
a point `(a, b)` of `U ×_S U` lying over the same point of `Ū ×_S Ū` to the twisted arrow
`[a, t r] ∘ r ∘ [s r, b]`.

That datum is the descent datum `φ` of the proof of the fourth conclusion of Tag 04S4, here
formed in the slice of schemes over `Ū ×_S Ū`.  The same twist, as a descent transport in the
slice of `Over S` over `Ū ×_S Ū` where the generalized points of the groupoid live, is
`AlgebraicGeometry.GroupoidQuotientArrows.arrowTransport`.

## Main definitions

* `AlgebraicGeometry.pairChart`, `AlgebraicGeometry.pairBase`, `AlgebraicGeometry.pairCover`
  and `AlgebraicGeometry.arrowsOverPair` name the four schemes and morphisms the descent is
  relative to.

## Implementation notes

The binary products of `AlgebraicGeometry.DescentData` are taken in the slice over the base of
the covering, here the scheme `Ū ×_S Ū`, whereas the groupoid lives in the slice over `S`.  A
generalized point over a test object `T` of the first slice is therefore transported to the
second by `AlgebraicGeometry.GroupoidQuotientArrows.pairTest`, which re-reads `T` as a scheme
over `S`; the two transports `arrowPt` and `basePt` are the identity on underlying schemes, so
every identity between transported points is an identity of morphisms of schemes and is proved
by `CategoryTheory.Over.OverMorphism.ext`.

The cocycle condition is not verified as a diagram on the triple product: the translation of
`AlgebraicGeometry.cocycle_iff_gluingAction_act_act` turns it into the law that acting twice is
acting once, which for the twist is
`AlgebraicGeometry.GroupoidQuotientArrows.twistHom_twistHom`.

## References

* [Stacks Project, Tag 04S4](https://stacks.math.columbia.edu/tag/04S4)
* [Stacks Project, Tag 023V](https://stacks.math.columbia.edu/tag/023V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids

noncomputable section

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- The chart `U ×_S U` of the descent of the arrow scheme, as a scheme. -/
abbrev pairChart (G : GroupoidScheme S) : Scheme.{u} := (G.objects ⨯ G.objects : Over S).left

/-- The base `Ū ×_S Ū` of the descent of the arrow scheme, as a scheme. -/
abbrev pairBase (Ub : Over S) : Scheme.{u} := (Ub ⨯ Ub : Over S).left

/-- The covering morphism `U ×_S U ⟶ Ū ×_S Ū` of the descent of the arrow scheme. -/
abbrev pairCover {G : GroupoidScheme S} {Ub : Over S} (q : G.objects ⟶ Ub) :
    pairChart G ⟶ pairBase Ub := (prod.map q q).left

end AlgebraicGeometry

end

end
