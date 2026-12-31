/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatQuotient/ArrowDescentDatum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Basic

/-!
# The descent datum carried by the arrow scheme of a groupoid along a quotient of its objects

Let `G = (U, R, s, t, c)` be a groupoid scheme over `S`, let `q : U ⟶ Ū` be a morphism, and let
`K` be a system of quotient arrows for `q`, i.e. an identification of the kernel pair `U ×_Ū U`
with a subgroupoid of `R`.  Then the arrow scheme `R`, viewed as a scheme over `U ×_S U` through
`j = (t, s)`, carries a canonical descent datum relative to the morphism
`q × q : U ×_S U ⟶ Ū ×_S Ū`: its gluing isomorphism sends a pair consisting of an arrow `r` and
a point `(a, b)` of `U ×_S U` lying over the same point of `Ū ×_S Ū` to the twisted arrow
`[a, t r] ∘ r ∘ [s r, b]`.

## Main definitions

* `AlgebraicGeometry.pairChart`, `AlgebraicGeometry.pairBase` and `AlgebraicGeometry.pairCover`
  are `U ×_S U`, `Ū ×_S Ū` and `q × q`.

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
