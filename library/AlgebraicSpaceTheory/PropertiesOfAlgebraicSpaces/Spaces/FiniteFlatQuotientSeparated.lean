/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteFlatQuotientSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotient
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent

/-!
# Separatedness of a finite flat quotient

The quotient map `U ⟶ M` of a finite flat quotient is finite, hence universally closed, so `M` is
separated when `U` is.

## Main results

* `DCAG.Groupoids.FiniteFlatQuotient.isFinite_quotientMap`: the quotient map is finite.
* `DCAG.Groupoids.FiniteFlatQuotient.isSeparated_space`: if `U` is separated, then so is `M`.

## References

* [Stacks Project, Tag 0BBM](https://stacks.math.columbia.edu/tag/0BBM)
* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
* [Stacks Project, Tag 09MQ](https://stacks.math.columbia.edu/tag/09MQ)
* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Groupoids.FiniteFlatQuotient

variable {S : Scheme.{u}} {G : GroupoidScheme S}

/-- The quotient map of a finite flat quotient is finite. -/
theorem isFinite_quotientMap (Q : FiniteFlatQuotient G) : IsFinite Q.quotientMap.left :=
  ((_root_.DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    Q.quotientMap.left).mp Q.finiteLocallyFree).1

/-- The quotient map of a finite flat quotient is universally closed. -/
theorem universallyClosed_quotientMap (Q : FiniteFlatQuotient G) :
    UniversallyClosed Q.quotientMap.left :=
  have := isFinite_quotientMap Q
  inferInstance

/-- If the object scheme of the groupoid is separated, then so is the quotient scheme. -/
@[stacks 0BBM "part (4), separated", sga "1 V 1.6" "partial"]
theorem isSeparated_space (Q : FiniteFlatQuotient G)
    (hU : Scheme.IsSeparated G.objects.left) : Scheme.IsSeparated Q.space.left :=
  have := Q.surjective
  have := Q.universallyClosed_quotientMap
  Scheme.isSeparated_of_surjective_universallyClosed Q.quotientMap.left

end DCAG.Groupoids.FiniteFlatQuotient
