/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/NormalCrossings/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.KrullDimension.SystemOfParameters.Defs
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.EffectiveCartier

/-!
# Normal crossings divisors

An effective Cartier divisor on a locally Noetherian scheme has *strict normal crossings* when,
at every point of the divisor, its local equation is a product of a nonempty initial segment of
a regular system of parameters. It has *normal crossings* when every point of the divisor has an
étale neighbourhood on which the pullback of the divisor has strict normal crossings.

## Main definitions

* `DCAG.Divisors.IsStrictNormalCrossingsDivisor` is the strict normal crossings condition for
  an effective Cartier divisor.

## Implementation notes

A divisor is represented by its ideal sheaf data `Scheme.IdealSheafData`. Points of the divisor
are quantified as points of its associated subscheme, and the local ideal is the kernel of the
induced map from the ambient local ring to the divisor's local ring. A regular system of
parameters is a system of parameters whose entries generate the maximal ideal, and the defining
equation generates the local ideal as a principal ideal.

The pullback of a divisor along an étale chart is `Scheme.IdealSheafData.comap`. The chart's
locally Noetherian property is recorded as an explicit argument so that the strict normal
crossings predicate applies to the pullback; it follows mathematically from étaleness over the
locally Noetherian base.

Both predicates are abbreviations, so that clients can use their defining conditions directly.

## References

* [Stacks Project, Tag 0BI9](https://stacks.math.columbia.edu/tag/0BI9)
* [Stacks Project, Tag 0BSF](https://stacks.math.columbia.edu/tag/0BSF)
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace DCAG.Divisors

/-- An effective Cartier divisor locally cut out by a product of a nonempty initial segment of a
regular system of parameters. -/
@[stacks 0BI9,
  sga "5 I 3.1.5" "a) strict n.c."]
public abbrev IsStrictNormalCrossingsDivisor {X : Scheme.{u}}
    [IsLocallyNoetherian X] (D : X.IdealSheafData) : Prop :=
  IsEffectiveCartierDivisor D ∧ ∀ y : D.subscheme,
    let x : X := D.subschemeι y; let R := X.presheaf.stalk x; IsRegularLocalRing R ∧
      ∃ (rs : List R) (r : ℕ), IsLocalRing.IsSystemOfParameters rs ∧
        Ideal.ofList rs = IsLocalRing.maximalIdeal R ∧ 1 ≤ r ∧ r ≤ rs.length ∧
        RingHom.ker (D.subschemeι.stalkMap y).hom = Ideal.span {(rs.take r).prod}

end DCAG.Divisors

end
