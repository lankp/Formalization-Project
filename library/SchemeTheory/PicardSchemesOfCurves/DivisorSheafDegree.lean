/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/DivisorSheafDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.KeyFormula.GysinZeroSectionDischarge
public import SchemeTheory.Divisors.CanonicalSectionZeroScheme
public import SchemeTheory.Divisors.IntegralDivisorMultiplicity
public import SchemeTheory.PicardSchemesOfCurves.CurveDegree
public import SchemeTheory.PicardSchemesOfCurves.DegreeAtLeastGenus
public import Preliminaries.Tags.StacksAttribute

/-!
# The degree of the invertible sheaf of an effective Cartier divisor

Let `X` be a proper integral scheme of dimension at most one over a field `k` and `D` an
effective Cartier divisor on it. The degree of `𝒪_X(D)` is the dimension over `k` of the ring of
functions on `D`:

`deg 𝒪_X(D) = dim_k Γ(D, 𝒪_D)`.

In particular the degree of `𝒪_X(D)` for a `k`-rational point `D` is `1`, and the degree
homomorphism `AlgebraicGeometry.picardDegree` is onto `𝐙`.

## Main results

* `AlgebraicGeometry.invertibleCurveDegree_divisorSheaf_eq_finrank_globalSections`:
  `deg 𝒪_X(D) = dim_k Γ(D, 𝒪_D)`.

## References

* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 0AYY](https://stacks.math.columbia.edu/tag/0AYY)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open AlgebraicGeometry.SmallEtale (zariskiStructureIsSheaf)
open DCAG.Divisors (divisorSheaf divisorSheafGlobalSection canonicalSection' zeroScheme
  IsEffectiveCartierDivisor)

universe u

namespace AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.SmallEtale.zariskiPicardAddCommGroup

/-! ### The degree of `𝒪_X(D)` -/

/-- **The canonical section `1_D` of `𝒪_X(D)` is nonzero** when `X` is integral. -/
theorem divisorSheafGlobalSection_ne_zero {X : Scheme.{u}} [IsIntegral X]
    (D : X.IdealSheafData) [hD : IsEffectiveCartierDivisor D] :
    divisorSheafGlobalSection D ≠ 0 := by
  intro h
  refine ne_bot_of_isEffectiveCartierDivisor hD ?_
  rw [← DCAG.Divisors.zeroScheme_canonicalSection D, h]
  exact DCAG.Divisors.zeroScheme_zero_eq_bot (divisorSheaf D)

/-- **The degree of `𝒪_X(D)` is the dimension over `k` of the ring of functions on `D`.** For an
effective Cartier divisor `D` on a proper integral scheme of dimension at most one over a field,

`deg 𝒪_X(D) = dim_k Γ(D, 𝒪_D)`.

The degree is `AlgebraicGeometry.invertibleCurveDegree`, [Stacks, Tag 0AYR]; the right-hand side
is the degree of `D` over `k` in the sense of [Stacks, Tag 0AYY], which
`AlgebraicGeometry.isFiniteLocallyFreeOfRank_divisorSubscheme` exhibits as the rank of the finite
locally free morphism `D ⟶ Spec k`. -/
theorem invertibleCurveDegree_divisorSheaf_eq_finrank_globalSections (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (D : X.IdealSheafData)
    [hD : IsEffectiveCartierDivisor D] :
    letI : Algebra k Γ(D.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ f).appTop).hom.toAlgebra
    @invertibleCurveDegree k _ X f _ hdim (divisorSheaf D)
        (DCAG.Divisors.isInvertible_divisorSheaf D) =
      (Module.finrank k Γ(D.subscheme, ⊤) : ℤ) :=
  @invertibleCurveDegree_eq_finrank_globalSections_zeroScheme k _ X f _ hdim _
    (divisorSheaf D) (DCAG.Divisors.isInvertible_divisorSheaf D) (canonicalSection' D)
    (divisorSheafGlobalSection_ne_zero D) D (DCAG.Divisors.zeroScheme_canonicalSection D)

end AlgebraicGeometry

end
