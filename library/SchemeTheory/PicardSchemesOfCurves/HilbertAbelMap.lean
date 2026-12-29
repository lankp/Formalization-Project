/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertAbelMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.DivisorPicardClassPullback
public import SchemeTheory.PicardSchemesOfCurves.DivisorDegreeSum
public import SchemeTheory.PicardSchemesOfCurves.HilbertFamilyDivisor
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorFpqcSheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Abel map on the values of the Hilbert functor of a smooth relative curve

Let `X ⟶ S` be smooth of relative dimension one and let `T` be a scheme over `S`. A degree-`d`
Hilbert family `Z` in `X` over `T` is a relative effective Cartier divisor on `X_T = X ×_S T`
(Tag 0B9C), so it has an invertible sheaf `𝒪_{X_T}(Z)` and hence a class in the Picard group of
`X_T`: this is the *Abel map* `γ_d` of a degree-`d` family. It is compatible with base change: for
`g : T' ⟶ T` the class of the base-changed family `Z_{T'}` is the pullback along `X_{T'} ⟶ X_T`
of the class of `Z`.

## Main definitions

* `DCAG.Hilbert.abelClass` — the class in `Pic(X_T)` of the invertible sheaf of a degree-`d`
  Hilbert family.

## Main results

* `DCAG.Hilbert.abelClass_baseChange` — the Abel map commutes with base change.

## References

* [Stacks Project, Tag 0B94](https://stacks.math.columbia.edu/tag/0B94)
* [Stacks Project, Tag 0B9C](https://stacks.math.columbia.edu/tag/0B9C)
* [Stacks Project, Tag 0B9E](https://stacks.math.columbia.edu/tag/0B9E)
* [Stacks Project, Tag 0C4U](https://stacks.math.columbia.edu/tag/0C4U)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Hilbert

variable {S : Scheme.{u}} {X : Over S} [SmoothOfRelativeDimension 1 X.hom] {d e : ℕ}

/-- The ideal sheaf of a degree-`d` Hilbert family on a smooth relative curve is an effective
Cartier divisor on `X_T`. -/
instance HilbertFamily.isEffectiveCartierDivisor {T : Over S} (Z : HilbertFamily X T d) :
    DCAG.Divisors.IsEffectiveCartierDivisor Z.ideal :=
  Z.isRelativeEffectiveCartierDivisor.1

/-- The Abel map `γ_d` on the values of the Hilbert functor: the class in `Pic(X_T)` of the
invertible sheaf `𝒪_{X_T}(Z)` of a degree-`d` Hilbert family `Z`, a relative effective Cartier
divisor on `X_T`. -/
def abelClass {T : Over S} (Z : HilbertFamily X T d) :
    DCAG.Picard.ofScheme ((Over.pullback T.hom).obj X).left :=
  DCAG.Divisors.picardClass Z.ideal

/-- For `g : T' ⟶ T` over `S`, the class of the base-changed family `Z_{T'}` is the pullback of
the class of `Z` along the comparison map `X_{T'} ⟶ X_T`. -/
theorem abelClass_baseChange {T' T : Over S} (g : T' ⟶ T) (Z : HilbertFamily X T d) :
    DCAG.Picard.schemePullbackClass (familyBaseChangeMap X g) (abelClass Z) =
      abelClass (baseChange X g Z) :=
  have : DCAG.Divisors.IsPullbackDefined (familyBaseChangeMap X g) Z.ideal :=
    (baseChange X g Z).isRelativeEffectiveCartierDivisor.1
  DCAG.Divisors.schemePullbackClass_picardClass (familyBaseChangeMap X g) Z.ideal

end DCAG.Hilbert

end
