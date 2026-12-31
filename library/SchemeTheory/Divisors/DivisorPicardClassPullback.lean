/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/DivisorPicardClassPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Divisors.DivisorPicardClass
public import SchemeTheory.Divisors.InvertibleSheafPullback

/-!
# The inverse image of a divisor in the Picard group

Let `f : X ⟶ Y` be a morphism of schemes and `D` an effective Cartier divisor on `Y` whose inverse
image is an effective Cartier divisor on `X`. Then the pullback of the class of `𝒪_Y(D)` is the
class of `𝒪_X(f⁻¹D)`.

## Main results

* `DCAG.Divisors.schemePullbackClass_picardClass`

## References

* [Stacks Project, Tag 0C4U](https://stacks.math.columbia.edu/tag/0C4U)
* [Stacks Project, Tag 01WV](https://stacks.math.columbia.edu/tag/01WV)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Divisors

/-- If the inverse image of an effective Cartier divisor `D` along `f` is defined, then `f^* [𝒪(D)]
= [𝒪(f⁻¹D)]` in the Picard group. -/
theorem schemePullbackClass_picardClass {X Y : Scheme.{u}} (f : X ⟶ Y) (D : Y.IdealSheafData)
    [IsEffectiveCartierDivisor D] [IsPullbackDefined f D] :
    DCAG.Picard.schemePullbackClass f (picardClass D) = picardClass (D.comap f) :=
  (DCAG.Picard.pullbackClass_classOf f.toLRSHom.toShHom (invertibleSheaf' D)
      (isInvertible_invertibleSheaf_picard D)).trans
    ((DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _
        (isInvertible_invertibleSheaf_picard (D.comap f))).2
      ⟨invertibleSheafPullbackIso f D⟩)

end DCAG.Divisors

end
