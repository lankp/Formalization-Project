/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/DivisorPicardClass.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.RingTheory.Regular.Flat
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.CommutativeAlgebra.Category.Ring.UnitsFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.SheavesOfModules.TensorProductSections
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.Divisors.DivisorInvertibleSheaf
public import SchemeTheory.Divisors.DivisorSum.Basic
public import SchemeTheory.Divisors.EffectiveCartier.Difference
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.InvertibleSheafPullback
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormalSheaf
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.PropertiesOfSchemes.FreeSections

/-!
# The class of an effective Cartier divisor in the Picard group

An effective Cartier divisor `D` on a scheme `X` has a class in the Picard group, that of `𝒪_X(D)`.
The class of `𝒪_X(-D)` is its negative. The sum of two divisors is given by the product of their
ideal sheaves.

## Main definitions

* `DCAG.Divisors.picardClass`: the class of `𝒪_X(D)`.
* `DCAG.Divisors.negativeTwistPicardClass`: the class of `𝒪_X(-D)`.

## Main results

* `DCAG.Divisors.negativeTwistPicardClass_eq_neg`

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 02OP](https://stacks.math.columbia.edu/tag/02OP)
* [Stacks Project, Tag 0B3P](https://stacks.math.columbia.edu/tag/0B3P)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open DCAG.RingedSpace (structureIsSheaf)
open DCAG.SheafOfModules (IsInvertible)

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (D D' : X.IdealSheafData)

/-! ### Sums of divisors -/

/-- The empty divisor is an effective Cartier divisor. -/
instance IsEffectiveCartierDivisor.top : IsEffectiveCartierDivisor (⊤ : X.IdealSheafData) :=
  isEffectiveCartierDivisor_top

/-- The sum of two effective Cartier divisors, given by the product of the ideal sheaves, is an
effective Cartier divisor. -/
instance IsEffectiveCartierDivisor.mul [h : IsEffectiveCartierDivisor D]
    [h' : IsEffectiveCartierDivisor D'] : IsEffectiveCartierDivisor (D * D') :=
  isEffectiveCartierDivisor_mul D D' h h'

/-- The multiples of an effective Cartier divisor, given by the powers of the ideal sheaf, are
effective Cartier divisors. -/
instance IsEffectiveCartierDivisor.pow [h : IsEffectiveCartierDivisor D] (n : ℕ) :
    IsEffectiveCartierDivisor (D ^ n) :=
  isEffectiveCartierDivisor_pow h n

/-! ### The class of a divisor -/

/-- The sheaf `𝒪_X(D)` is invertible over the structure presheaf. -/
theorem isInvertible_invertibleSheaf_picard [IsEffectiveCartierDivisor D] :
    IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace) (invertibleSheaf' D) :=
  isTensorInvertible_invertibleSheaf D

/-- The sheaf `𝒪_X(-D)` is invertible over the structure presheaf. -/
theorem isInvertible_negativeTwist_picard [IsEffectiveCartierDivisor D] :
    IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace) (negativeTwist' D) :=
  isTensorInvertible_negativeTwist D

/-- The class of an effective Cartier divisor `D` in the Picard group: that of `𝒪_X(D)`. -/
abbrev picardClass [IsEffectiveCartierDivisor D] : DCAG.Picard.ofScheme X :=
  DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace)
    (invertibleSheaf' D) (isInvertible_invertibleSheaf_picard D)

/-- The class of `𝒪_X(-D)` in the Picard group. -/
abbrev negativeTwistPicardClass [IsEffectiveCartierDivisor D] : DCAG.Picard.ofScheme X :=
  DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) (negativeTwist' D)
    (isInvertible_negativeTwist_picard D)

/-- Equal divisors have the same class. -/
theorem picardClass_congr {E E' : X.IdealSheafData} (h : E = E')
    [IsEffectiveCartierDivisor E] [IsEffectiveCartierDivisor E'] :
    picardClass E = picardClass E' := by
  subst h
  rfl

/-- If `P` is the tensor product of invertible modules `L` and `N`, then its class is the sum of
theirs. -/
private theorem picardClass_eq_add_of_iso
    (L N P : _root_.SheafOfModules (DCAG.SheafOfModules.TensorSheafification.structureSheaf
      X.presheaf (structureIsSheaf X.toRingedSpace)))
    (hL : IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace) L)
    (hN : IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace) N)
    (hP : IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace) P)
    (e : ((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (structureIsSheaf X.toRingedSpace)⟩).obj L).obj N ≅ P) :
    DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) P hP =
      DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) L hL +
      DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) N hN :=
  (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨e.symm⟩ |>.trans
    (DCAG.SheafOfModules.picardClass_tensorSheaf _ _ L N hL hN
      (DCAG.SheafOfModules.tensorProduct_isInvertible _ _ _ _)).symm

/-- The class of `𝒪_X(-D)` is the negative of that of `𝒪_X(D)`. -/
theorem negativeTwistPicardClass_eq_neg [IsEffectiveCartierDivisor D] :
    negativeTwistPicardClass D = -picardClass D := by
  refine eq_neg_of_add_eq_zero_right ?_
  have := isTensorInvertible_negativeTwist D
  exact (picardClass_eq_add_of_iso _ _ _ _ _ _
    (DCAG.SheafOfModules.Scheme.evaluationIso X (negativeTwist' D))).symm.trans
    (DCAG.SheafOfModules.picardClass_zero X.presheaf (structureIsSheaf X.toRingedSpace))

end DCAG.Divisors

end
