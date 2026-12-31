/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HigherDirectImage/RightDerivedPlus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle

/-!
# Right derived functors in degrees at most zero

Let `F : 𝒜 ⥤ ℬ` be an additive functor between abelian categories, where `𝒜` has enough injectives,
and let `R ⁱ F = H ⁱ ∘ RF ∘ (·[0])` be its right derived functors.

## Main results

* `DCAG.RightDerivedPlus.isZero_rightDerivedPlus_obj`: `R ⁱ F (X) = 0` for `i < 0`.
* `DCAG.RightDerivedPlus.rightDerivedPlusZeroIso`: `R ⁰ F ≅ F` for left exact `F`.

## References

* [Stacks Project, Tag 05TD](https://stacks.math.columbia.edu/tag/05TD)
-/

@[expose] public section

open CategoryTheory Limits DerivedCategory

namespace DCAG.RightDerivedPlus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

variable [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
  [EnoughInjectives A]

/-- The right derived functors vanish in negative degrees: `R ⁱ F (X) = 0` for `i < 0` ([Stacks, Tag
05TD], part (1)). -/
theorem isZero_rightDerivedPlus_obj (i : ℤ) (hi : i < 0) (X : A) :
    IsZero ((F.rightDerivedPlus i).obj X) :=
  ((Functor.isZero_and_preservesFiniteLimits_and_isIso_iff_preservesFiniteLimits
    F F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnith).1 i hi).obj X

/-- A left exact functor is its own right derived functor in degree `0`: `R ⁰ F ≅ F`, by `H ⁰` of
the unit of `RF` at the complexes `X[0]` ([Stacks, Tag 05TD], part (3)). -/
noncomputable def rightDerivedPlusZeroIso [PreservesFiniteLimits F] :
    F.rightDerivedPlus 0 ≅ F :=
  let α := Functor.whiskerRight (Functor.whiskerLeft (HomotopyCategory.Plus.singleFunctor A 0)
    F.rightDerivedFunctorPlusUnith) (Plus.homologyFunctor B 0)
  have (X : A) : IsIso (α.app X) :=
    (Functor.isZero_and_preservesFiniteLimits_and_isIso_iff_preservesFiniteLimits
      F F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnith).2.2.2 inferInstance X
  have : IsIso α := NatIso.isIso_of_isIso_app α
  (Functor.rightDerivedZeroTargetIso F.rightDerivedFunctorPlus).symm ≪≫ (asIso α).symm ≪≫
    Functor.rightDerivedZeroSourceIso F

/-- The isomorphism `R ⁰ F (X) ≅ F (X)` for left exact `F`. -/
noncomputable def rightDerivedPlusZeroObjIso [PreservesFiniteLimits F] (X : A) :
    (F.rightDerivedPlus 0).obj X ≅ F.obj X :=
  (rightDerivedPlusZeroIso F).app X

end DCAG.RightDerivedPlus
