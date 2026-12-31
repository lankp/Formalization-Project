/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HigherDirectImage/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.Tags.StacksAttribute

/-!
# Higher direct images in degrees at most zero

Let `f : X ⟶ S` be a morphism of schemes and `F` an `𝒪_X`-module.

* `DCAG.AlgebraicGeometry.HigherDirectImage.isZero_higherDirectImage_of_neg`: `Rᵖ f_* F = 0` for `p
  < 0`.
* `DCAG.AlgebraicGeometry.HigherDirectImage.higherDirectImageZeroIso`: `R⁰ f_* F ≅ f_* F`.
* `DCAG.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_of_isZero`: a zero sheaf of modules is
  quasi-coherent.

## References

* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.HigherDirectImage

/-! ### Zero sheaves of modules are quasi-coherent -/

section Zero

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The free sheaf of modules on the empty type is zero. -/
theorem isZero_free_pempty : IsZero (SheafOfModules.free (R := R) (PEmpty.{u + 1})) :=
  IsInitial.isZero (IsInitial.ofUnique
    (h := fun Y => Equiv.unique (β := PEmpty.{u + 1} → Y.sections) Y.freeHomEquiv))

variable [HasBinaryProducts C] [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A zero sheaf of modules is quasi-coherent. -/
theorem isQuasicoherent_of_isZero {M : SheafOfModules.{u} R} (hM : IsZero M) :
    M.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent R).prop_of_iso
    (hM.iso (isZero_free_pempty (R := R))).symm inferInstance

end Zero

/-! ### Higher direct images in non-positive degrees -/

variable {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)

/-- The higher direct images vanish in negative degrees. -/
theorem isZero_higherDirectImage_of_neg (p : ℤ) (hp : p < 0) :
    IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj F) :=
  DCAG.RightDerivedPlus.isZero_rightDerivedPlus_obj _ p hp F

/-- The higher direct images in negative degrees are quasi-coherent. -/
theorem isQuasicoherent_higherDirectImage_of_neg (p : ℤ) (hp : p < 0) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj F).IsQuasicoherent :=
  isQuasicoherent_of_isZero (R := S.ringCatSheaf) (isZero_higherDirectImage_of_neg f F p hp)

/-- The higher direct image in degree zero is the direct image: `R⁰ f_* F ≅ f_* F`. -/
noncomputable def higherDirectImageZeroIso :
    ((Scheme.Modules.pushforward f).rightDerivedPlus 0).obj F ≅
      (Scheme.Modules.pushforward f).obj F :=
  DCAG.RightDerivedPlus.rightDerivedPlusZeroObjIso _ F

/-- The module `R⁰ f_* F` is quasi-coherent if and only if `f_* F` is. -/
theorem isQuasicoherent_higherDirectImage_zero_iff :
    (((Scheme.Modules.pushforward f).rightDerivedPlus 0).obj F).IsQuasicoherent ↔
      ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_iff_of_iso (higherDirectImageZeroIso f F)

end DCAG.AlgebraicGeometry.HigherDirectImage
