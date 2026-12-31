/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineCohomologyVanishing/Quasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-coherence of higher direct images along an affine morphism

Let `f : X ⟶ S` be an affine morphism of schemes and `F` a quasi-coherent `𝒪_X`-module.

## Main results

In the namespace `DCAG.Cohomology.Affine.HigherDirectImage`:

* `isZero_rightDerivedNat_pushforward_of_isAffineHom`: the higher direct images of `F` in positive
  degrees are zero.
* `isQuasicoherent_rightDerivedNat_pushforward_of_isAffineHom`: the higher direct images of `F` are
  quasi-coherent.

`DCAG.AlgebraicGeometry.ProperHigherDirectImageQcoh.isQuasicoherent_rightDerived_iff` compares the
quasi-coherence of the higher direct images with natural and with integral degrees.

## References

* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.ProperHigherDirectImageQcoh

variable {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (i : ℕ)

/-- The value at `F` of the `i`-th right derived functor of `f_*` is quasi-coherent if and only if
that of `rightDerivedPlus i` is. -/
theorem isQuasicoherent_rightDerived_iff :
    (((Scheme.Modules.pushforward f).rightDerived i).obj F).IsQuasicoherent ↔
      (((Scheme.Modules.pushforward f).rightDerivedPlus (i : ℤ)).obj F).IsQuasicoherent :=
  ⟨fun h => (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
      ((DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) i).app F) h,
    fun h => (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
      ((DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) i).app F).symm h⟩

end DCAG.AlgebraicGeometry.ProperHigherDirectImageQcoh

namespace DCAG.Cohomology.Affine.HigherDirectImage

variable {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
  [IsAffineHom f] [F.IsQuasicoherent]

/-- For an affine morphism `f` and a quasi-coherent module `F`, `Rⁿ f_* F` vanishes for `n > 0`,
with Mathlib's right derived functors. -/
@[ega "III 1.3.2"]
theorem isZero_rightDerivedNat_pushforward_of_isAffineHom (n : ℕ) (hn : 0 < n) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived n).obj F) :=
  (DCAG.DerivedIndexing.isZero_rightDerived_obj_iff
      (Scheme.Modules.pushforward f) n F).2
    (isZero_rightDerivedPlus_pushforward_of_isAffineHom f F n hn)

/-- The higher direct images of a quasi-coherent module along an affine morphism are quasi-coherent
in every degree. -/
@[ega "I 9.2.2" "clause a), special case",
  ega "I 9.5.1" "special case",
  sga "3 I 6.6" "special case",
  sga "3 III 0.13" "special case",
  sga "3 VIB 11.0" "special case"]
theorem isQuasicoherent_rightDerivedPlus_pushforward_of_isAffineHom (p : ℤ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj F).IsQuasicoherent := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · exact DCAG.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_higherDirectImage_of_neg
      f F p hp
  · exact (DCAG.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_higherDirectImage_zero_iff
      f F).2 inferInstance
  · exact DCAG.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_of_isZero
      (R := S.ringCatSheaf) (isZero_rightDerived_pushforward_of_isAffineHom f F p hp)

/-- The higher direct images of a quasi-coherent module along an affine morphism are quasi-coherent
in every degree, with Mathlib's right derived functors. -/
theorem isQuasicoherent_rightDerivedNat_pushforward_of_isAffineHom (n : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerived n).obj F).IsQuasicoherent :=
  (DCAG.AlgebraicGeometry.ProperHigherDirectImageQcoh.isQuasicoherent_rightDerived_iff f F n).mpr
    (isQuasicoherent_rightDerivedPlus_pushforward_of_isAffineHom f F n)

end DCAG.Cohomology.Affine.HigherDirectImage

end
