/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedCohomologyLocalization/AffineBaseCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.DegreeZeroLocalizationLift
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.LocalizationMap

/-!
# Cohomology of twists over an affine open

Let `L` be an invertible module on a scheme, `s` a section of `L` and `F` a quasi-coherent module.
The twists `F ⊗ Lⁿ` are quasi-coherent, and for an affine open `U` and `p > 0` the groups
`Hᵖ(U, F ⊗ Lⁿ)` and `Hᵖ(U ∩ X_s, F)` are zero.

## Main definitions

* `twistedModule`: the module `F ⊗ Lⁿ`.

## Main results

* `isZero_hgroup_twistedModule_of_isAffineOpen`, `isZero_hgroup_nonvanishingOpen_of_isAffineOpen`:
  the vanishing.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 09MR
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology DCAG.SheafOfModules

universe u v w

namespace DCAG.Cohomology.TwistedLocalization

/-! ### Twists -/

section Algebra

/-- The action of the natural numbers on the integers by addition. -/
local instance degreeVAdd : VAdd ℕ ℤ where vadd n z := (n : ℤ) + z

end Algebra

/-! ### Vanishing over an affine open -/

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv

/-- The module `F ⊗ Lⁿ`. -/
abbrev twistedModule (F : X.Modules) (n : ℤ) : X.Modules :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
      Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (F)).obj
    (@TensorPower.tensorPower _ _ _ (sectionSiteRing X) (sectionSiteSheaf X) _ _ L
      (TensorPower.isEquivalence_tensorRightFunctor (sectionSiteRing X) (sectionSiteSheaf X) L) n))

/-- The powers of an invertible module are quasi-coherent. -/
theorem isQuasicoherent_tensorPower (n : ℤ) :
    (@TensorPower.tensorPower _ _ _ (sectionSiteRing X) (sectionSiteSheaf X) _ _ L
      (TensorPower.isEquivalence_tensorRightFunctor (sectionSiteRing X) (sectionSiteSheaf X) L)
      n).IsQuasicoherent :=
  have : IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property
      (@TensorPower.tensorPower _ _ _ (sectionSiteRing X) (sectionSiteSheaf X) _ _ L
        (TensorPower.isEquivalence_tensorRightFunctor (sectionSiteRing X) (sectionSiteSheaf X) L)
        n) :=
    TensorPower.isInvertible_tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L n
  Scheme.isQuasicoherent_of_isInvertible X _

/-- The twists of a quasi-coherent module by an invertible module are quasi-coherent. -/
theorem isQuasicoherent_twistedModule (F : X.Modules) [F.IsQuasicoherent] (n : ℤ) :
    (twistedModule X L F n).IsQuasicoherent :=
  @AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace F
    (@TensorPower.tensorPower _ _ _ (sectionSiteRing X) (sectionSiteSheaf X) _ _ L
      (TensorPower.isEquivalence_tensorRightFunctor (sectionSiteRing X) (sectionSiteSheaf X) L) n)
    ‹_›
    (isQuasicoherent_tensorPower X L n)

/-- For an affine open `U` and `p > 0` the group `Hᵖ(U, F ⊗ Lⁿ)` is zero. -/
theorem isZero_hgroup_twistedModule_of_isAffineOpen (F : X.Modules) [F.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) (p : ℕ) (hp : 0 < p) (n : ℤ) :
    IsZero (Hgroup X.ringCatSheaf U p (twistedModule X L F n)) :=
  have := isQuasicoherent_twistedModule X L F n
  DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X (twistedModule X L F n) U hU p hp

/-- For an affine open `U` and `p > 0` the group `Hᵖ(U ∩ X_s, F)` is zero. -/
theorem isZero_hgroup_nonvanishingOpen_of_isAffineOpen (F : X.Modules) [F.IsQuasicoherent]
    (s : L.sections) (U : X.Opens) (hU : IsAffineOpen U) (p : ℕ) (hp : 0 < p) :
    IsZero (Hgroup X.ringCatSheaf (U ⊓ nonvanishingOpen L s) p F) :=
  DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F _
    (AlgebraicGeometry.Scheme.Modules.isAffineOpen_inf_nonvanishingOpen L s U hU) p hp

end DCAG.Cohomology.TwistedLocalization
