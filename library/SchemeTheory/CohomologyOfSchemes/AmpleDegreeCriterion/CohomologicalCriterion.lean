/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleDegreeCriterion/CohomologicalCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperAmpleCohomology.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.HProjective

/-!
# Vanishing of the cohomology of twists by an ample module

Let `X` be proper over a Noetherian ring and `𝓛` an ample invertible `𝒪_X`-module.  For every
coherent `ℱ` there is an `n₀` with `Hᵖ(X, ℱ ⊗ 𝓛^{⊗ n}) = 0` for `n ≥ n₀` and `p > 0`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.HasEventualTwistCohomologyVanishing`: this property of `𝓛`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple`: ample modules
  have it.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0B5T, 0B5U

## Tags

ample, Serre vanishing
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.TensorPower (tensorPower)
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (L : X.Modules)
  [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- For every coherent `ℱ` there is an `n₀` with `Hᵖ(X, ℱ ⊗ 𝓛^{⊗ n}) = 0` for all `n ≥ n₀` and
`p > 0`. -/
def HasEventualTwistCohomologyVanishing : Prop :=
  ∀ F : X.Modules, F.IsCoherent → ∃ n₀ : ℕ, ∀ n p : ℕ, n₀ ≤ n → 0 < p →
    IsZero (((moduleGlobalSections X).rightDerived p).obj
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj
        ((DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (n : ℤ))))))

/-- If the cohomology group `Hᵖ(X, ℱ ⊗ 𝓛^{⊗ n})` is zero, then so is the module `Hᵖ(X, ℱ ⊗ 𝓛^{⊗ n})`
over the global functions. -/
theorem isZero_rightDerived_moduleGlobalSections_of_isZero_Hgroup (F : X.Modules) (n : ℤ)
    (p : ℕ) (h : IsZero (Hgroup X.ringCatSheaf ⊤ p
      (DCAG.RelativeVeryAmple.tensorModules X F (DCAG.Ample.tensorPowModule X L n)))) :
    IsZero (((moduleGlobalSections X).rightDerived p).obj
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj
        ((DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L n))))) :=
  (DCAG.Cohomology.Affine.isZero_rightDerived_evaluation_of_isZero_Hgroup
      X.ringCatSheaf ⊤ p _ h).of_iso
    (((moduleGlobalSections X).rightDerived p).mapIso
      (DCAG.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl F)
        (DCAG.PowerFamilyBridge.invertibleTensorPowerModuleIso X L n)))

/-- Let `X` be proper over a Noetherian ring `R` and `𝓛` ample.  Then the higher cohomology of
`ℱ ⊗ 𝓛^{⊗ n}` vanishes for all large `n`, for every coherent `ℱ`. -/
@[stacks 0B5U "the implication (1) ⟹ (2)"]
theorem hasEventualTwistCohomologyVanishing_of_isAmple {R : Type u} [CommRing R]
    [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f] (hL : IsAmple X L) :
    HasEventualTwistCohomologyVanishing L := by
  intro F hF
  obtain ⟨n₀, hn₀⟩ :=
    DCAG.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist f F L
      (DCAG.PowerFamilyBridge.isAmple_of_modulesIsAmple X L hL)
  exact ⟨n₀, fun n p hn hp ↦
    isZero_rightDerived_moduleGlobalSections_of_isZero_Hgroup L F (n : ℤ) p (hn₀ n p hn hp)⟩

end AlgebraicGeometry.Scheme.Modules
