/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HigherDirectImageQcqs/UniformVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.PreimageUniformBound
public import SchemeTheory.CohomologyOfSchemes.QcohInduction.Basic

/-!
# Vanishing of higher direct images in large degrees

## Main results

* `DCAG.AlgebraicGeometry.HigherDirectImageQcoh.exists_isZero_rightDerivedNat_pushforward`: for a
  quasi-compact and quasi-separated morphism to a quasi-compact scheme there is a degree from which
  on the higher direct images of all quasi-coherent modules are zero.

## References

* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

universe u w w'

namespace DCAG.AlgebraicGeometry.HigherDirectImageQcoh

/-- **Stacks 01XJ.** Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism with `S`
quasi-compact. There is an `N` such that `R ⁿ f_* F = 0` for all `n ≥ N` and all quasi-coherent
modules `F` on `X`. -/
@[stacks 01XJ "uniform_vanishing",
  ega "IV 1.7.21" "vanishing bound",
  ega "III 1.4.12" "existence of r"]
theorem exists_isZero_rightDerivedNat_pushforward {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace S] :
    ∃ N : ℕ, ∀ F : X.Modules, F.IsQuasicoherent → ∀ n : ℕ, N ≤ n →
      IsZero (((Scheme.Modules.pushforward f).rightDerived n).obj F) := by
  obtain ⟨N, B, hB, -, hvan⟩ :=
    DCAG.Cohomology.AffineCover.exists_isZero_hgroup_preimage_of_isBasis f
  refine ⟨N, fun F hF n hn ↦ ?_⟩
  let _ := HasDerivedCategory.standard X.Modules
  let _ := HasDerivedCategory.standard S.Modules
  exact (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff (Scheme.Modules.pushforward f)
    (rfl : (n : ℤ) = (n : ℤ)) F).1
    (DCAG.AffineHigherDirectImage.isZero_rightDerivedPlus_pushforward_of_isZero_hgroup_preimage
      f F n hB fun V hV ↦ hvan V hV F hF n hn)

/-- Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism with `S` quasi-compact. There is
an `N` such that `R ᵖ f_* F = 0` for all integers `p ≥ N` and all quasi-coherent modules `F` on `X`.
-/
@[stacks 01XJ "uniform_vanishing"]
theorem exists_isZero_rightDerivedPlus_pushforward {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace S]
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} S.Modules] :
    ∃ N : ℤ, ∀ p : ℤ, N ≤ p → ∀ F : X.Modules, F.IsQuasicoherent →
      IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj F) := by
  obtain ⟨N, hN⟩ := exists_isZero_rightDerivedNat_pushforward f
  refine ⟨(N : ℤ) + 1, fun p hp F hF ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n : ℤ) :=
    ⟨p.toNat, (Int.toNat_of_nonneg (by lia)).symm⟩
  exact (DCAG.DerivedIndexing.isZero_rightDerived_obj_iff
    (Scheme.Modules.pushforward f) n F).1 (hN F hF n (by lia))

add_to_stacks 071N "quasi-coherence of the higher direct images"
  isQuasicoherent_higherDirectImage

end DCAG.AlgebraicGeometry.HigherDirectImageQcoh

end
