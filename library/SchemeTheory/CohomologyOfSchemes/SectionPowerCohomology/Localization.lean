/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionPowerCohomology/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.CoveringNumber
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
public import SchemeTheory.CohomologyOfSchemes.TwistedCohomologyLocalization.MayerVietorisStep

/-!
# Cohomology classes killed by powers of a section

Let `X` be a quasi-compact and quasi-separated scheme, `s` a section of an invertible module `L`
such that `X_s` is affine, and `F` a quasi-coherent module.  Every class in `Hᵖ(X, F)` with `p > 0`
is killed by a power of `s`.

## Main results

* `exists_mulPow_eq_zero_of_isAffineOpen_nonvanishingOpen`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01XR, 09MR
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open DCAG.Cohomology DCAG.Cohomology.TwistedGradedModule
open DCAG.Cohomology.TwistedLocalizationMap

universe u

namespace DCAG.SheafOfModules

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars TensorSheafification.structureSheaf

variable (X : Scheme.{u}) (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.toRingedSpace.presheaf (structureSheafRing X.toRingedSpace).property L]
  (s : L.sections) (F : X.Modules) [F.IsQuasicoherent]

/-- The open `X ∩ X_s` is `X_s`. -/
theorem nonvanishingPart_top : nonvanishingPart X L s ⊤ = nonvanishingOpen L s :=
  top_inf_eq _

/-- If `X_s` is affine, then the higher cohomology over `X_s` of the twists of a quasi-coherent
module is zero. -/
theorem isZero_hgroup_twist_nonvanishingPart_top
    (hU : IsAffineOpen (nonvanishingOpen L s)) (p : ℕ) (hp : 0 < p) (j : ℤ) :
    IsZero (Hgroup X.ringCatSheaf (nonvanishingPart X L s ⊤) p (twist X L F j)) := by
  rw [nonvanishingPart_top X L s]
  exact DCAG.Cohomology.TwistedLocalization.isZero_hgroup_twistedModule_of_isAffineOpen
    X L F (nonvanishingOpen L s) hU p hp j

/-- If `X_s` is affine, then the restriction of a class of positive degree to `X_s` is zero. -/
private theorem restrictTwist_eq_zero_of_isAffineOpen (hU : IsAffineOpen (nonvanishingOpen L s))
    (p : ℕ) (hp : 0 < p) (j : ℤ) (ξ : gradedPiece X L F p ⊤ j) :
    (ConcreteCategory.hom (restrictTwist X L s F p ⊤ j)) ξ = 0 := by
  have hsub : Subsingleton
      (Hgroup X.ringCatSheaf (nonvanishingPart X L s ⊤) p (twist X L F j) : Type u) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp
      (isZero_hgroup_twist_nonvanishingPart_top X L s F hU p hp j)
  exact Subsingleton.elim _ _

/-- Let `X_s` be affine.  Every class in `Hᵖ(X, F)` with `p > 0` of a quasi-coherent module `F` is
killed by a power of `s`. -/
@[stacks 01XR]
theorem exists_mulPow_eq_zero_of_isAffineOpen_nonvanishingOpen [CompactSpace X]
    [QuasiSeparatedSpace X] (hU : IsAffineOpen (nonvanishingOpen L s)) (p : ℕ) (hp : 0 < p)
    (ξ : (Hgroup X.ringCatSheaf ⊤ p F : Type u)) :
    ∃ k : ℕ, mulPow X L s F p ⊤ k ξ = 0 := by
  obtain ⟨k, hk⟩ := (restrictNumerators_of_isCompact X L s F ⊤
    (by rw [Opens.coe_top]; exact isCompact_univ) p).1 0 (mulPow X L s F p ⊤ 0 ξ)
    (restrictTwist_eq_zero_of_isAffineOpen X L s F hU p hp _ _)
  -- `k + 0` reduces to `k`, so the telescoped exponent needs no transport.
  exact ⟨k, (actPow_mulPow X L s F p ⊤ k 0 ξ).symm.trans hk⟩

end DCAG.SheafOfModules
