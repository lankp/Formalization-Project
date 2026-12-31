/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/RegularShiftedInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinCohenMacaulay
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.CechFormula.Flatness
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ubiquity
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Normalized
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.MoreOnAlgebra.KFlat.ProjectiveResolution
public import Preliminaries.MoreOnAlgebra.LocalCohomology.DepthVanishing.Supported
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleStalkFree
public import SchemeTheory.PropertiesOfSchemes.NoetherianClosedPoints

/-!
# Shifts of dualizing complexes

A shift of a dualizing complex on a locally Noetherian scheme is a dualizing complex.

## Main results

* `DCAG.Duality.isDualizingComplex_shift`: this statement.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance high] HasDerivedCategory.standard

universe u

namespace DCAG.Duality

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- If a dualizing complex over `Γ(X, U)` gives `K` on the affine open `U`, then its shift by `n`
gives `K[n]` on `U`. -/
theorem hasDualizingModelOn_shift {K : DerivedCategory X.Modules} {U : X.Opens}
    {hU : IsAffineOpen U} (h : HasDualizingModelOn K U hU) (n : ℤ) :
    HasDualizingModelOn (K⟦n⟧) U hU := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨ω, hω, ⟨e⟩⟩ := h
  exact ⟨ω⟦n⟧, Dualizing.isDualizingComplex_shift ω hω n,
    ⟨((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.commShiftIso n).app K ≪≫
      (shiftFunctor _ n).mapIso e ≪≫
      (((tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.commShiftIso n).app
          ω).symm⟩⟩

/-- A shift of a dualizing complex on a locally Noetherian scheme is a dualizing complex. -/
theorem isDualizingComplex_shift {K : DerivedCategory X.Modules} (hK : IsDualizingComplex K)
    (n : ℤ) : IsDualizingComplex (K⟦n⟧) :=
  fun U hU ↦ hasDualizingModelOn_shift (hK U hU) n

/-! ### Regular rings of sections -/

/-- **A regular ring of Krull dimension at most `n` is a dualizing complex for itself in degree
zero**: as a module over itself it has injective dimension at most its Krull dimension, because a
regular ring has finite global dimension ([Stacks, Tag 00OE]). -/
theorem isDualizingComplex_single_self_of_isRegularRing (A : Type u) [CommRing A]
    [IsRegularRing A] (n : ℕ) (hdim : ringKrullDim A ≤ n) :
    Dualizing.IsDualizingComplex
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) := by
  refine (Dualizing.isDualizingComplex_single_self_iff A).2 ?_
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : HasInjectiveDimensionLT (ModuleCat.of A A) 0 :=
      (ModuleCat.isZero_of_subsingleton _).hasInjectiveDimensionLT_zero
    exact ⟨0, hasInjectiveDimensionLT_of_ge _ 0 1 (by lia)⟩
  · obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_bot_of_le_ne_bot WithBot.zero_ne_bot (ringKrullDim_nonneg_of_nontrivial (R := A)))
    have hne : e ≠ ⊤ := by
      rintro rfl
      rw [← he] at hdim
      exact absurd (WithBot.coe_le_coe.mp hdim) (by simp)
    obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp hne
    exact ⟨d, Dualizing.hasInjectiveDimensionLE_of_isRegularRing A d he.symm⟩

end DCAG.Duality

end
