/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/IdealPowerAnnihilation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Elements
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.DividedPowerAlgebra.Ring.Basic
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic
public import SchemeTheory.LimitsOfSchemes.FiniteAffineCover
public import SchemeTheory.MorphismsOfSchemes.Support.SchemeTheoretic
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple

/-!
# Coherent modules killed by a power of an ideal

Let `X` be a Noetherian scheme, `F` a coherent module and `I` a quasi-coherent sheaf of ideals.
Then `Iⁿ F = 0` for some `n` if and only if the support of `F` is contained in the support of `I`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.exists_pow_le_iff_le_radical`: `Iⁿ ≤ J` for some `n` if
  and only if `I ≤ √J`.
* `AlgebraicGeometry.idealPowerMultiple_eq_bot_iff`: `Iⁿ F = 0` can be checked on affine opens.
* `AlgebraicGeometry.exists_idealPowerMultiple_eq_bot_iff_supp_subset`: the criterion.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 00L6, 01Y9, 05JU
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- If `Iⁿ ≤ J`, then `I ≤ √J`. -/
theorem le_radical_of_pow_le {X : Scheme.{u}} {I J : X.IdealSheafData} {n : ℕ}
    (h : I ^ n ≤ J) : I ≤ J.radical := fun U _ ha ↦
  Ideal.mem_radical_iff.mpr ⟨n, h U (Ideal.pow_mem_pow ha n)⟩

/-- On a quasi-compact locally Noetherian scheme, `I ≤ √J` implies `Iⁿ ≤ J` for some `n`. -/
theorem exists_pow_le_of_le_radical {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X]
    {I J : X.IdealSheafData} (h : I ≤ J.radical) : ∃ n : ℕ, I ^ n ≤ J := by
  classical
  have key : ∀ U : X.affineOpens, ∃ n : ℕ, I.ideal U ^ n ≤ J.ideal U := by
    intro U
    have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
    exact Ideal.exists_pow_le_of_le_radical_of_fg (h U) (IsNoetherian.noetherian _)
  choose m hm using key
  obtain ⟨k, A, hA⟩ := X.exists_finite_affineOpens_sup_eq_top ⊥
  refine ⟨Finset.univ.sup fun l : Fin k ↦ m (A l), le_of_iSup_eq_top A (by simpa using hA) ?_⟩
  intro l
  exact (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ l))).trans (hm (A l))

/-- On a quasi-compact locally Noetherian scheme, `Iⁿ ≤ J` for some `n` if and only if `I ≤ √J`. -/
theorem exists_pow_le_iff_le_radical {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X]
    {I J : X.IdealSheafData} : (∃ n : ℕ, I ^ n ≤ J) ↔ I ≤ J.radical :=
  ⟨fun ⟨_, hn⟩ ↦ le_radical_of_pow_le hn, exists_pow_le_of_le_radical⟩

/-- The powers of a sheaf of ideals decrease. -/
theorem pow_le_pow_of_le {X : Scheme.{u}} (I : X.IdealSheafData) {m n : ℕ} (h : n ≤ m) :
    I ^ m ≤ I ^ n := fun U ↦ by
  rw [ideal_pow, ideal_pow]; exact Ideal.pow_le_pow_right h

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry

/-- The module `Iⁿ F` is zero if and only if `I(U)ⁿ F(U) = 0` for every affine open `U`. -/
lemma idealPowerMultiple_eq_bot_iff {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ)
    (F : X.Modules) :
    idealPowerMultiple I n F = ⊥ ↔
      ∀ U : X.affineOpens, I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1) Γ(F, U.1)) = ⊥ := by
  rw [← le_bot_iff, idealPowerMultiple_le_iff]
  refine forall_congr' fun U ↦ ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · exact le_bot_iff.mp (hU.trans (SheafOfModules.Submodule.bot_obj F (op U.1)).le)
  · exact hU.le.trans (SheafOfModules.Submodule.bot_obj F (op U.1)).ge

/-- For a quasi-coherent module `F` of finite type, `Iⁿ F = 0` if and only if `Iⁿ` is contained in
the ideal of the scheme-theoretic support of `F`. -/
lemma idealPowerMultiple_eq_bot_iff_pow_le_schemeTheoreticSupport {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    idealPowerMultiple I n F = ⊥ ↔ I ^ n ≤ Scheme.Modules.schemeTheoreticSupport F := by
  rw [idealPowerMultiple_eq_bot_iff, Scheme.IdealSheafData.le_def]
  refine forall_congr' fun U ↦ ?_
  change _ ↔ I.ideal U ^ n ≤ (Scheme.Modules.schemeTheoreticSupport F).ideal U
  rw [Scheme.Modules.schemeTheoreticSupport_ideal, ← Submodule.annihilator_top,
    Submodule.le_annihilator_iff]

/-- Let `F` be a coherent module on a Noetherian scheme and `I` a quasi-coherent sheaf of ideals.
Some power of `I` kills `F` if and only if the support of `F` is contained in the support of `I`.
-/
@[stacks 01Y9, ega "I 9.3.4"]
theorem exists_idealPowerMultiple_eq_bot_iff_supp_subset {X : Scheme.{u}} [IsNoetherian X]
    (F : X.Modules) [F.IsCoherent] (I : X.IdealSheafData) :
    (∃ n : ℕ, idealPowerMultiple I n F = ⊥) ↔
      SheafOfModules.supp F ⊆ (I.support : Set X) := by
  have : F.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent F
  have : F.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType (M := F)
  rw [Scheme.Modules.supp_eq_support_schemeTheoreticSupport F, SetLike.coe_subset_coe,
    Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal,
    Scheme.IdealSheafData.vanishingIdeal_support,
    ← Scheme.IdealSheafData.exists_pow_le_iff_le_radical]
  exact exists_congr fun n ↦
    idealPowerMultiple_eq_bot_iff_pow_le_schemeTheoreticSupport I n F

end AlgebraicGeometry
