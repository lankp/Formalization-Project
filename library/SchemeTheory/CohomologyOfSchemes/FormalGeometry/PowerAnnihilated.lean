/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/PowerAnnihilated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.DividedPowerAlgebra.Ring.Basic
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic

/-!
# Modules killed by a power of a sheaf of ideals

Let `I` be a quasi-coherent sheaf of ideals and `M` a module on a scheme `X`.  Then `Iⁿ M = 0` if
and only if `I(U)ⁿ` kills the sections of `M` over every affine open `U`.

## Main results

* `idealPowerMultiple_eq_bot_iff_affine_smul_top`,
  `idealPowerMultiple_eq_bot_iff_affine_sections_annihilated`: this statement.
* `eq_zero_of_affine_cover`: a section is zero if it is zero on the affine opens in the members of
  an open cover.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01Y9
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u v

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

variable {X : Scheme.{u}}

/-- For an ideal `J` and a module `M` one has `J M = 0` if and only if `r x = 0` for all `r ∈ J` and
`x ∈ M`. -/
lemma ideal_smul_top_eq_bot_iff {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (J : Ideal R) :
    J • (⊤ : Submodule R M) = ⊥ ↔ ∀ r ∈ J, ∀ x : M, r • x = 0 := by
  rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
  simp [IsConcreteLE.le_iff, Module.mem_annihilator]

/-- The zero submodule has only zero sections. -/
@[simp]
lemma bot_submodule_obj_eq_bot (M : X.Modules) (U : (TopologicalSpace.Opens X)ᵒᵖ) :
    (⊥ : M.Submodule).toSubmodule.obj U = ⊥ :=
  SheafOfModules.Submodule.bot_obj M U

/-- `Iⁿ M = 0` if and only if `I(U)ⁿ M(U) = 0` for every affine open `U`. -/
theorem idealPowerMultiple_eq_bot_iff_affine_smul_top (I : X.IdealSheafData) (n : ℕ)
    (M : X.Modules) :
    idealPowerMultiple I n M = ⊥ ↔
      ∀ U : X.affineOpens, I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U)) = ⊥ := by
  rw [eq_bot_iff, idealPowerMultiple_le_iff]
  simp only [bot_submodule_obj_eq_bot]
  exact forall_congr' fun _ ↦ le_bot_iff

/-- `Iⁿ M = 0` if and only if `r x = 0` for all `r ∈ I(U)ⁿ` and `x ∈ M(U)`, for every affine open
`U`. -/
theorem idealPowerMultiple_eq_bot_iff_affine_sections_annihilated (I : X.IdealSheafData)
    (n : ℕ) (M : X.Modules) :
    idealPowerMultiple I n M = ⊥ ↔
      ∀ U : X.affineOpens, ∀ r ∈ I.ideal U ^ n, ∀ x : Γ(M, U), r • x = 0 := by
  rw [idealPowerMultiple_eq_bot_iff_affine_smul_top]
  exact forall_congr' fun U ↦ ideal_smul_top_eq_bot_iff _

/-- If `Iⁿ M = 0`, then `I(U)ⁿ` kills `M(U)` for every affine open `U`. -/
theorem affine_sections_annihilated_of_idealPowerMultiple_eq_bot {I : X.IdealSheafData}
    {n : ℕ} {M : X.Modules} (hM : idealPowerMultiple I n M = ⊥) (U : X.affineOpens)
    {r : Γ(X, U)} (hr : r ∈ I.ideal U ^ n) (x : Γ(M, U)) : r • x = 0 :=
  (idealPowerMultiple_eq_bot_iff_affine_sections_annihilated I n M).1 hM U r hr x

/-- A section over `V` of a module is zero if its restrictions to the affine opens contained in `V`
and in a member of an open cover are zero. -/
theorem eq_zero_of_affine_cover {X : Scheme.{u}} {M : X.Modules} {V : X.Opens}
    (s : Γ(M, V)) {J : Type v} (U : J → X.Opens) (hU : iSup U = ⊤)
    (hs : ∀ (A : X.affineOpens) (j : J) (hAV : A.1 ≤ V), A.1 ≤ U j →
      M.val.map (homOfLE hAV).op s = 0) :
    s = 0 := by
  have hmem : s ∈ (⊥ : M.Submodule).toSubmodule.obj (op V) := by
    refine (⊥ : M.Submodule).isSheaf s ?_
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    have hxU : x ∈ iSup U := by rw [hU]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hxU
    obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ (V ⊓ U j : X.Opens) from ⟨hx, hj⟩) (V ⊓ U j).2
    refine ⟨A, homOfLE (le_trans hAV inf_le_left), ?_, hxA⟩
    have hz := hs ⟨A, hA⟩ j (le_trans hAV inf_le_left) (le_trans hAV inf_le_right)
    exact Eq.mpr (congrArg (fun y ↦ y ∈ (⊥ : M.Submodule).toSubmodule.obj (op A)) hz)
      (Submodule.zero_mem _)
  have hbot : s ∈ (⊥ : Submodule Γ(X, V) Γ(M, V)) := bot_submodule_obj_eq_bot M (op V) ▸ hmem
  exact (Submodule.mem_bot _).1 hbot

end DCAG.Algebraization
