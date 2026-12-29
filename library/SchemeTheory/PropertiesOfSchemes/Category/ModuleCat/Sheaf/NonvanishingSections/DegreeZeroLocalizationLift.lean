/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/NonvanishingSections/DegreeZeroLocalizationLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjModuleRestriction
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing

/-!
# Degree-zero fractions of graded modules

A degree-zero homogeneous fraction `x / fⁿ` of a graded module, with `f` of degree one, is
evaluated against a degreewise family of additive maps. This is the algebraic input to the map
from degree-zero localized twisted sections to sections over the nonvanishing open of a section
of an invertible sheaf.
-/

@[expose] public noncomputable section

namespace DCAG.SheafOfModules

attribute [local implicit_reducible] _root_.SheafOfModules.forget PresheafOfModules.restrictScalars
  TopCat.Presheaf.IsSheaf TopCat.Sheaf AlgebraicGeometry.SheafedSpace.sheaf

attribute [local instance_reducible] TensorSheafification.structureSheaf

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace DirectSum
open scoped _root_.DCAG.SheafOfModules.TensorProduct

universe u

section FractionConstruction

universe v w t

/-- `ℕ` acts on `ℤ` by translation: a degree-`m` element of `A` carries `B n` into
`B (m + n)`. -/
local instance : VAdd ℕ ℤ where vadd n z := (n : ℤ) + z
variable {R : Type u} {M : Type v} {σ : Type w} {τ : Type t}
  [CommRing R] [AddCommGroup M] [Module R M]
  [SetLike σ R] [AddSubgroupClass σ R] (A : ℕ → σ) [GradedRing A]
  [SetLike τ M] [AddSubgroupClass τ M] (B : ℤ → τ) [Decomposition B]
  [SetLike.GradedSMul A B] {f : R}

/-- Addition of fractions with denominators `fⁿ` and `fᵐ`. -/
private theorem mk_add_mk_pow (x y : M) (n m : ℕ) :
    LocalizedModule.mk (S := Submonoid.powers f) x ⟨f ^ n, by exact ⟨n, rfl⟩⟩ +
      LocalizedModule.mk (S := Submonoid.powers f) y ⟨f ^ m, by exact ⟨m, rfl⟩⟩ =
    LocalizedModule.mk (S := Submonoid.powers f) (f ^ m • x + f ^ n • y)
      ⟨f ^ (n + m), by exact ⟨n + m, rfl⟩⟩ := by
  rw [LocalizedModule.mk_add_mk]
  congr 1
  exact Subtype.ext (pow_add f n m).symm

/-- Scalar multiplication of a fraction with denominator `fⁿ` by `r / fᵐ`. -/
private theorem val_mk_smul_mk_pow (hf : f ∈ A 1) {m : ℕ} {r : R} (hr : r ∈ A (m • 1)) (n : ℕ)
    (x : M) :
    HomogeneousLocalization.val (HomogeneousLocalization.Away.mk A hf m r hr) •
      LocalizedModule.mk (S := Submonoid.powers f) x ⟨f ^ n, by exact ⟨n, rfl⟩⟩ =
    LocalizedModule.mk (S := Submonoid.powers f) (r • x)
      ⟨f ^ (m + n), by exact ⟨m + n, rfl⟩⟩ := by
  rw [HomogeneousLocalization.Away.val_mk, LocalizedModule.mk_smul_mk]
  congr 1
  exact Subtype.ext (pow_add f m n).symm

/-- For `f ∈ A 1`, every element of the degree-zero localization of `B` at `f` is a fraction
`x / fⁿ` with `x ∈ B n`. -/
public theorem degreeZeroLocalization_exists_fraction
    (hf : f ∈ A 1)
    (z : GradedModuleDegreeZeroLocalization A B f) :
    ∃ (n : ℕ) (x : M), x ∈ B (n : ℤ) ∧
      (z : LocalizedModule.Away f M) =
        LocalizedModule.mk (S := Submonoid.powers f) x ⟨f ^ n, by exact ⟨n, rfl⟩⟩ := by
  let := Module.compHom (R := Localization.Away f)
    (LocalizedModule.Away (R := R) f M)
    (algebraMap (HomogeneousLocalization.Away A f) (Localization.Away f))
  by_cases hf0 : f = 0
  · have : Subsingleton (LocalizedModule.Away (R := R) f M) :=
      LocalizedModule.subsingleton_iff.mpr (fun m => ⟨f, ⟨1, pow_one f⟩, by simp [hf0]⟩)
    exact ⟨0, 0, zero_mem _, Subsingleton.elim _ _⟩
  have hsmul : ∀ {r : R} {m n k : ℕ} {x : M}, r ∈ A m → x ∈ B (n : ℤ) → m + n = k →
      r • x ∈ B (k : ℤ) := fun {r m n k x} hr hx hk => by
    have h : r • x ∈ B ((m : ℤ) + n) := SetLike.GradedSMul.smul_mem hr hx
    simpa [← hk] using h
  rcases z with ⟨z, hz⟩
  induction hz using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨d, n, hfd, x, hx, rfl⟩ := hz
      have hd : d = 1 := degree_eq_of_mem_mem A hfd hf hf0
      subst d
      exact ⟨n, x, by simpa using hx, rfl⟩
  | zero => exact ⟨0, 0, zero_mem _, (LocalizedModule.zero_mk _).symm⟩
  | add z w hz hw ihz ihw =>
      obtain ⟨n, x, hx, rfl⟩ := ihz
      obtain ⟨m, y, hy, rfl⟩ := ihw
      refine ⟨n + m, f ^ m • x + f ^ n • y, ?_, ?_⟩
      · have hpow (k : ℕ) : f ^ k ∈ A k := by simpa using SetLike.pow_mem_graded k hf
        exact add_mem (hsmul (hpow m) hx (Nat.add_comm m n)) (hsmul (hpow n) hy rfl)
      · exact mk_add_mk_pow x y n m
  | smul a z hz ih =>
      obtain ⟨n, x, hx, rfl⟩ := ih
      obtain ⟨m, r, hr, rfl⟩ := HomogeneousLocalization.Away.mk_surjective A hf a
      refine ⟨m + n, r • x, ?_, ?_⟩
      · exact hsmul (by simpa using hr) hx rfl
      · exact val_mk_smul_mk_pow A hf hr n x

end FractionConstruction

end DCAG.SheafOfModules

end
