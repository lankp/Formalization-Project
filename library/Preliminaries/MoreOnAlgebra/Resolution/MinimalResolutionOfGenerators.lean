/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.RingTheory.LocalRing.Module

/-!
# Minimal free resolutions over a Noetherian local ring

Let $(R, \mathfrak m)$ be a Noetherian local ring.  Every finite $R$-module $M$ has a minimal free
resolution: a resolution $F$ by finite free modules with $\partial(F) \subseteq \mathfrak m F$.  It
is obtained by covering $M$, and then the kernel of each map obtained so far, by a free module on a
minimal system of generators.

## Main results

* `Module.exists_surjective_ker_le_maximalIdeal_smul_top`: a finite module over a local ring is the
  quotient of a finite free module $F$ by a submodule of $\mathfrak m F$.
* `IsLocalRing.exists_projectiveResolution_range_le_smul_top`: the existence of minimal free
  resolutions.

## Tags

minimal free resolution, local ring, minimal system of generators
-/

@[expose] public section

universe u

open IsLocalRing CategoryTheory TensorProduct

/-- A finite module `M` over a local ring is the quotient of a finite free module $F = R^m$ by a
submodule of $\mathfrak m F$. -/
theorem Module.exists_surjective_ker_le_maximalIdeal_smul_top (R : Type*) [CommRing R]
    [IsLocalRing R] (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (m : ℕ) (p : (Fin m → R) →ₗ[R] M), Function.Surjective p ∧
      LinearMap.ker p ≤ maximalIdeal R • (⊤ : Submodule R (Fin m → R)) := by
  let b := Module.finBasis (ResidueField R) (ResidueField R ⊗[R] M)
  choose f hf using fun i ↦
    TensorProduct.mk_surjective R M (ResidueField R) residue_surjective (b i)
  refine ⟨_, Fintype.linearCombination R f, ?_, fun x hx ↦ ?_⟩
  · rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact span_eq_top_of_tmul_eq_basis f b hf
  have h (i) : x i ∈ maximalIdeal R := by
    have hx0 : ∑ i, residue R (x i) • b i = 0 := by
      have := congrArg (TensorProduct.mk R (ResidueField R) M 1) (LinearMap.mem_ker.mp hx)
      rw [Fintype.linearCombination_apply, map_sum, map_zero] at this
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans this
      rw [map_smul, hf]
      exact algebraMap_smul (ResidueField R) (x i) (b i)
    exact (residue_eq_zero_iff _).mp
      (Fintype.linearIndependent_iff.mp b.linearIndependent _ hx0 i)
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun i _ ↦ ?_
  rw [← mul_one (x i), ← smul_eq_mul, Pi.single_smul]
  exact Submodule.smul_mem_smul (h i) trivial

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- The successive kernels of the minimal covers of a finite module. -/
private noncomputable def minimalSyzygy (M : FGModuleCat.{u} R) : ℕ → FGModuleCat.{u} R
  | 0 => M
  | n + 1 => FGModuleCat.of R (LinearMap.ker
      (Module.exists_surjective_ker_le_maximalIdeal_smul_top R
        (minimalSyzygy M n)).choose_spec.choose)

/-- The rank of the minimal cover of the `n`-th syzygy. -/
private noncomputable def minimalRank (M : FGModuleCat.{u} R) (n : ℕ) : ℕ :=
  (Module.exists_surjective_ker_le_maximalIdeal_smul_top R (minimalSyzygy M n)).choose

/-- The minimal cover of the `n`-th syzygy. -/
private noncomputable def minimalCover (M : FGModuleCat.{u} R) (n : ℕ) :
    (Fin (minimalRank M n) → R) →ₗ[R] minimalSyzygy M n :=
  (Module.exists_surjective_ker_le_maximalIdeal_smul_top R (minimalSyzygy M n)).choose_spec.choose

private theorem minimalCover_surjective (M : FGModuleCat.{u} R) (n : ℕ) :
    Function.Surjective (minimalCover M n) :=
  (Module.exists_surjective_ker_le_maximalIdeal_smul_top R
    (minimalSyzygy M n)).choose_spec.choose_spec.1

private theorem ker_minimalCover_le (M : FGModuleCat.{u} R) (n : ℕ) :
    LinearMap.ker (minimalCover M n) ≤ maximalIdeal R • ⊤ :=
  (Module.exists_surjective_ker_le_maximalIdeal_smul_top R
    (minimalSyzygy M n)).choose_spec.choose_spec.2

/-- The differential of the minimal resolution. -/
private noncomputable def minimalDifferential (M : FGModuleCat.{u} R) (n : ℕ) :
    (Fin (minimalRank M (n + 1)) → R) →ₗ[R] (Fin (minimalRank M n) → R) :=
  (LinearMap.ker (minimalCover M n)).subtype ∘ₗ minimalCover M (n + 1)

private theorem range_minimalDifferential (M : FGModuleCat.{u} R) (n : ℕ) :
    LinearMap.range (minimalDifferential M n) = LinearMap.ker (minimalCover M n) :=
  (LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (minimalCover_surjective M (n + 1)))).trans
      (Submodule.range_subtype _)

private theorem ker_minimalDifferential (M : FGModuleCat.{u} R) (n : ℕ) :
    LinearMap.ker (minimalDifferential M n) = LinearMap.ker (minimalCover M (n + 1)) :=
  LinearMap.ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype _)

private theorem exact_minimalDifferential (M : FGModuleCat.{u} R) (n : ℕ) :
    Function.Exact (minimalDifferential M (n + 1)) (minimalDifferential M n) :=
  LinearMap.exact_iff.mpr
    ((ker_minimalDifferential M n).trans (range_minimalDifferential M (n + 1)).symm)

/-- The complex of the successive minimal covers. -/
private noncomputable def minimalComplex (M : FGModuleCat.{u} R) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (Fin (minimalRank M n) → R))
    (fun n ↦ ModuleCat.ofHom (minimalDifferential M n)) fun n ↦
      ModuleCat.hom_ext (exact_minimalDifferential M n).linearMap_comp_eq_zero

private theorem minimalComplex_d (M : FGModuleCat.{u} R) (n : ℕ) :
    (minimalComplex M).d (n + 1) n = ModuleCat.ofHom (minimalDifferential M n) :=
  ChainComplex.of_d (fun n ↦ ModuleCat.of R (Fin (minimalRank M n) → R))
    (fun n ↦ ModuleCat.ofHom (minimalDifferential M n)) n

private theorem minimalComplex_exactAt_succ (M : FGModuleCat.{u} R) (n : ℕ) :
    (minimalComplex M).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change Function.Exact ((minimalComplex M).d (n + 2) (n + 1)) ((minimalComplex M).d (n + 1) n)
  rw [minimalComplex_d, minimalComplex_d]
  exact exact_minimalDifferential M n

/-- The augmentation of the minimal resolution. -/
private noncomputable def minimalAugmentation (M : FGModuleCat.{u} R) :
    minimalComplex M ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj M.obj :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom (minimalCover M 0), by
    rw [minimalComplex_d]
    exact ModuleCat.hom_ext (LinearMap.range_le_ker_iff.mp (range_minimalDifferential M 0).le)⟩

private theorem minimalAugmentation_f_zero (M : FGModuleCat.{u} R) :
    (minimalAugmentation M).f 0 = ModuleCat.ofHom (minimalCover M 0) :=
  (ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _)

private theorem quasiIsoAt_zero_minimalAugmentation (M : FGModuleCat.{u} R) :
    QuasiIsoAt (minimalAugmentation M) 0 := by
  rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
  have hw : ModuleCat.ofHom (minimalDifferential M 0) ≫ ModuleCat.ofHom (minimalCover M 0) = 0 :=
    ModuleCat.hom_ext (LinearMap.range_le_ker_iff.mp (range_minimalDifferential M 0).le)
  refine (ShortComplex.exact_and_epi_g_iff_of_iso (S₂ := ShortComplex.mk _ _ hw)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_)).2 ⟨?_, ?_⟩
  · exact (Category.id_comp _).trans ((minimalComplex_d M 0).symm.trans (Category.comp_id _).symm)
  · exact (Category.id_comp _).trans
      ((minimalAugmentation_f_zero M).symm.trans (Category.comp_id _).symm)
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact LinearMap.exact_iff.mpr (range_minimalDifferential M 0).symm
  · exact (ModuleCat.epi_iff_surjective _).mpr (minimalCover_surjective M 0)

/-- **Minimal free resolutions.**  A finite module `M` over a Noetherian local ring
$(R, \mathfrak m)$ has a resolution $F$ by finite free modules with
$\partial(F) \subseteq \mathfrak m F$. -/
theorem exists_projectiveResolution_range_le_smul_top (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    ∃ P : ProjectiveResolution (ModuleCat.of R M),
      (∀ n, Module.Free R (P.complex.X n) ∧ Module.Finite R (P.complex.X n)) ∧
        ∀ n, LinearMap.range (P.complex.d (n + 1) n).hom ≤
          maximalIdeal R • (⊤ : Submodule R (P.complex.X n)) := by
  let N := FGModuleCat.of R M
  have hfin (n) : Module.Finite R ((minimalComplex N).X n) :=
    inferInstanceAs (Module.Finite R (Fin (minimalRank N n) → R))
  have hfree (n) : Module.Free R ((minimalComplex N).X n) :=
    inferInstanceAs (Module.Free R (Fin (minimalRank N n) → R))
  refine ⟨{ complex := minimalComplex N
            projective := fun n ↦ inferInstance
            π := minimalAugmentation N
            quasiIso := ⟨fun n ↦ ?_⟩ }, fun n ↦ ⟨hfree n, hfin n⟩, fun n ↦ ?_⟩
  · cases n with
    | zero => exact quasiIsoAt_zero_minimalAugmentation N
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)]
      exact minimalComplex_exactAt_succ N n
  · rw [minimalComplex_d]
    exact (range_minimalDifferential N n).le.trans (ker_minimalCover_le N n)

end IsLocalRing
