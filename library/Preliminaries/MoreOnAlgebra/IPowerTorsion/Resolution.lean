/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/IPowerTorsion/Resolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Exact.Basic
public import Preliminaries.MoreOnAlgebra.IPowerTorsion

/-!
# Resolutions of ideal-power torsion modules

Let `I` be an ideal of `R`.  An element of an `I`-power torsion module `M` is the image of `1` under
a map `R ⧸ I ^ n → M`.  All these maps together give a surjection from a direct sum onto `M`, whose
kernel is again `I`-power torsion.

## Main results

* `exists_directSum_quotient_resolution`: an `I`-power torsion module has a resolution by direct
  sums of modules `R ⧸ I ^ n` with `n > 0`.

## References

* [Stacks Project, Tag 05E8](https://stacks.math.columbia.edu/tag/05E8)
-/

public section

universe u v w

open scoped DirectSum

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- A direct sum of modules `R ⧸ I ^ n i` is `I`-power torsion. -/
private lemma isIPowerTorsion_directSum_quotient {ι : Type w} (n : ι → ℕ) :
    Module.IsIPowerTorsion R (⨁ i, R ⧸ I ^ n i) I := fun x ↦ by
  classical
  induction x using DirectSum.induction_on with
  | zero => exact ⟨1, one_pos, fun a _ ↦ smul_zero a⟩
  | of i x =>
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨n i + 1, (n i).succ_pos, fun a ha ↦ ?_⟩
    change a • DirectSum.lof R ι (fun i ↦ R ⧸ I ^ n i) i _ = 0
    rw [← map_smul, show a • Ideal.Quotient.mk (I ^ n i) x = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _
        (Ideal.pow_le_pow_right (n i).le_succ ha)), map_zero]
  | add x y hx hy =>
    obtain ⟨n, hn, hx⟩ := hx
    obtain ⟨m, -, hy⟩ := hy
    refine ⟨n + m, by lia, fun a ha ↦ ?_⟩
    rw [smul_add, hx a (Ideal.pow_le_pow_right (by lia) ha),
      hy a (Ideal.pow_le_pow_right (by lia) ha), add_zero]

section

variable {N : Type w} [AddCommGroup N] [Module R N] (hN : Module.IsIPowerTorsion R N I)

include hN in
private lemma exists_exponent :
    ∃ n : N → ℕ, ∀ x, 0 < n x ∧ I ^ n x ≤ LinearMap.ker (LinearMap.toSpanSingleton R N x) :=
  Classical.axiomOfChoice fun x ↦ hN x

/-- For each `x ∈ N` a positive power of `I` that annihilates `x`. -/
private noncomputable def exponent : N → ℕ := (exists_exponent hN).choose

private lemma exponent_spec (x : N) : 0 < exponent hN x ∧
    I ^ exponent hN x ≤ LinearMap.ker (LinearMap.toSpanSingleton R N x) :=
  (exists_exponent hN).choose_spec x

open scoped Classical in
/-- The map from the direct sum of the modules `R ⧸ I ^ exponent hN x`, `x ∈ N`, to `N` that sends
`1` in the summand of `x` to `x`. -/
private noncomputable def cover : (⨁ x, R ⧸ I ^ exponent hN x) →ₗ[R] N :=
  DirectSum.toModule R N N fun x ↦ (I ^ exponent hN x).liftQ (LinearMap.toSpanSingleton R N x)
    (exponent_spec hN x).2

open scoped Classical in
private lemma cover_surjective : Function.Surjective (cover hN) := fun x ↦
  ⟨DirectSum.lof R N _ x (Submodule.Quotient.mk 1),
    (DirectSum.toModule_lof R _ _).trans (one_smul R x)⟩

end

/-- An `I`-power torsion module, as an object of the category of modules. -/
private abbrev TorsionModule (I : Ideal R) :=
  {N : ModuleCat.{max u v} R // Module.IsIPowerTorsion R N I}

/-- The kernel of the surjection `cover`. -/
private noncomputable def TorsionModule.syzygy (N : TorsionModule.{u, v} I) :
    TorsionModule.{u, v} I :=
  ⟨.of R (LinearMap.ker (cover N.2)), fun x ↦ by
    obtain ⟨n, hn, hx⟩ := isIPowerTorsion_directSum_quotient.{u, max u v} (exponent N.2) x.1
    exact ⟨n, hn, fun a ha ↦ Subtype.ext (hx a ha)⟩⟩

/-- An `I`-power torsion module has a resolution whose terms are direct sums of quotients of the
ring by positive powers of `I`. -/
@[stacks 05E8]
theorem exists_directSum_quotient_resolution
    (R : Type u) [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M]
    (hM : Module.IsIPowerTorsion R M I) :
    ∃ (α : ℕ → Type (max u v)) (n : ∀ i, α i → ℕ),
      (∀ i a, 0 < n i a) ∧
        ∃ (d : ∀ i,
            DirectSum (α (i + 1)) (fun a ↦ R ⧸ I ^ n (i + 1) a) →ₗ[R]
              DirectSum (α i) (fun a ↦ R ⧸ I ^ n i a))
          (ε : DirectSum (α 0) (fun a ↦ R ⧸ I ^ n 0 a) →ₗ[R] M),
          Function.Surjective ε ∧ Function.Exact (d 0) ε ∧
            ∀ i, Function.Exact (d (i + 1)) (d i) := by
  let N₀ : TorsionModule.{u, v} I := ⟨.of R (ULift.{max u v} M), fun x ↦ by
    obtain ⟨n, hn, hx⟩ := hM x.down
    exact ⟨n, hn, fun a ha ↦ ULift.ext (hx a ha)⟩⟩
  let N (i : ℕ) : TorsionModule.{u, v} I := TorsionModule.syzygy^[i] N₀
  let e (i : ℕ) : (N (i + 1)).1 ≃ₗ[R] LinearMap.ker (cover (N i).2) :=
    LinearEquiv.cast (M := fun K : TorsionModule.{u, v} I ↦ K.1)
      (Function.iterate_succ_apply' TorsionModule.syzygy i N₀)
  let j (i : ℕ) := (LinearMap.ker (cover (N i).2)).subtype ∘ₗ (e i).toLinearMap
  have hj (i : ℕ) : Function.Injective (j i) := Subtype.val_injective.comp (e i).injective
  have hd (i : ℕ) : Function.Exact (j i ∘ₗ cover (N (i + 1)).2) (cover (N i).2) := by
    rw [(cover_surjective _).comp_exact_iff_exact, (e i).surjective.comp_exact_iff_exact]
    exact LinearMap.exact_subtype_ker_map _
  let ε : (⨁ x, R ⧸ I ^ exponent N₀.2 x) →ₗ[R] M :=
    ULift.moduleEquiv.toLinearMap ∘ₗ cover N₀.2
  have hε : Function.Surjective ε := ULift.down_surjective.comp (cover_surjective _)
  have hdε : Function.Exact (j 0 ∘ₗ cover (N 1).2) ε :=
    ULift.down_injective.comp_exact_iff_exact.mpr (hd 0)
  refine ⟨fun i ↦ (N i).1, fun i ↦ exponent (N i).2, fun i a ↦ (exponent_spec (N i).2 a).1,
    fun i ↦ j i ∘ₗ cover (N (i + 1)).2, ε, hε, hdε, fun i ↦ ?_⟩
  rw [(hj i).comp_exact_iff_exact]
  exact hd (i + 1)
