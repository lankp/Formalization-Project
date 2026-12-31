/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/Finiteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TotallySplit

/-!
# Finiteness of a separated module with finite reduction

## Main results

* `Module.Finite.of_iInf_pow_smul_top_eq_bot_of_finite_quotient_smul_top`: over an `I`-adically
  complete ring `R`, an `I`-adically separated module `M` with `M ⧸ IM` finite is finite.

## References

* [Stacks Project, Tag 031D](https://stacks.math.columbia.edu/tag/031D)
-/

@[expose] public section

namespace DCAG.AdicCompletion.SeparatedFiniteness

open Function Submodule

/-- A module is `I`-adically Hausdorff precisely when its `I`-adic filtration has zero
intersection. The forward direction is `IsHausdorff.iInf_pow_smul`. -/
private theorem isHausdorff_iff_iInf_pow_smul_top_eq_bot {R : Type*} [CommRing R] {I : Ideal R}
    {M : Type*} [AddCommGroup M] [Module R M] :
    IsHausdorff I M ↔ ⨅ n : ℕ, I ^ n • (⊤ : Submodule R M) = ⊥ :=
  ⟨IsHausdorff.iInf_pow_smul, fun hsep ↦ ⟨fun x hx ↦ by
    simpa [hsep] using (Submodule.mem_iInf _).2 fun n ↦ SModEq.zero.1 (hx n)⟩⟩

/-- A finite product of `I`-adically precomplete modules is `I`-adically precomplete: adic
completion commutes with finite products, so `AdicCompletion.of` is surjective on the product as
soon as it is surjective on every factor. -/
private theorem isPrecomplete_pi {R : Type*} [CommRing R] {I : Ideal R} {ι : Type*} [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, IsPrecomplete I (M i)] : IsPrecomplete I (∀ i, M i) := by
  classical
  cases nonempty_fintype ι
  rw [← AdicCompletion.of_surjective_iff]
  intro y
  choose x hx using fun i ↦ AdicCompletion.of_surjective I (M i) (AdicCompletion.pi I M y i)
  refine ⟨x, (AdicCompletion.piEquivOfFintype I M).injective (funext fun i ↦ ?_)⟩
  simpa [AdicCompletion.pi, AdicCompletion.map_of] using hx i

/-- If the quotient `M ⧸ N` is a finite `R`-module, then some map from a finite free module to `M`
is surjective modulo `N`: a finite free module is projective, so a surjection `Rⁿ ↠ M ⧸ N` lifts
along `N.mkQ`. -/
theorem exists_surjective_mkQ_comp {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (N : Submodule R M) [Module.Finite R (M ⧸ N)] :
    ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), Surjective (N.mkQ ∘ₗ f) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R (M ⧸ N)
  obtain ⟨f, hf⟩ := Module.projective_lifting_property N.mkQ g N.mkQ_surjective
  exact ⟨n, f, hf ▸ hg⟩

/-- Let `R` be `I`-adically precomplete and let `M` be an `R`-module with `⋂ₙ IⁿM = 0`. If `M/IM` is
a finite `R/I`-module, then `M` is a finite `R`-module. -/
@[stacks 031D]
theorem _root_.Module.Finite.of_iInf_pow_smul_top_eq_bot_of_finite_quotient_smul_top
    {R : Type*} [CommRing R] (I : Ideal R) {M : Type*} [AddCommGroup M] [Module R M]
    [IsPrecomplete I R] (hsep : ⨅ n : ℕ, I ^ n • (⊤ : Submodule R M) = ⊥)
    (hfin : Module.Finite (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M))) :
    Module.Finite R M := by
  have : IsHausdorff I M := isHausdorff_iff_iInf_pow_smul_top_eq_bot.2 hsep
  have : Module.Finite R (M ⧸ I • (⊤ : Submodule R M)) := Module.Finite.trans (R ⧸ I) _
  obtain ⟨n, f, hf⟩ := exists_surjective_mkQ_comp (I • (⊤ : Submodule R M))
  have : IsPrecomplete I (Fin n → R) := isPrecomplete_pi
  exact .of_surjective f (surjective_of_mkQ_comp_surjective hf)

end DCAG.AdicCompletion.SeparatedFiniteness
