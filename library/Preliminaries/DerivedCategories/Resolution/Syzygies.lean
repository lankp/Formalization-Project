/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Resolution/Syzygies.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Existence

/-!
# The syzygies of a resolution

Let `P` be an augmented complex `⋯ → F₂ → F₁ → F₀ → M → 0` of modules. Its syzygies are `K₀ = M` and
`Kₙ₊₁ = ker (Fₙ → Kₙ)`. If `P` is exact, the sequences `0 → Kₙ₊₁ → Fₙ → Kₙ → 0` are short exact.

## Main definitions

* `FreeResolutionData.syzygy`, with the maps `FreeResolutionData.syzygyIncl` and
  `FreeResolutionData.syzygyProj` of the short exact sequence.

## Main results

* `FreeResolutionData.injective_syzygyIncl`, `FreeResolutionData.exact_syzygy`,
  `FreeResolutionData.surjective_syzygyProj`: the sequence is short exact.
* `FreeResolutionData.finite_syzygy`: over a Noetherian ring, the syzygies of a resolution of a
  finite module by finite modules are finite.

## References

* [Stacks Project, Tag 00LP](https://stacks.math.columbia.edu/tag/00LP)
* [Stacks Project, Tag 00RC](https://stacks.math.columbia.edu/tag/00RC)

## Tags

resolution, syzygy, short exact sequence, dimension shifting
-/

@[expose] public section

universe u v

namespace FreeResolutionData

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  (P : FreeResolutionData R M)

/-- The target of the `n`-th augmented differential: `M` for `n = 0` and `F (n-1)` after that. -/
protected def target : ℕ → Type v
  | 0 => M
  | (m + 1) => P.F m

/-- The additive group structure on `P.target n`, that of `M` or of `F (n-1)`. -/
@[instance_reducible] protected def instAddCommGroupTarget : ∀ n, AddCommGroup (P.target n)
  | 0 => inferInstanceAs (AddCommGroup M)
  | (m + 1) => inferInstanceAs (AddCommGroup (P.F m))

attribute [instance] FreeResolutionData.instAddCommGroupTarget

/-- The `R`-module structure on `P.target n`, that of `M` or of `F (n-1)`. -/
@[instance_reducible] protected def instModuleTarget : ∀ n, Module R (P.target n)
  | 0 => inferInstanceAs (Module R M)
  | (m + 1) => inferInstanceAs (Module R (P.F m))

attribute [instance] FreeResolutionData.instModuleTarget

/-- The augmented differentials of the resolution: the augmentation `ε : F 0 → M` at `n = 0` and
the differential `d (n-1) : F n → F (n-1)` after that. -/
protected def delta : ∀ n, P.F n →ₗ[R] P.target n
  | 0 => P.ε
  | (m + 1) => P.d m

/-- The `0`-th augmented differential is the augmentation `ε`. -/
@[simp] theorem delta_zero : P.delta 0 = P.ε := rfl

/-- The `(m+1)`-st augmented differential is the differential `d m`. -/
@[simp] theorem delta_succ (m : ℕ) : P.delta (m + 1) = P.d m := rfl

/-- Consecutive augmented differentials compose to zero. -/
theorem IsComplex.delta_comp_delta {P : FreeResolutionData R M} (h : P.IsComplex) (m : ℕ) :
    (P.delta m).comp (P.delta (m + 1)) = 0 := by
  cases m with
  | zero => exact h.1
  | succ k => exact h.2 k

/-- Exactness of the resolution, read along the augmented differentials. -/
theorem IsExact.range_delta_succ {P : FreeResolutionData R M} (h : P.IsExact) (m : ℕ) :
    LinearMap.range (P.delta (m + 1)) = LinearMap.ker (P.delta m) := by
  cases m with
  | zero => exact h.2.1
  | succ k => exact h.2.2 k

/-- An exact resolution is a complex. -/
theorem IsExact.isComplex {P : FreeResolutionData R M} (h : P.IsExact) : P.IsComplex :=
  have h₀ := fun m ↦ LinearMap.range_le_ker_iff.mp (h.range_delta_succ m).le
  ⟨h₀ 0, fun n ↦ h₀ (n + 1)⟩

/-- The syzygies of the resolution: `syzygy 0` is `M` itself, and `syzygy (n+1)` is the kernel of
the `n`-th augmented differential, a submodule of `F n`. -/
protected def syzygy : ℕ → Type v
  | 0 => M
  | (m + 1) => LinearMap.ker (P.delta m)

/-- The additive group structure on `P.syzygy n`, that of `M` or of the submodule
`ker (δ (n-1))`. -/
@[instance_reducible] protected def instAddCommGroupSyzygy : ∀ n, AddCommGroup (P.syzygy n)
  | 0 => inferInstanceAs (AddCommGroup M)
  | (m + 1) => inferInstanceAs (AddCommGroup (LinearMap.ker (P.delta m)))

attribute [instance] FreeResolutionData.instAddCommGroupSyzygy

/-- The `R`-module structure on `P.syzygy n`, that of `M` or of the submodule `ker (δ (n-1))`. -/
@[instance_reducible] protected def instModuleSyzygy : ∀ n, Module R (P.syzygy n)
  | 0 => inferInstanceAs (Module R M)
  | (m + 1) => inferInstanceAs (Module R (LinearMap.ker (P.delta m)))

attribute [instance] FreeResolutionData.instModuleSyzygy

/-- The inclusion `K (n+1) → F n` of the `(n+1)`-st syzygy. -/
protected def syzygyIncl (n : ℕ) : P.syzygy (n + 1) →ₗ[R] P.F n :=
  (LinearMap.ker (P.delta n)).subtype

/-- The inclusion `K (n+1) → F n` is injective. -/
theorem injective_syzygyIncl (n : ℕ) : Function.Injective (P.syzygyIncl n) :=
  Subtype.val_injective

/-- The range of the inclusion `K (n+1) → F n` is the kernel of the `n`-th augmented
differential. -/
theorem range_syzygyIncl (n : ℕ) :
    LinearMap.range (P.syzygyIncl n) = LinearMap.ker (P.delta n) :=
  Submodule.range_subtype _

/-- The projection `F n → K n` onto the `n`-th syzygy: the augmentation at `n = 0`, and the
corestriction of the `n`-th augmented differential to its image after that. -/
protected def syzygyProj (hc : P.IsComplex) : ∀ n, P.F n →ₗ[R] P.syzygy n
  | 0 => P.ε
  | (m + 1) => (P.delta (m + 1)).codRestrict (LinearMap.ker (P.delta m)) fun x ↦
      congrArg (fun f : P.F (m + 1) →ₗ[R] P.target m ↦ f x) (hc.delta_comp_delta m)

/-- The kernel of the projection `F n → K n` is the kernel of the `n`-th augmented
differential. -/
theorem ker_syzygyProj (hc : P.IsComplex) (n : ℕ) :
    LinearMap.ker (P.syzygyProj hc n) = LinearMap.ker (P.delta n) := by
  cases n with
  | zero => rfl
  | succ m => exact LinearMap.ker_codRestrict _ _ _

/-- For an augmented complex, the sequence `K (n+1) → F n → K n` is exact. -/
theorem exact_syzygy (hc : P.IsComplex) (n : ℕ) :
    Function.Exact (P.syzygyIncl n) (P.syzygyProj hc n) :=
  LinearMap.exact_iff.mpr ((P.ker_syzygyProj hc n).trans (P.range_syzygyIncl n).symm)

/-- For an exact resolution, the projection `F n → K n` is surjective. -/
theorem surjective_syzygyProj (h : P.IsExact) (n : ℕ) :
    Function.Surjective (P.syzygyProj h.isComplex n) := by
  cases n with
  | zero => exact h.1
  | succ m =>
    intro y
    obtain ⟨x, hx⟩ := (h.range_delta_succ m).ge y.2
    exact ⟨x, Subtype.ext hx⟩

/-- Over a Noetherian ring, the syzygies of a resolution of a finite module by finite modules are
finite. -/
theorem finite_syzygy [IsNoetherianRing R] [Module.Finite R M] (hfin : P.IsFinite) (n : ℕ) :
    Module.Finite R (P.syzygy n) := by
  cases n with
  | zero => exact inferInstanceAs (Module.Finite R M)
  | succ m =>
    have : Module.Finite R (P.F m) := hfin m
    have : IsNoetherian R (P.F m) := isNoetherian_of_isNoetherianRing_of_finite R (P.F m)
    exact inferInstanceAs (Module.Finite R (LinearMap.ker (P.delta m)))

end FreeResolutionData

end
