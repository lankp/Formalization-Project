/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Resolution/Existence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.Tags.StacksAttribute

/-!
# Resolutions by finite free modules

## Main definitions

* `FreeResolutionData`: an augmented complex `⋯ → F 1 → F 0 → M` of `R`-modules.

## Main results

* `exists_finite_free_resolution`: a finite module over a Noetherian ring has a resolution by finite
  free modules.

## References

* [Stacks Project, Tag 00LP](https://stacks.math.columbia.edu/tag/00LP)
-/

@[expose] public section

universe u v

/-- A sequence `⋯ → F 2 → F 1 → F 0 → M` of `R`-modules and linear maps `d n : F (n + 1) → F n` and
`ε : F 0 → M`. -/
structure FreeResolutionData (R : Type u) [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] where
  /-- The modules of the resolution. -/
  F : ℕ → Type v
  /-- Each `F n` is an additive commutative group. -/
  instAddCommGroup : ∀ n, AddCommGroup (F n)
  /-- Each `F n` is an `R`-module. -/
  instModule : ∀ n, Module R (F n)
  /-- The differentials `d n : F (n+1) → F n`. -/
  d : ∀ n, F (n + 1) →ₗ[R] F n
  /-- The augmentation `ε : F 0 → M`. -/
  ε : F 0 →ₗ[R] M

attribute [instance] FreeResolutionData.instAddCommGroup FreeResolutionData.instModule

namespace FreeResolutionData

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The composite of any two consecutive maps is zero. -/
def IsComplex (P : FreeResolutionData R M) : Prop :=
  P.ε.comp (P.d 0) = 0 ∧ ∀ n, (P.d n).comp (P.d (n + 1)) = 0

/-- The sequence `⋯ → F 1 → F 0 → M → 0` is exact. -/
@[ega "IV 2.1.10"]
def IsExact (P : FreeResolutionData R M) : Prop :=
  Function.Surjective P.ε ∧
  LinearMap.range (P.d 0) = LinearMap.ker P.ε ∧
  ∀ n, LinearMap.range (P.d (n + 1)) = LinearMap.ker (P.d n)

/-- Every `F n` is a finite module. -/
def IsFinite (P : FreeResolutionData R M) : Prop :=
  ∀ n, Module.Finite R (P.F n)

/-- Every `F n` is a finite free module. -/
def IsFiniteFree (P : FreeResolutionData R M) : Prop :=
  ∀ n, Module.Free R (P.F n) ∧ Module.Finite R (P.F n)

end FreeResolutionData

/-- **Stacks 00LP (2).** A finite module `M` over a Noetherian ring `R` has an exact sequence
`⋯ → F₂ → F₁ → F₀ → M → 0` with every `Fᵢ` finite free. -/
@[stacks 00LP "(2)",
  ega "0 11.9.2" "special case",
  ega "IV 12.3.2" "(i), special case",
  sga "2 VIII 1.2" "partial",
  sga "4 IX 2.3" "partial",
  sga "6 VI 1.6" "partial"]
theorem exists_finite_free_resolution
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ P : FreeResolutionData R M, P.IsExact ∧ P.IsFiniteFree := by
  have hcov (n : ℕ) (K : Submodule R (Fin n → R)) :
      ∃ (m : ℕ) (f : (Fin m → R) →ₗ[R] (Fin n → R)), LinearMap.range f = K := by
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R K
    exact ⟨m, K.subtype ∘ₗ f, by simp [LinearMap.range_comp, LinearMap.range_eq_top.2 hf]⟩
  choose m f hf using hcov
  obtain ⟨n, ε, hε⟩ := Module.Finite.exists_fin' R M
  let K : ℕ → Σ n, Submodule R (Fin n → R) :=
    fun i ↦ i.rec ⟨n, LinearMap.ker ε⟩ fun _ K ↦ ⟨m K.1 K.2, LinearMap.ker (f K.1 K.2)⟩
  exact ⟨⟨fun i ↦ Fin (K i).1 → R, inferInstance, inferInstance, fun i ↦ f (K i).1 (K i).2, ε⟩,
    ⟨hε, hf n _, fun i ↦ hf (K (i + 1)).1 (K (i + 1)).2⟩, fun i ↦ ⟨inferInstance, inferInstance⟩⟩
