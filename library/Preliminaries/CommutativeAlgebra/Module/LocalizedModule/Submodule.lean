/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/Algebra/Module/LocalizedModule/Submodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Preliminaries.Tags.StacksAttribute

/-! ## Submodules of localized modules -/
add_to_stacks 02C8 localizedQuotientEquiv

@[expose] public section

variable {R : Type*} (S : Type*) {M N : Type*} [CommSemiring R] [CommSemiring S]
  [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Algebra R S]
  [Module S N] [IsScalarTower R S N] (p : Submonoid R) [IsLocalization p S]
  (f : M →ₗ[R] N) [IsLocalizedModule p f]

namespace Submodule

section EqTop

/-! ### When a submodule localizes to everything

`Submodule.localized₀_top` says `⊤` localizes to `⊤`. The converse question — which submodules
localize to `⊤` — has the expected answer: exactly those that every element of `M` can be pushed
into by some element of the submonoid. The immediate consequence is that localizing at a *larger*
submonoid preserves the property, which is what lets a spanning set of one localization be read
as a spanning set of a bigger one.
-/

/-- `M'` localizes onto everything exactly when every element of `M` is carried into `M'` by some
element of `p`.

The forward direction is the interesting one: `f m` lies in `M'.localized₀ p f`, so it is
`mk' f n u` with `n ∈ M'`; clearing the denominator gives `f (u • m) = f n`, and
`IsLocalizedModule.exists_of_eq` supplies the further `c ∈ p` making `(c * u) • m = c • n` hold
already in `M`. -/
theorem localized₀_eq_top_iff (M' : Submodule R M) :
    M'.localized₀ p f = ⊤ ↔ ∀ m : M, ∃ t : p, (t : R) • m ∈ M' := by
  constructor
  · intro h m
    obtain ⟨n, hn, u, hu⟩ : f m ∈ M'.localized₀ p f := h ▸ Submodule.mem_top
    have hum : f ((u : R) • m) = f n := by
      rw [map_smul, ← hu]; exact IsLocalizedModule.mk'_cancel' f n u
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := p) (f := f) hum
    exact ⟨c * u, by rw [Submonoid.coe_mul, mul_smul]; exact hc ▸ M'.smul_mem c hn⟩
  · intro h
    rw [eq_top_iff]
    rintro x -
    obtain ⟨⟨m, u⟩, rfl⟩ := IsLocalizedModule.mk'_surjective p f x
    obtain ⟨t, ht⟩ := h m
    exact ⟨(t : R) • m, ht, t * u, IsLocalizedModule.mk'_cancel_left f m t u⟩

/-- The `localized'` form of `localized₀_eq_top_iff`. -/
theorem localized'_eq_top_iff (M' : Submodule R M) :
    M'.localized' S p f = ⊤ ↔ ∀ m : M, ∃ t : p, (t : R) • m ∈ M' := by
  rw [← Submodule.restrictScalars_eq_top_iff (S := R), restrictScalars_localized',
    localized₀_eq_top_iff]

/-- The span-level face of `localized'_eq_top_iff`: a set spans the localization exactly when
every element of `M` is carried into its `R`-span by some element of `p`.

This is the form that travels, because the right-hand side mentions neither the localized ring
nor the localization map — so a span statement about one localization can be moved to another
just by rewriting through it in both directions. -/
theorem span_image_eq_top_iff (t : Set M) :
    span S (f '' t) = ⊤ ↔ ∀ m : M, ∃ x : p, (x : R) • m ∈ span R t := by
  rw [← localized'_span S p f t, localized'_eq_top_iff]

end EqTop

end Submodule
