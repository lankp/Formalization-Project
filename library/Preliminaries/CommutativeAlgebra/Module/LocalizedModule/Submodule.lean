/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/Algebra/Module/LocalizedModule/Submodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Preliminaries.Tags.StacksAttribute

/-! ## Submodules of localized modules -/

@[expose] public section

add_to_stacks 02C8 localizedQuotientEquiv

variable {R : Type*} (S : Type*) {M N : Type*} [CommSemiring R] [CommSemiring S]
  [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Algebra R S]
  [Module S N] [IsScalarTower R S N] (p : Submonoid R) [IsLocalization p S]
  (f : M →ₗ[R] N) [IsLocalizedModule p f]

namespace Submodule

/-- The localization of a submodule `M'` is the whole localized module if and only if every element
of `M` has a multiple in `M'` by an element of `p`. -/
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

/-- The localization of a submodule `M'`, as an `S`-module, is the whole localized module if and
only if every element of `M` has a multiple in `M'` by an element of `p`. -/
theorem localized'_eq_top_iff (M' : Submodule R M) :
    M'.localized' S p f = ⊤ ↔ ∀ m : M, ∃ t : p, (t : R) • m ∈ M' := by
  rw [← Submodule.restrictScalars_eq_top_iff (S := R), restrictScalars_localized',
    localized₀_eq_top_iff]

/-- A subset of `M` generates the localized module if and only if every element of `M` has a
multiple in its span by an element of `p`. -/
theorem span_image_eq_top_iff (t : Set M) :
    span S (f '' t) = ⊤ ↔ ∀ m : M, ∃ x : p, (x : R) • m ∈ span R t := by
  rw [← localized'_span S p f t, localized'_eq_top_iff]

end Submodule
