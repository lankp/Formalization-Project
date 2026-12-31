/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/InjectiveOfLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Localization.Defs

/-!
# Injective maps out of a localization

## Main results

* `injective_of_isLocalization_of_injective`: let `S` be a localization of `R` and `R → T`
  injective. Then a compatible map `S → T` is injective.
-/

@[expose] public section

/-- A ring map out of a localization `S` of `R` that is compatible with `R → T` is injective as
soon as `R → T` is. -/
theorem injective_of_isLocalization_of_injective {R S T : Type*} [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] {M : Submonoid R}
    [IsLocalization M S] (g : S →+* T)
    (hg : ∀ x : R, g (algebraMap R S x) = algebraMap R T x)
    (hinj : Function.Injective (algebraMap R T)) : Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective M z
  have hx : algebraMap R T x = 0 := by
    rw [← hg, ← IsLocalization.mk'_spec S x y, map_mul, hz, zero_mul]
  have hx0 : x = 0 := hinj (by rw [map_zero]; exact hx)
  simp [hx0]
