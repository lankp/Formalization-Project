/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/Support.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# The dimension of the support of a module

## Main results

* `Module.support_self`: the support of a commutative ring over itself is its prime spectrum.
* `Module.supportDim_eq_ringKrullDim_of_support_eq_univ`: `dim Supp(M) = dim R` when
  `Supp(M) = Spec(R)`.
* `Module.exists_supportDim_eq_natCast`: over a Noetherian local ring `dim Supp(M)` is a natural
  number when `M` is nonzero.
-/

@[expose] public section

/-- The support of a commutative ring as a module over itself is its prime spectrum. -/
theorem Module.support_self (R : Type*) [CommRing R] : Module.support R R = Set.univ := by
  rw [Module.support_eq_zeroLocus, Module.annihilator_eq_bot.2 (inferInstance : FaithfulSMul R R),
    PrimeSpectrum.zeroLocus_bot]

/-- If `Supp(M) = Spec(R)`, then `dim Supp(M) = dim R`. -/
theorem Module.supportDim_eq_ringKrullDim_of_support_eq_univ {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] (hsupp : Module.support R M = Set.univ) :
    Module.supportDim R M = ringKrullDim R :=
  le_antisymm (Module.supportDim_le_ringKrullDim R M)
    (Order.krullDim_le_of_strictMono
      (fun p ↦ (⟨p, hsupp ▸ Set.mem_univ p⟩ : Module.support R M)) fun _ _ lt ↦ lt)

/-- Over a Noetherian local ring, the dimension of the support of a nonzero module is a natural
number. -/
theorem Module.exists_supportDim_eq_natCast (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (M : Type*) [AddCommGroup M] [Module R M] [Nontrivial M] :
    ∃ e : ℕ, Module.supportDim R M = ((e : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.1 (Module.supportDim_ne_bot_of_nontrivial R M)
  have hy' : y ≠ ⊤ := fun h ↦ (Module.supportDim_le_ringKrullDim R M).not_gt <| by
    rw [← hy, h]; exact ringKrullDim_lt_top
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.1 hy'
  exact ⟨d, hy.symm⟩
