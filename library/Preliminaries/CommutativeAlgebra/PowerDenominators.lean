/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProductOfStructureSheavesNotQuasiCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Sequences of denominators in a localization

Let `t` be an element of a commutative ring `R`. The countable product of structure sheaves on
`Spec R` is not quasi-coherent if no equation `t^j = t^{j+1} b` holds in `R` ([Stacks, Tag 0GEU]):
its section with coordinates `1/t^n` over `D(t)` has no common denominator.

## Main results

* `DCAG.Duality.exists_pow_smul_eq_succ`: if a localization at the powers of `t` has a section with
  coordinates `e/t^n`, then `t^j • e = t^{j+1} • b` for some `j` and `b`.

## References

* [Stacks Project, Tag 0GEU](https://stacks.math.columbia.edu/tag/0GEU)
* [Stacks Project, Tag 0A9Q](https://stacks.math.columbia.edu/tag/0A9Q)
* [Stacks Project, Tag 0B6H](https://stacks.math.columbia.edu/tag/0B6H)
* [Stacks Project, Tag 01BD](https://stacks.math.columbia.edu/tag/01BD)
-/

@[expose] public noncomputable section

namespace DCAG.Duality

universe u

/-! ### The algebraic obstruction -/

/-- No single power of `t` clears infinitely many growing denominators. Let `t` be an element
of a commutative ring `R`, let `rU : A ⟶ B` be a localization of `R`-modules at the powers of
`t`, and let `rP : A' ⟶ B'` be another. Suppose given `R`-linear coordinate maps `qT n` and
`qD n` compatible with `rU` and `rP`, and suppose every sequence of elements of `B` is the
sequence of coordinates of an element of `B'`. Then for every `e : A` there are `j` and `b` with
`t^j • e = t^{j+1} • b`. -/
theorem exists_pow_smul_eq_succ
    {R : Type*} [CommRing R] (t : R)
    {A B A' B' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B']
    [Module R A] [Module R B] [Module R A'] [Module R B']
    {rU : A →ₗ[R] B} (hU : IsLocalizedModule (Submonoid.powers t) rU)
    {rP : A' →ₗ[R] B'} (hP : IsLocalizedModule (Submonoid.powers t) rP)
    (qT : ℕ → A' →ₗ[R] A) (qD : ℕ → B' →ₗ[R] B)
    (hnat : ∀ (n : ℕ) (x : A'), qD n (rP x) = rU (qT n x))
    (hsurj : Function.Surjective (fun (s : B') (n : ℕ) ↦ qD n s))
    (e : A) :
    ∃ (j : ℕ) (b : A), t ^ j • e = t ^ (j + 1) • b := by
  have := hU
  have := hP
  have hmem : ∀ n : ℕ, t ^ n ∈ Submonoid.powers t := fun n ↦ ⟨n, rfl⟩
  have hσ : ∀ n : ℕ, (t ^ n) • IsLocalizedModule.mk' rU e ⟨t ^ n, hmem n⟩ = rU e := fun n ↦
    IsLocalizedModule.mk'_cancel' rU e ⟨t ^ n, hmem n⟩
  obtain ⟨s, hs⟩ := hsurj (fun n ↦ IsLocalizedModule.mk' rU e ⟨t ^ n, hmem n⟩)
  obtain ⟨⟨a, c⟩, hac⟩ := IsLocalizedModule.surj (Submonoid.powers t) rP s
  obtain ⟨k, hk⟩ := c.2
  have hac' : (t ^ k) • s = rP a := by
    rw [show t ^ k = (c : R) from hk]; exact hac
  have h1 : (t ^ k) • qD (k + 1) s = rU (qT (k + 1) a) := by
    rw [← map_smul, hac', hnat]
  have h2 : qD (k + 1) s = IsLocalizedModule.mk' rU e ⟨t ^ (k + 1), hmem (k + 1)⟩ :=
    congrFun hs (k + 1)
  rw [h2] at h1
  have h3 : rU ((t ^ k) • e) = rU ((t ^ (k + 1)) • qT (k + 1) a) := by
    rw [map_smul, map_smul, ← h1, ← hσ (k + 1), smul_smul, smul_smul, mul_comm]
  obtain ⟨c', hc'⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers t) rU).mp h3
  obtain ⟨m, hm⟩ := c'.2
  refine ⟨m + k, qT (k + 1) a, ?_⟩
  have hc'' : (t ^ m) • ((t ^ k) • e) = (t ^ m) • ((t ^ (k + 1)) • qT (k + 1) a) := by
    rw [show t ^ m = (c' : R) from hm]; exact hc'
  rw [smul_smul, smul_smul, ← pow_add, ← pow_add] at hc''
  exact hc''

end DCAG.Duality
