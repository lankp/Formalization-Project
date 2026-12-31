/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFreeRank/Module.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Preliminaries.MoreOnAlgebra.Fitting.Rank

/-!
# Base change of finite locally free modules of a given rank

## Main results

* `Module.IsFiniteLocallyFreeOfRank.of_linearEquiv`: being finite locally free of rank `d` is
  invariant under linear equivalences.
* `Module.IsFiniteLocallyFreeOfRank.baseChange`: it is preserved by base change.  By
  `Module.finiteLocallyFreeOfRank_fittingIdeal_tfae` it is a condition on Fitting ideals, which
  commute with base change.

## References

* [Stacks Project, Tag 07ZD](https://stacks.math.columbia.edu/tag/07ZD)
-/

public section

open TensorProduct

universe u v w

/-- Being finite locally free of rank `d` is invariant under linear equivalences. -/
theorem Module.IsFiniteLocallyFreeOfRank.of_linearEquiv {R : Type u} [CommRing R]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) {d : ℕ} (h : Module.IsFiniteLocallyFreeOfRank R M d) :
    Module.IsFiniteLocallyFreeOfRank R N d := by
  obtain ⟨ι, f, hspan, hbasis⟩ := h
  refine ⟨ι, f, hspan, fun i ↦ ?_⟩
  let S := Submonoid.powers (f i)
  let eLoc : LocalizedModule S M ≃ₗ[Localization S] LocalizedModule S N :=
    LinearEquiv.ofBijective (LocalizedModule.map S e.toLinearMap)
      ⟨LocalizedModule.map_injective S e.toLinearMap e.injective,
        LocalizedModule.map_surjective S e.toLinearMap e.surjective⟩
  exact ⟨(hbasis i).some.map eLoc⟩

/-- Being finite locally free of rank `d` is preserved by base change. -/
theorem Module.IsFiniteLocallyFreeOfRank.baseChange {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (S : Type w) [CommRing S] [Algebra R S] {d : ℕ}
    (h : Module.IsFiniteLocallyFreeOfRank R M d) :
    Module.IsFiniteLocallyFreeOfRank S (TensorProduct R S M) d := by
  have hbc (k : ℕ) : Module.fittingIdeal (R := S) (M := TensorProduct R S M) (k : ℤ) =
      Ideal.map (algebraMap R S) (Module.fittingIdeal (R := R) (M := M) (k : ℤ)) :=
    (Module.fittingIdeal_basic_properties.{u, v, v, w} (R := R) (M := M)).2.2.1 S k
  obtain ⟨hprev, htop⟩ := (Module.finiteLocallyFreeOfRank_fittingIdeal_tfae
    (R := R) (M := M) d).out 1 2 |>.mp h
  refine ((Module.finiteLocallyFreeOfRank_fittingIdeal_tfae (R := S) (M := TensorProduct R S M)
    d).out
    2 1).mp (And.intro ?_ (by rw [hbc d, htop, Ideal.map_top]))
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Module.fittingIdeal]
  · have hindex : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by lia
    rw [hindex] at hprev ⊢
    rw [hbc (d - 1), hprev, Ideal.map_bot]
