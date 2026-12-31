/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ThickeningAffineFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.MoreOnMorphisms.Thickenings

/-!
# Ideal sheaves with full support

## Main results

* `DCAG.Thickenings.exists_pow_eq_bot_of_fg_of_support_eq_top`: on a quasi-compact scheme, an ideal
  sheaf with full support and finitely generated ideals is nilpotent.
* `DCAG.Thickenings.IsThickening.support_ker_eq_top`: the ideal sheaf of a thickening has full
  support.

## References

* [Stacks Project, Tag 04EX](https://stacks.math.columbia.edu/tag/04EX)
* [Stacks Project, Tag 06AD](https://stacks.math.columbia.edu/tag/06AD)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.Thickenings

variable {X X' : Scheme.{u}}

/-- On a quasi-compact scheme, an ideal sheaf with full support and finitely generated ideals is
nilpotent. -/
theorem exists_pow_eq_bot_of_fg_of_support_eq_top [CompactSpace X] {J : X.IdealSheafData}
    (hfg : ∀ U : X.affineOpens, (J.ideal U).FG) (hJ : J.support = ⊤) :
    ∃ n : ℕ, J ^ (n + 1) = ⊥ := by
  have hnil : J ≤ X.nilradical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_top]
    exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp hJ.ge
  have hpow : ∀ U : X.affineOpens, ∃ n : ℕ, (J.ideal U) ^ (n + 1) = ⊥ := by
    intro U
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
      (J := (⊥ : Ideal Γ(X, U.1))) (Scheme.IdealSheafData.le_def.mp hnil U) (hfg U)
    exact ⟨n, le_bot_iff.mp ((Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn)⟩
  choose n hn using hpow
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens ↦ (U.1 : Set X))
    (fun U ↦ U.1.2) fun x _ ↦ by
      obtain ⟨U, hU⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
      exact Set.mem_iUnion.mpr ⟨U, hU⟩
  refine ⟨s.sup n, Scheme.IdealSheafData.ext_of_iSup_eq_top (fun U : s ↦ U.1) ?_ fun U ↦ ?_⟩
  · refine top_le_iff.mp fun x _ ↦ ?_
    obtain ⟨U, hU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨U, hU.1⟩, hU.2⟩
  · simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.IdealSheafData.ideal_bot,
      Pi.bot_apply]
    exact le_bot_iff.mp (((Ideal.pow_le_pow_right
      (Nat.succ_le_succ (Finset.le_sup U.2))).trans (hn U.1).le))

/-- The ideal sheaf of a thickening has full support. -/
theorem IsThickening.support_ker_eq_top {i : X ⟶ X'} (hi : IsThickening i) :
    i.ker.support = ⊤ := by
  have := hi.1
  have h := i.support_ker
  refine TopologicalSpace.Closeds.ext ?_
  rw [h, Set.range_eq_univ.mpr hi.2, closure_univ, Closeds.coe_top]

end DCAG.Thickenings
