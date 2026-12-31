/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/UniformVanishing/CoverInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Preliminaries.CohomologyOfSheaves.Cohomology.UniformVanishing.SheafComparison

/-!
# Vanishing of the cohomology of a finite union

Let $(U_i)_{i \in J}$ be a finite family of open sets and $\mathcal G$ an abelian sheaf.  If
$H^p(\bigcap_{i \in s} U_i, \mathcal G) = 0$ for $p \geq \tau(s)$ and every nonempty $s$, then
$H^p(\bigcup_{i \in J} U_i, \mathcal G) = 0$ for $p \geq \max_{\emptyset \neq s \subseteq J}
(|s| + \tau(s) - 1)$.

## Main results

* `DCAG.Cohomology.UniformVanishing.isZero_sheafCohomology_finsetSup`: this statement.

## References

* [Stacks Project, Tag 01XI](https://stacks.math.columbia.edu/tag/01XI)
* [Stacks Project, Tag 071L](https://stacks.math.columbia.edu/tag/071L)
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Cohomology.UniformVanishing

/-- $\bigcap_{i \in s} (U_i \cap U_a) = \bigcap_{i \in s \cup \{a\}} U_i$ for $s \neq \emptyset$. -/
private theorem finsetInf_inf_eq_inf_insert {α ι : Type*} [Lattice α] [OrderTop α] [DecidableEq ι]
    (U : ι → α) (a : ι) {s : Finset ι} (hs : s.Nonempty) :
    s.inf (fun i ↦ U i ⊓ U a) = (insert a s).inf U := by
  refine Finset.inf_inf.trans ?_
  rw [Finset.inf_const hs, Finset.inf_insert, inf_comm]

/-- The bound for the subsets of $J \cup \{a\}$ which contain $a$. -/
private theorem card_add_le_of_insert {ι : Type*} [DecidableEq ι] {J : Finset ι} {a : ι}
    (ha : a ∉ J) {τ : Finset ι → ℕ} {d : ℕ}
    (hJ : ∀ s ⊆ insert a J, s.Nonempty → s.card + τ s - 1 ≤ d) {s : Finset ι} (hs : s ⊆ J) :
    s.card + τ (insert a s) ≤ d := by
  have h := hJ (insert a s) (Finset.insert_subset_insert a hs) ⟨a, by simp⟩
  rw [Finset.card_insert_of_notMem fun h ↦ ha (hs h)] at h
  lia

variable {T : Type u} [TopologicalSpace T]
  [HasSheafify (Opens.grothendieckTopology T) AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})]

/-- Suppose that $H^p(\bigcap_{i \in s} U_i, \mathcal G) = 0$ for every nonempty finite $s$ and
$p \geq \tau(s)$, and that $|s| + \tau(s) - 1 \leq d$ for every nonempty $s \subseteq J$.  Then
$H^p(\bigcup_{i \in J} U_i, \mathcal G) = 0$ for $p \geq d$. -/
theorem isZero_sheafCohomology_finsetSup
    (G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) {ι : Type*}
    (J : Finset ι) :
    ∀ (U : ι → Opens T) (τ : Finset ι → ℕ) (d : ℕ),
      (∀ s : Finset ι, s.Nonempty → ∀ p : ℕ, τ s ≤ p → IsZero (Sheaf.H' G p (s.inf U))) →
      (∀ s ⊆ J, s.Nonempty → s.card + τ s - 1 ≤ d) →
      ∀ p : ℕ, d ≤ p → IsZero (Sheaf.H' G p (J.sup U)) := by
  classical
  induction J using Finset.induction with
  | empty =>
    intro U τ d _ _ p _
    simpa using isZero_sheafCohomology_bot G p
  | @insert a J ha ih =>
    intro U τ d hτ hJ p hp
    have hbound {s : Finset ι} (hs : s ⊆ J) := card_add_le_of_insert ha hJ hs
    have hR : IsZero (Sheaf.H' G p (U a)) := by
      simpa using hτ {a} ⟨a, by simp⟩ p (by simpa using (hbound (Finset.empty_subset J)).trans hp)
    rw [Finset.sup_insert, sup_comm]
    rcases J.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simpa using hR
    have hd : 1 ≤ d := by
      have := hbound (Finset.singleton_subset_iff.2 hb)
      rw [Finset.card_singleton] at this
      lia
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
    refine isZero_sheafCohomology_sup G (J.sup U) (U a) q
      (ih U τ d hτ (fun s hs ↦ hJ s (hs.trans (Finset.subset_insert a J))) (q + 1) hp) hR ?_
    rw [Finset.sup_inf_distrib_right]
    refine ih (fun i ↦ U i ⊓ U a) (fun s ↦ τ (insert a s)) (d - 1) ?_ ?_ q (by lia)
    · intro s hs p hp
      rw [finsetInf_inf_eq_inf_insert U a hs]
      exact hτ (insert a s) ⟨a, by simp⟩ p hp
    · intro s hs _
      have := hbound hs
      lia

end DCAG.Cohomology.UniformVanishing

end
