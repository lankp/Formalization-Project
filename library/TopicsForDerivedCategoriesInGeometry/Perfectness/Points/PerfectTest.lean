/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.SectionsAtPoint
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Points.DualSupport

/-!
# Testing supports with perfect complexes supported at closed points

Whether a closed point lies in the support of a bounded complex with coherent cohomology is decided
by the morphisms from perfect complexes supported at that point.

## Main results

* `DCAG.AlgebraicSpace.mem_supp_iff_exists_hom_shift_ne_zero`: [Lan26k, Lemma 4.1 (2)], a
  closed point `x` lies in the support of `Q` in `D^b_{coh}(X)` if and only if a perfect object with
  support `{x}` has a nonzero morphism to a shift of `Q`.
* `DCAG.AlgebraicSpace.exists_isClosedPt_and_hom_shift_ne_zero`: [Lan26k, Lemma 4.1 (3)],
  perfect objects supported at the closed points detect the nonzero objects of `D^b_{coh}(X)`.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 4.1.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
  CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat
  CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-- Let `x` be a closed point of a Noetherian algebraic space `X` and `P` a perfect object such that
$P^\vee \otimes^{\mathbf L} Q$ is a bounded complex with coherent cohomology supported at `x`.
There is a nonzero morphism `P ⟶ Q[j]` if and only if $H^j(P^\vee \otimes^{\mathbf L} Q)$ is not
zero. -/
private lemma exists_hom_shift_ne_zero_iff (hX : IsNoetherianSpace X) {x : Pts X}
    (hx : IsClosedPt x) {P : D B S hS X} (hP : Perf X P) {Q : D B S hS X}
    (hCx : DbCohSupported X {x} (tensorObj (dual P) Q)) (j : ℤ) :
    (∃ f : P ⟶ Q⟦j⟧, f ≠ 0) ↔
      ¬ IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj
        (tensorObj (dual P) Q)) := by
  obtain ⟨e⟩ := nonempty_hom_structureObj_shift_equiv hX hx hCx j
  have h1 : (∃ f : P ⟶ Q⟦j⟧, f ≠ 0) ↔ ¬ Subsingleton (P ⟶ Q⟦j⟧) :=
    ⟨fun ⟨f, hf⟩ h ↦ hf (Subsingleton.elim _ _), fun h ↦ by
      by_contra h'
      push Not at h'
      exact h ⟨fun f g ↦ (h' f).trans (h' g).symm⟩⟩
  rw [h1, not_iff_not, ((homShiftEquivDualTensor hP Q j).trans e.toEquiv).subsingleton_congr]
  constructor
  · intro h
    by_contra h0
    exact (isZero_rightDerived_and_not_isZero_globalSections hX hx
      (((dbCoh_iff_of_isNoetherian hX _).1 hCx.1).2 j)
      ((Set.subset_iUnion _ j).trans hCx.2)).2 h0 (AddCommGrpCat.isZero_iff_subsingleton.2 h)
  · intro h
    exact AddCommGrpCat.subsingleton_of_isZero ((globalSectionsAb B S hS X).map_isZero h)

/-- **Lemma 4.1** (`lem:point_perfect`), the test at a point.  Let `x` be a closed point of a
Noetherian algebraic space `X` and `P` a perfect object with `Supp(P) = {x}`.  A bounded complex `Q`
with coherent cohomology has `x` in its support if and only if there is a nonzero morphism
`P ⟶ Q[i]` for some `i`.

Source statement: Let $x\in|X|$ be a closed point.  Choose $P_x\in\operatorname{Perf}(X)$ satisfying
$\operatorname{Supp}(P_x)=\{x\}$.  Then, for every $Q\in D^b_{\operatorname{coh}}(X)$,
$x\in\operatorname{Supp}(Q)\Longleftrightarrow\operatorname{Hom}_X(P_x,Q[i])\neq 0$ for some
$i\in\mathbb{Z}$. -/
@[paper Lan26k "lem:point_perfect" "(2)"]
theorem mem_supp_iff_exists_hom_shift_ne_zero (hX : IsNoetherianSpace X) {x : Pts X}
    (hx : IsClosedPt x) {P : D B S hS X} (hP : Perf X P) (hPx : supp X P = {x})
    {Q : D B S hS X} (hQ : DbCoh X Q) :
    x ∈ supp X Q ↔ ∃ (i : ℤ) (f : P ⟶ Q⟦i⟧), f ≠ 0 := by
  let C := tensorObj (dual P) Q
  have hC : DbCoh X C := dbCoh_tensorObj_dual hX hP hQ
  have hPc := Perfectness.perf_le_dbCoh hX.1 _ (perf_dual hP)
  have hCs : supp X C = {x} ∩ supp X Q := by
    rw [← hPx, ← supp_dual hX hP]
    exact (supp_tensorObj_and_supAt_tensorObj hX.2.2
      (BaseChange.dminusCoh_of_isPseudoCoherent hX hPc.1.2 hPc.2)
      (BaseChange.dminusCoh_of_isPseudoCoherent hX hQ.1.2 hQ.2)).2.1
  have hCx : DbCohSupported X {x} C := ⟨hC, hCs ▸ Set.inter_subset_left⟩
  have h2 : x ∈ supp X Q ↔ x ∈ supp X C := by
    rw [hCs, Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_right rfl]
  rw [h2]
  simp only [exists_hom_shift_ne_zero_iff hX hx hP hCx]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    exact ⟨i, fun h0 ↦ Set.notMem_empty x
      ((supportOfSheaf_eq_empty_iff_isZero B S hS X _).2 h0 ▸ hi)⟩
  · rintro ⟨i, hi⟩
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2
      (mt (supportOfSheaf_eq_empty_iff_isZero B S hS X _).1 hi)
    have hyC : y ∈ supp X C := Set.mem_iUnion.2 ⟨i, hy⟩
    exact Set.mem_singleton_iff.1 (hCx.2 hyC) ▸ hyC

/-- **Lemma 4.1** (`lem:point_perfect`), detection of nonzero complexes.  Let `P x` be a perfect
object with support `{x}` for every closed point `x` of a Noetherian algebraic space `X`.  For every
nonzero bounded complex `Q` with coherent cohomology there are a closed point `x`, an integer `i`
and a nonzero morphism `P x ⟶ Q[i]`.

Source statement: Let $X$ be a Noetherian algebraic space. [...] Choose $P_x$ as in (2) for every
closed point $x\in|X|$. If $Q\in D^b_{\operatorname{coh}}(X)$ is nonzero, then
$\operatorname{Hom}_X(P_x,Q[i])\neq 0$ for some closed point $x\in|X|$ and some $i\in\mathbb{Z}$. -/
@[paper Lan26k "lem:point_perfect" "(3)"]
theorem exists_isClosedPt_and_hom_shift_ne_zero (hX : IsNoetherianSpace X)
    (P : Pts X → D B S hS X)
    (hP : ∀ x, IsClosedPt x → Perf X (P x)) (hPx : ∀ x, IsClosedPt x → supp X (P x) = {x})
    {Q : D B S hS X} (hQ : DbCoh X Q) (hQ0 : ¬ IsZero Q) :
    ∃ x, IsClosedPt x ∧ ∃ (i : ℤ) (f : P x ⟶ Q⟦i⟧), f ≠ 0 := by
  obtain ⟨x, hxQ, hx⟩ := exists_isClosedPt_of_isClosed hX (Openness.isClosed_supp_of_dbCoh hX hQ)
    (Set.nonempty_iff_ne_empty.2 fun h ↦ hQ0 (Openness.isZero_of_supp_eq_empty h))
  exact ⟨x, hx, (mem_supp_iff_exists_hom_shift_ne_zero hX hx (hP x hx) (hPx x hx) hQ).1 hxQ⟩

end DCAG.AlgebraicSpace
