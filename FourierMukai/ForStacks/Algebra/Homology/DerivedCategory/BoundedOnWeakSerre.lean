/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.FinitelyBuilt
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.Generators
public import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategoryCone

/-!
# Triangulated functors which preserve bounded objects with cohomology in a weak Serre subcategory

Let `A` and `C` be abelian categories, `P` a weak Serre subcategory of `A` closed under countable
direct sums, `Q` a weak Serre subcategory of `C`, and `F : D(A) ⥤ D(C)` a triangulated functor
which sends the objects of `P`, placed in degree `0`, to objects with cohomology in `Q`.  Then `F`
sends `D^b_P(A)` to `D^b_Q(C)` if and only if there is one interval `[a, b]` outside which the
cohomology of `F(M)` vanishes for every `M` in `P`.

## Main results

* `DerivedCategory.exists_forall_isZero_homology_of_forall_isBounded`: if `G : A ⥤ D(C)` sends
  every object of `P` to a bounded object, then one interval bounds the cohomology of all of them.
* `DerivedCategory.forall_derivedCategoryBBounded_map_obj_iff`: the equivalence above.

## Implementation notes

* If no interval works, choose for each `n` an object `M_n` of `P` such that `G(M_n)` has
  cohomology outside `[-n, n]`.  The cohomology of `G(⊕ M_n)` lies in some `[a, b]`, and each
  `M_n` is a retract of `⊕ M_n`, so the cohomology of `G(M_n)` lies in `[a, b]` too, which fails
  for `n > max(|a|, |b|)`.
* Conversely every object `K` of `D^b_P(A)` is finitely built by its cohomology objects
  (`DerivedCategory.triangEnvelope_singleFunctor_homology`, [GVLMRP25, Lemma 2.5]), so `F(K)` is
  finitely built by the objects `F(H^i(K))`, which lie in the thick subcategory `D^b_Q(C)`.

## References

* [GVLMRP25] Lemma 2.5
* [Stacks Project, Tag 06UQ](https://stacks.math.columbia.edu/tag/06UQ)
-/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategoryB WeakSerre

namespace DerivedCategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A]
  {C : Type u₂} [Category.{v₂} C] [Abelian C] [HasDerivedCategory.{w₂} C]

/-- An integer outside `[-n, n]`, for `n = |a| + |b| + 1`, lies outside `[a, b]`. -/
private theorem notMem_Icc_of_notMem_Icc_neg {a b j : ℤ} {n : ℕ} (hn : (n : ℤ) = |a| + |b| + 1)
    (hj : j ∉ Set.Icc (-(n : ℤ)) n) : j ∉ Set.Icc a b := by
  have := neg_abs_le a
  have := le_abs_self b
  have := abs_nonneg a
  have := abs_nonneg b
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hj ⊢
  lia

/-- Let `P` be a property of objects of `A` closed under countable direct sums and `G : A ⥤ D(C)` a
functor which sends every object of `P` to a bounded object.  Then there is one interval `[a, b]`
outside which the cohomology of `G(M)` vanishes for every `M` in `P`. -/
theorem exists_forall_isZero_homology_of_forall_isBounded (G : A ⥤ DerivedCategory C)
    (P : ObjectProperty A) [HasCoproductsOfShape ℕ A] [HasZeroMorphisms A]
    (hP : P.IsClosedUnderColimitsOfShape (Discrete ℕ))
    (h : ∀ M, P M → IsBounded (G.obj M)) :
    ∃ a b : ℤ, ∀ M, P M → ∀ j ∉ Set.Icc a b, IsZero ((homologyFunctor C j).obj (G.obj M)) := by
  by_contra hne
  push Not at hne
  choose M hM j hj hnz using fun n : ℕ ↦ hne (-n) n
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h (∐ M) (P.prop_colimit _ fun n ↦ hM n.as)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = |a| + |b| + 1 :=
    ⟨_, Int.toNat_of_nonneg (by positivity)⟩
  have r : Retract (M n) (∐ M) := ⟨Sigma.ι M n, Sigma.π M n, Sigma.ι_π_eq_id M n⟩
  have hr := r.map (G ⋙ homologyFunctor C (j n))
  have : Mono hr.i := hr.splitMono.mono
  refine hnz n (IsZero.of_mono hr.i ?_)
  have hab := notMem_Icc_of_notMem_Icc_neg hn (hj n)
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hab
  exact hab.elim (ha _) (hb _)

variable [Abelian A] [HasDerivedCategory.{w₁} A]

/-- Let `P` be a weak Serre subcategory of `A` closed under countable direct sums, `Q` a weak Serre
subcategory of `C` and `F : D(A) ⥤ D(C)` a triangulated functor which sends the objects of `P`,
placed in degree `0`, to objects with cohomology in `Q`.  Then `F` sends `D^b_P(A)` to `D^b_Q(C)`
if and only if there is one interval `[a, b]` outside which the cohomology of `F(M)` vanishes for
every `M` in `P`. -/
theorem forall_derivedCategoryBBounded_map_obj_iff (F : DerivedCategory A ⥤ DerivedCategory C)
    [F.CommShift ℤ] [F.IsTriangulated] {P : ObjectProperty A} (hP : IsWeakSerre P)
    {Q : ObjectProperty C} (hQ : IsWeakSerre Q) [HasCoproductsOfShape ℕ A]
    (hP' : P.IsClosedUnderColimitsOfShape (Discrete ℕ))
    (hF : ∀ M, P M → derivedCategoryB Q (F.obj ((singleFunctor A 0).obj M))) :
    (∀ K, derivedCategoryBBounded P K → derivedCategoryBBounded Q (F.obj K)) ↔
      ∃ a b : ℤ, ∀ M, P M → ∀ j ∉ Set.Icc a b,
        IsZero ((homologyFunctor C j).obj (F.obj ((singleFunctor A 0).obj M))) := by
  refine ⟨fun h ↦ exists_forall_isZero_homology_of_forall_isBounded (singleFunctor A 0 ⋙ F) P
    hP' fun M hM ↦ (h _ ⟨DerivedCategoryB.isBounded_singleFunctor_obj 0 M,
      derivedCategoryB_singleFunctor_obj P hP 0 hM⟩).1, ?_⟩
  rintro ⟨a, b, h⟩ K ⟨hKb, hK⟩
  have := derivedCategoryBBounded_isTriangulated Q hQ
  have := derivedCategoryBBounded_isStableUnderRetracts Q hQ
  let H := ObjectProperty.ofObj fun i : ℤ ↦ (singleFunctor A 0).obj ((homologyFunctor A i).obj K)
  have hH : (H.map F).triangEnvelope ≤ derivedCategoryBBounded Q := by
    refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
    rintro _ ⟨_, ⟨i⟩, ⟨e⟩⟩
    refine (derivedCategoryBBounded Q).prop_of_iso e ⟨⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩, hF _ (hK i)⟩
    · exact fun j hj ↦ h _ (hK i) j fun hm ↦ (not_le.2 hj) hm.1
    · exact fun j hj ↦ h _ (hK i) j fun hm ↦ (not_le.2 hj) hm.2
  exact hH _ (ObjectProperty.triangEnvelope_le_inverseImage_triangEnvelope_map H F K
    (triangEnvelope_singleFunctor_homology hKb))

end DerivedCategory
