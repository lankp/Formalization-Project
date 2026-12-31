/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/SubcomplexEnlargement/CompatibleEnlargements.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

import Mathlib.Tactic.Basify
public import Preliminaries.MoreOnAlgebra.DerivedCategory.SubcomplexEnlargement.DerivedBaseChangeHomology
public import Preliminaries.MoreOnAlgebra.DerivedCategory.SubcomplexEnlargement.UnionOfSubcomplexes

/-!
# Enlarging subcomplexes compatibly with derived base change

Let `A → B` be a homomorphism of commutative rings and `B ⊗ᴸ_A M ⟶ N` an isomorphism that comes from
a morphism of complexes `B ⊗_A M ⟶ N`. Compatible subcomplexes of `M` and `N` lie in compatible
subcomplexes of bounded size in which the kernels and cokernels on cohomology disappear.

## Main results

* `DCAG.SubcomplexEnlargement.exists_enlargements_killing_kernel_and_covering_image`: the enlarged
  subcomplexes.

## Implementation notes

A subcomplex is a complex with a monomorphism to the ambient complex. The size of a complex is the
cardinality of the disjoint union of its terms.

## References

* [Stacks Project, Tag 0GYI](https://stacks.math.columbia.edu/tag/0GYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal

namespace DCAG.SubcomplexEnlargement

universe u v w

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] toRangeFamily_isIso complexOfSubmodulesι_mono

/-- The image of a morphism has at most the size of its source. -/
private lemma mk_rangeFamily_le
    {R : Type u} [Ring R] {K M : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ M) :
    #(Σ i, (rangeFamily φ).toComplex.X i) ≤ #(Σ i, K.X i) := by
  rw [mk_sigma, mk_sigma]
  exact sum_le_sum _ _ (mk_rangeFamily_term_le φ)

/-- The images of two morphisms have together at most the size of their sources. -/
private lemma mk_sum_rangeFamily_le
    {A : Type u} {B : Type v} [Ring A] [Ring B]
    {M₁ M : CochainComplex (ModuleCat.{w} A) ℤ} {N₁ N : CochainComplex (ModuleCat.{w} B) ℤ}
    (m : M₁ ⟶ M) (n : N₁ ⟶ N) :
    #((Σ i, (rangeFamily m).toComplex.X i) ⊕ (Σ i, (rangeFamily n).toComplex.X i)) ≤
      #((Σ i, M₁.X i) ⊕ (Σ i, N₁.X i)) := by
  rw [mk_sum, mk_sum, lift_id, lift_id, lift_id, lift_id]
  exact add_le_add (mk_rangeFamily_le m) (mk_rangeFamily_le n)

/-- The morphism `b : E M ⟶ N` restricts to the subcomplexes `P ⊆ M` and `Q ⊆ N`. -/
private abbrev CompatiblePair
    {A : Type u} {B : Type v} [Ring A] [Ring B]
    {M : CochainComplex (ModuleCat.{w} A) ℤ} {N : CochainComplex (ModuleCat.{w} B) ℤ}
    (E : CochainComplex (ModuleCat.{w} A) ℤ ⥤ CochainComplex (ModuleCat.{w} B) ℤ)
    (b : E.obj M ⟶ N) (P : SubcomplexFamily M × SubcomplexFamily N) : Prop :=
  ∃ b' : E.obj P.1.toComplex ⟶ P.2.toComplex, E.map P.1.ι ≫ b = b' ≫ P.2.ι

/-- The compatible pairs of subcomplexes of size at most `κ` that contain a given pair. -/
private abbrev BoundedCompatiblePairs
    {A : Type u} {B : Type v} [Ring A] [Ring B]
    {M : CochainComplex (ModuleCat.{w} A) ℤ} {N : CochainComplex (ModuleCat.{w} B) ℤ}
    (E : CochainComplex (ModuleCat.{w} A) ℤ ⥤ CochainComplex (ModuleCat.{w} B) ℤ)
    (b : E.obj M ⟶ N) (P₀ : SubcomplexFamily M) (Q₀ : SubcomplexFamily N) (κ : Cardinal.{w}) :=
  {P : SubcomplexFamily M × SubcomplexFamily N //
    P₀ ≤ P.1 ∧ Q₀ ≤ P.2 ∧ CompatiblePair E b P ∧
      #((Σ i, P.1.toComplex.X i) ⊕ (Σ i, P.2.toComplex.X i)) ≤ κ}

/-- The union of at most `κ` sets of size at most `κ` has size at most `κ`, for `κ` infinite. -/
private lemma mk_iUnion_le_of_le
    {α ι : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hι : #ι ≤ κ)
    (S : ι → Set α) (hS : ∀ i, #(S i) ≤ κ) : #(⋃ i, S i) ≤ κ := by
  apply mk_iUnion_le_sum_mk.trans
  apply (sum_le_sum _ _ hS).trans
  rw [sum_const, lift_id, lift_id]
  exact mul_le_of_le hκ hι le_rfl

/-- At most `κ` elements lie in a compatible pair of size at most `κ`. -/
private lemma exists_boundedCompatiblePairs_containing
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (M M₁ : CochainComplex (ModuleCat.{max u v w} A) ℤ)
    (N N₁ : CochainComplex (ModuleCat.{max u v w} B) ℤ)
    (m₁ : M₁ ⟶ M) (n₁ : N₁ ⟶ N) [Mono m₁] [Mono n₁]
    (b : ((ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M ⟶ N)
    (s : ∀ i, Set (M.X i)) (t : ∀ i, Set (N.X i))
    (hm₁ : ∀ i x, (m₁.f i) x ∈ s i) (hn₁ : ∀ i x, (n₁.f i) x ∈ t i)
    {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ)
    (hA : lift.{max v w} #A ≤ κ) (hB : lift.{max u w} #B ≤ κ)
    (hs : ∀ i, #(s i) ≤ κ) (ht : ∀ i, #(t i) ≤ κ) :
    ∃ P : BoundedCompatiblePairs
        ((ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
          (ComplexShape.up ℤ)) b (rangeFamily m₁) (rangeFamily n₁) κ,
      (∀ i, s i ⊆ (P.1.1.1 i : Set (M.X i))) ∧
      (∀ i, t i ⊆ (P.1.2.1 i : Set (N.X i))) := by
  obtain ⟨M₂, N₂, m₂, n₂, hm₂, hn₂, m₁₂, n₁₂, hm₁₂, hn₁₂, b₂,
    hmf, hnf, hb, hms, hns, hsize⟩ :=
    exists_compatible_enlargement_cardinal_le f M M₁ N N₁ m₁ n₁ b s t hm₁ hn₁
      hκ hA hB hs ht
  let := hm₂
  let := hn₂
  refine ⟨⟨⟨rangeFamily m₂, rangeFamily n₂⟩, ?_, ?_, ?_, ?_⟩, hms, hns⟩
  · intro i x hx
    obtain ⟨y, rfl⟩ := hx
    exact hms i (hm₁ i y)
  · intro i x hx
    obtain ⟨y, rfl⟩ := hx
    exact hns i (hn₁ i y)
  · exact rangeFamily_compatible _ m₂ n₂ b b₂ hb
  · exact (mk_sum_rangeFamily_le m₂ n₂).trans hsize

/-- A term of the first of two families has at most the size of their disjoint union. -/
private lemma mk_term_le_mk_sum_left {X Y : ℤ → Type u} (i : ℤ) :
    #(X i) ≤ #((Σ j, X j) ⊕ (Σ j, Y j)) :=
  (mk_term_le_mk_sigma i).trans (mk_le_of_injective Sum.inl_injective)

private lemma mk_term_le_mk_sum_right {X Y : ℤ → Type u} (i : ℤ) :
    #(Y i) ≤ #((Σ j, X j) ⊕ (Σ j, Y j)) :=
  (mk_term_le_mk_sigma i).trans (mk_le_of_injective Sum.inr_injective)

/-- A family of at most `κ` compatible pairs of size at most `κ` has an upper bound of size at most
`κ`. -/
private lemma boundedCompatiblePairs_directed
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (M M₁ : CochainComplex (ModuleCat.{max u v w} A) ℤ)
    (N N₁ : CochainComplex (ModuleCat.{max u v w} B) ℤ)
    (m₁ : M₁ ⟶ M) (n₁ : N₁ ⟶ N) [Mono m₁] [Mono n₁]
    (b : ((ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M ⟶ N)
    {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ)
    (hA : lift.{max v w} #A ≤ κ) (hB : lift.{max u w} #B ≤ κ)
    (hM₁ : ∀ i, #(M₁.X i) ≤ κ) (hN₁ : ∀ i, #(N₁.X i) ≤ κ) :
    let J := BoundedCompatiblePairs
      ((ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
        (ComplexShape.up ℤ)) b (rangeFamily m₁) (rangeFamily n₁) κ
    ∀ s : Set J, #s ≤ κ → ∃ k, ∀ j ∈ s, j ≤ k := by
  intro J s hs
  let sM (i : ℤ) : Set (M.X i) := Set.range (m₁.f i) ∪ ⋃ p : s, (p.1.1.1.1 i : Set (M.X i))
  let sN (i : ℤ) : Set (N.X i) := Set.range (n₁.f i) ∪ ⋃ p : s, (p.1.1.2.1 i : Set (N.X i))
  have hsM (i : ℤ) : #(sM i) ≤ κ := by
    exact (mk_union_le _ _).trans (add_le_of_le hκ ((mk_range_le (f := m₁.f i)).trans (hM₁ i))
      (mk_iUnion_le_of_le hκ hs _ fun p ↦ (mk_term_le_mk_sum_left i).trans p.1.2.2.2.2))
  have hsN (i : ℤ) : #(sN i) ≤ κ := by
    exact (mk_union_le _ _).trans (add_le_of_le hκ ((mk_range_le (f := n₁.f i)).trans (hN₁ i))
      (mk_iUnion_le_of_le hκ hs _ fun p ↦ (mk_term_le_mk_sum_right i).trans p.1.2.2.2.2))
  obtain ⟨P, hPM, hPN⟩ := exists_boundedCompatiblePairs_containing f M M₁ N N₁ m₁ n₁ b
    sM sN (fun i x ↦ Or.inl ⟨x, rfl⟩) (fun i x ↦ Or.inl ⟨x, rfl⟩) hκ hA hB hsM hsN
  refine ⟨P, fun j hj ↦ ⟨?_, ?_⟩⟩
  · intro i x hx
    exact hPM i (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩))
  · intro i x hx
    exact hPN i (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩))

private lemma isFiltered_of_bounded_directed
    {J : Type u} [Preorder J] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hdir : ∀ s : Set J, #s ≤ κ → ∃ k, ∀ j ∈ s, j ≤ k) : IsFiltered J := by
  obtain ⟨j, _⟩ := hdir ∅ (by simp)
  have : Nonempty J := ⟨j⟩
  have : IsDirectedOrder J := ⟨fun a b ↦ by
    have hab : #({a, b} : Set J) ≤ κ := by
      apply mk_insert_le.trans
      simpa only [mk_singleton] using add_le_of_le hκ
        (one_le_aleph0.trans hκ) (one_le_aleph0.trans hκ)
    obtain ⟨k, hk⟩ := hdir {a, b} hab
    exact ⟨k, hk a (by simp), hk b (by simp)⟩⟩
  infer_instance

/-- For a family of sets, the family with the element `x` added in degree `i`. -/
private lemma exists_family_mem {X : ℤ → Type u} (S : ∀ i, Set (X i)) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hS : ∀ i, #(S i) ≤ κ) (i : ℤ) (x : X i) :
    ∃ s : ∀ j, Set (X j), (∀ j, S j ⊆ s j) ∧ x ∈ s i ∧ ∀ j, #(s j) ≤ κ := by
  classical
  refine ⟨Function.update S i (insert x (S i)), fun j ↦ ?_, by simp, fun j ↦ ?_⟩
  · obtain rfl | h := eq_or_ne j i
    · simp
    · simp [h]
  · obtain rfl | h := eq_or_ne j i
    · rw [Function.update_self]
      exact mk_insert_le.trans (add_le_of_le hκ (hS j) (one_le_aleph0.trans hκ))
    · rw [Function.update_of_ne h]
      exact hS j

/-- Each element of `M` and `N` lies in a compatible pair of size at most `κ`. -/
private lemma boundedCompatiblePairs_cover
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (M M₁ : CochainComplex (ModuleCat.{max u v w} A) ℤ)
    (N N₁ : CochainComplex (ModuleCat.{max u v w} B) ℤ)
    (m₁ : M₁ ⟶ M) (n₁ : N₁ ⟶ N) [Mono m₁] [Mono n₁]
    (b : ((ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M ⟶ N)
    {κ : Cardinal.{max u v w}} (hκ : ℵ₀ ≤ κ)
    (hA : lift.{max v w} #A ≤ κ) (hB : lift.{max u w} #B ≤ κ)
    (hM₁ : ∀ i, #(M₁.X i) ≤ κ) (hN₁ : ∀ i, #(N₁.X i) ≤ κ) :
    let J := BoundedCompatiblePairs
      ((ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
        (ComplexShape.up ℤ)) b (rangeFamily m₁) (rangeFamily n₁) κ
    (∀ i (x : M.X i), ∃ P : J, x ∈ P.1.1.1 i) ∧
      (∀ i (x : N.X i), ∃ P : J, x ∈ P.1.2.1 i) := by
  intro J
  have hm (i) : #(Set.range (m₁.f i)) ≤ κ := mk_range_le.trans (hM₁ i)
  have hn (i) : #(Set.range (n₁.f i)) ≤ κ := mk_range_le.trans (hN₁ i)
  refine ⟨fun i x ↦ ?_, fun i x ↦ ?_⟩
  · obtain ⟨s, hs, hx, hsκ⟩ := exists_family_mem (fun j ↦ Set.range (m₁.f j)) hκ hm i x
    obtain ⟨P, hP, -⟩ := exists_boundedCompatiblePairs_containing f M M₁ N N₁ m₁ n₁ b s
      (fun j ↦ Set.range (n₁.f j))
      (fun j y ↦ hs j ⟨y, rfl⟩) (fun j y ↦ ⟨y, rfl⟩) hκ hA hB hsκ hn
    exact ⟨P, hP i hx⟩
  · obtain ⟨s, hs, hx, hsκ⟩ := exists_family_mem (fun j ↦ Set.range (n₁.f j)) hκ hn i x
    obtain ⟨P, -, hP⟩ := exists_boundedCompatiblePairs_containing f M M₁ N N₁ m₁ n₁ b
      (fun j ↦ Set.range (m₁.f j)) s
      (fun j y ↦ ⟨y, rfl⟩) (fun j y ↦ hs j ⟨y, rfl⟩) hκ hA hB hm hsκ
    exact ⟨P, hP i hx⟩

/-- The categorical image of a morphism of modules is its range. -/
private alias subobjectModule_imageSubobject :=
  CochainComplex.Tor.subobjectModule_imageSubobject

/-- If each value of `f` is a value of `g`, the image of `f` lies in that of `g`. -/
private lemma imageSubobject_le_of_forall_exists
    {R : Type u} [Ring R] {X Y Z : ModuleCat.{v} R} (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : ∀ x, ∃ y, g y = f x) : imageSubobject f ≤ imageSubobject g := by
  apply (ModuleCat.subobjectModule Z).le_iff_le.mp
  rw [subobjectModule_imageSubobject, subobjectModule_imageSubobject]
  rintro z ⟨x, rfl⟩
  exact h x

/-- If `g` is zero at each element that `f` carries to zero, it is zero on the kernel of `f`. -/
private lemma kernel_comp_eq_zero_of_forall
    {R : Type u} [Ring R] {X Y Z : ModuleCat.{v} R} (f : X ⟶ Y) (g : X ⟶ Z)
    (h : ∀ x, f x = 0 → g x = 0) : kernel.ι f ≫ g = 0 := by
  ext x
  apply h
  exact congrArg (fun k : kernel f ⟶ Y ↦ k x) (kernel.condition f)

/-- If `g` is zero on the kernel of `f`, then `g x = 0` for each `x` with `f x = 0`. -/
lemma forall_of_kernel_comp_eq_zero
    {R : Type u} [Ring R] {X Y Z : ModuleCat.{v} R} (f : X ⟶ Y) (g : X ⟶ Z)
    (h : kernel.ι f ≫ g = 0) (x : X) (hx : f x = 0) : g x = 0 := by
  have hz : ModuleCat.ofHom f.hom.ker.subtype ≫ g = 0 := by
    rw [← ModuleCat.kernelIsoKer_inv_kernel_ι f, Category.assoc, h, comp_zero]
  have := congrArg
    (fun k : ModuleCat.of R (LinearMap.ker f.hom) ⟶ Z ↦ k (⟨x, hx⟩ : LinearMap.ker f.hom)) hz
  simpa using this

/-- If the image of `f` lies in that of `g`, each value of `f` is a value of `g`. -/
lemma forall_exists_of_imageSubobject_le
    {R : Type u} [Ring R] {X Y Z : ModuleCat.{v} R} (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : imageSubobject f ≤ imageSubobject g) (x : X) : ∃ y, g y = f x := by
  have hle := (ModuleCat.subobjectModule Z).le_iff_le.mpr h
  rw [subobjectModule_imageSubobject, subobjectModule_imageSubobject] at hle
  exact hle ⟨x, rfl⟩

section PairComparison

variable {A : Type u} {B : Type v} [Ring A] [Ring B]
  {M : CochainComplex (ModuleCat.{w} A) ℤ} {N : CochainComplex (ModuleCat.{w} B) ℤ}
  {E : CochainComplex (ModuleCat.{w} A) ℤ ⥤ CochainComplex (ModuleCat.{w} B) ℤ}
  {b : E.obj M ⟶ N} {P₀ : SubcomplexFamily M} {Q₀ : SubcomplexFamily N} {κ : Cardinal.{w}}

/-- The restriction of `b` to a compatible pair. -/
private noncomputable def pairComparison {P₀ : SubcomplexFamily M} {Q₀ : SubcomplexFamily N}
    (P : BoundedCompatiblePairs E b P₀ Q₀ κ) :
    E.obj P.1.1.toComplex ⟶ P.1.2.toComplex := P.2.2.2.1.choose

private lemma pairComparison_ι {P₀ : SubcomplexFamily M} {Q₀ : SubcomplexFamily N}
    (P : BoundedCompatiblePairs E b P₀ Q₀ κ) :
    E.map P.1.1.ι ≫ b = pairComparison P ≫ P.1.2.ι := P.2.2.2.1.choose_spec

private lemma pairComparison_naturality {P₀ : SubcomplexFamily M} {Q₀ : SubcomplexFamily N}
    {P Q : BoundedCompatiblePairs E b P₀ Q₀ κ}
    (h : P ≤ Q) :
    E.map (SubcomplexFamily.map h.1) ≫ pairComparison Q =
      pairComparison P ≫ SubcomplexFamily.map h.2 := by
  rw [← cancel_mono Q.1.2.ι, Category.assoc, ← pairComparison_ι,
    ← Category.assoc, ← E.map_comp, SubcomplexFamily.map_ι,
    Category.assoc, SubcomplexFamily.map_ι, pairComparison_ι]

end PairComparison

/-- Let the comparison `T M ⟶ N` be an isomorphism, and let the pairs of subcomplexes of size at
most `κ` cover `M` and `N` and have upper bounds for families of at most `κ` pairs. Then for each
pair `j` there is a pair `k ≥ j` such that the kernel of the comparison at `j` on cohomology dies
in `k` and the cohomology of the second complex of `j` comes from `k`. -/
private lemma exists_boundedCompatiblePair_killing_kernel
    {A : Type u} {B : Type v} [Ring A] [Ring B]
    {M : CochainComplex (ModuleCat.{w} A) ℤ} {N : CochainComplex (ModuleCat.{w} B) ℤ}
    {E : CochainComplex (ModuleCat.{w} A) ℤ ⥤ CochainComplex (ModuleCat.{w} B) ℤ}
    {T : DerivedCategory (ModuleCat.{w} A) ⥤ DerivedCategory (ModuleCat.{w} B)}
    (α : DerivedCategory.Q ⋙ T ⟶ E ⋙ DerivedCategory.Q)
    {b : E.obj M ⟶ N} [IsIso (α.app M ≫ DerivedCategory.Q.map b)]
    {P₀ : SubcomplexFamily M} {Q₀ : SubcomplexFamily N} {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hdir : ∀ s : Set (BoundedCompatiblePairs E b P₀ Q₀ κ), #s ≤ κ → ∃ k, ∀ j ∈ s, j ≤ k)
    (hM : ∀ i (x : M.X i), ∃ P : BoundedCompatiblePairs E b P₀ Q₀ κ, x ∈ P.1.1.1 i)
    (hN : ∀ i (x : N.X i), ∃ P : BoundedCompatiblePairs E b P₀ Q₀ κ, x ∈ P.1.2.1 i)
    [∀ i, PreservesColimitsOfShape (BoundedCompatiblePairs E b P₀ Q₀ κ)
      (DerivedCategory.Q ⋙ T ⋙ DerivedCategory.homologyFunctor (ModuleCat.{w} B) i)]
    (j : BoundedCompatiblePairs E b P₀ Q₀ κ)
    (hTj : ∀ i, #((DerivedCategory.homologyFunctor (ModuleCat.{w} B) i).obj
      (T.obj (DerivedCategory.Q.obj j.1.1.toComplex))) ≤ κ) :
    ∃ (k : BoundedCompatiblePairs E b P₀ Q₀ κ) (h : j ≤ k), ∀ i : ℤ,
      let H := DerivedCategory.homologyFunctor (ModuleCat.{w} B) i
      (∀ x, H.map (α.app _ ≫ DerivedCategory.Q.map (pairComparison j)) x = 0 →
        H.map (T.map (DerivedCategory.Q.map (SubcomplexFamily.map h.1))) x = 0) ∧
      ∀ y, ∃ x, H.map (α.app _ ≫ DerivedCategory.Q.map (pairComparison k)) x =
        H.map (DerivedCategory.Q.map (SubcomplexFamily.map h.2)) y := by
  have := isFiltered_of_bounded_directed hκ hdir
  let H (i : ℤ) := DerivedCategory.homologyFunctor (ModuleCat.{w} B) i
  have (i : ℤ) := preservesColimitsOfShape_Q_homologyFunctor B
    (BoundedCompatiblePairs E b P₀ Q₀ κ) i
  have hP : Monotone fun j : BoundedCompatiblePairs E b P₀ Q₀ κ ↦ j.1.1 := fun _ _ h ↦ h.1
  have hQ : Monotone fun j : BoundedCompatiblePairs E b P₀ Q₀ κ ↦ j.1.2 := fun _ _ h ↦ h.2
  let γ (i : ℤ) : familyDiagram _ hP ⋙ DerivedCategory.Q ⋙ T ⋙ H i ⟶
      familyDiagram _ hQ ⋙ DerivedCategory.Q ⋙ H i :=
    { app := fun j ↦ (H i).map (α.app _ ≫ DerivedCategory.Q.map (pairComparison j))
      naturality := fun _ _ p ↦ map_comparison_square α (H i) _ _ _ _
        (pairComparison_naturality (leOfHom p)) }
  have hGj (i : ℤ) : #((H i).obj (DerivedCategory.Q.obj j.1.2.toComplex)) ≤ κ :=
    (mk_congr ((DerivedCategory.homologyFunctorFactors (ModuleCat.{w} B) i).app
      j.1.2.toComplex).toLinearEquiv.toEquiv).le.trans
        ((mk_homology_le_mk_term _ i).trans ((mk_term_le_mk_sum_right i).trans j.2.2.2.2))
  have hHb (i : ℤ) : IsIso ((H i).map (α.app M ≫ DerivedCategory.Q.map b)) := inferInstance
  obtain ⟨k, p, hk, hl⟩ := exists_stage_killing_kernel_and_covering_image _ _ γ _ _
    (fun i ↦ isColimitOfPreserves (DerivedCategory.Q ⋙ T ⋙ H i) (familyIsColimit _ hP hM))
    (fun i ↦ isColimitOfPreserves (DerivedCategory.Q ⋙ H i) (familyIsColimit _ hQ hN))
    (fun i ↦ (H i).map (α.app M ≫ DerivedCategory.Q.map b)) hHb
    (fun i j ↦ map_comparison_square α (H i) _ _ _ _ (pairComparison_ι j)) hκ hdir j hTj hGj
  exact ⟨k, leOfHom p, fun i ↦ ⟨hk i, hl i⟩⟩

/-- An infinite cardinal that bounds two rings and a given cardinal `c`. -/
private lemma aleph0_le_and_mk_le_max (A : Type u) (B : Type v) (c : Cardinal.{max u v w}) :
    let κ := max (lift.{w} (max (max (lift.{v} #A) (lift.{u} #B)) ℵ₀)) c
    ℵ₀ ≤ κ ∧ lift.{max v w} #A ≤ κ ∧ lift.{max u w} #B ≤ κ := by
  simp [lift_max]

/-- The conditions on kernels and images pass from a pair `(P, Q)` to a pair `(M₁, N₁)` that maps
to it. -/
private lemma kernel_and_image_of_comp
    {A : Type u} {B : Type v} [Ring A] [Ring B]
    {M₁ P P' : CochainComplex (ModuleCat.{w} A) ℤ} {N₁ Q Q' : CochainComplex (ModuleCat.{w} B) ℤ}
    {E : CochainComplex (ModuleCat.{w} A) ℤ ⥤ CochainComplex (ModuleCat.{w} B) ℤ}
    {T : DerivedCategory (ModuleCat.{w} A) ⥤ DerivedCategory (ModuleCat.{w} B)}
    (α : DerivedCategory.Q ⋙ T ⟶ E ⋙ DerivedCategory.Q)
    (H : DerivedCategory (ModuleCat.{w} B) ⥤ ModuleCat.{w} B)
    (m : M₁ ⟶ P) (n : N₁ ⟶ Q) (p : P ⟶ P') (q : Q ⟶ Q') (b₁ : E.obj M₁ ⟶ N₁) (c : E.obj P ⟶ Q)
    (c' : E.obj P' ⟶ Q') (h : E.map m ≫ c = b₁ ≫ n)
    (hker : ∀ x, H.map (α.app _ ≫ DerivedCategory.Q.map c) x = 0 →
      H.map (T.map (DerivedCategory.Q.map p)) x = 0)
    (himg : ∀ y, ∃ x, H.map (α.app _ ≫ DerivedCategory.Q.map c') x =
      H.map (DerivedCategory.Q.map q) y) :
    kernel.ι (H.map (α.app M₁ ≫ DerivedCategory.Q.map b₁)) ≫
        H.map (T.map (DerivedCategory.Q.map (m ≫ p))) = 0 ∧
      imageSubobject (H.map (DerivedCategory.Q.map (n ≫ q))) ≤
        imageSubobject (H.map (α.app P' ≫ DerivedCategory.Q.map c')) := by
  refine ⟨kernel_comp_eq_zero_of_forall _ _ fun x hx ↦ ?_,
    imageSubobject_le_of_forall_exists _ _ fun y ↦ ?_⟩
  · have hsq := ConcreteCategory.congr_hom (map_comparison_square α H m n b₁ c h) x
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hx, map_zero] at hsq
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ModuleCat.comp_apply]
    exact hker _ hsq
  · have e : H.map (DerivedCategory.Q.map (n ≫ q)) =
        H.map (DerivedCategory.Q.map n) ≫ H.map (DerivedCategory.Q.map q) := by
      rw [Functor.map_comp, Functor.map_comp]
    rw [e, ModuleCat.comp_apply]
    exact himg _

/-- Let `A → B` be a homomorphism of commutative rings. There is a cardinal `κ` with the following
property. Let `M` be a complex of `A`-modules, `N` a complex of `B`-modules and `b : B ⊗_A M ⟶ N` a
morphism such that `B ⊗ᴸ_A M ⟶ N` is an isomorphism, and let `b` restrict to `B ⊗_A M₁ ⟶ N₁` for
subcomplexes `M₁ ⊆ M` and `N₁ ⊆ N`. Then there are subcomplexes `M₂ ⊇ M₁` and `N₂ ⊇ N₁`, to which
`b` restricts, of size at most the maximum of `κ` and the size of `M₁` and `N₁`, such that for each
`i` the kernel of `H^i(B ⊗ᴸ_A M₁) ⟶ H^i(N₁)` is zero in `H^i(B ⊗ᴸ_A M₂)`, and the image of
`H^i(N₁)` in `H^i(N₂)` lies in the image of `H^i(B ⊗ᴸ_A M₂)`. -/
@[stacks 0GYI]
theorem exists_enlargements_killing_kernel_and_covering_image
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B) :
    ∃ κ : Cardinal.{max u v},
      letI : (ModuleCat.extendScalars.{u, v, max v (max u w)} f).IsLeftAdjoint :=
        ModuleCat.instIsLeftAdjointExtendScalars.{u, v, max u w} f
      let E : CochainComplex (ModuleCat.{max u v w} A) ℤ ⥤
          CochainComplex (ModuleCat.{max u v w} B) ℤ :=
        (ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
          (ComplexShape.up ℤ)
      let G : CochainComplex (ModuleCat.{max u v w} A) ℤ ⥤
          DerivedCategory (ModuleCat.{max u v w} B) :=
        E ⋙ DerivedCategory.Q (C := ModuleCat.{max u v w} B)
      ∀ (T : DerivedCategory (ModuleCat.{max u v w} A) ⥤
          DerivedCategory (ModuleCat.{max u v w} B))
        (α : DerivedCategory.Q (C := ModuleCat.{max u v w} A) ⋙ T ⟶ G)
        [T.IsLeftDerivedFunctor α
          (HomologicalComplex.quasiIso (ModuleCat.{max u v w} A) (ComplexShape.up ℤ))]
        (M : CochainComplex (ModuleCat.{max u v w} A) ℤ)
        (N : CochainComplex (ModuleCat.{max u v w} B) ℤ),
      ∀ (b : E.obj M ⟶ N),
      IsIso (α.app M ≫
        (DerivedCategory.Q (C := ModuleCat.{max u v w} B)).map b) →
      ∀ (M₁ : CochainComplex (ModuleCat.{max u v w} A) ℤ)
        (N₁ : CochainComplex (ModuleCat.{max u v w} B) ℤ)
        (m₁ : M₁ ⟶ M) (n₁ : N₁ ⟶ N) [Mono m₁] [Mono n₁]
        (b₁ : E.obj M₁ ⟶ N₁),
      E.map m₁ ≫ b = b₁ ≫ n₁ →
      ∃ (M₂ : CochainComplex (ModuleCat.{max u v w} A) ℤ)
        (N₂ : CochainComplex (ModuleCat.{max u v w} B) ℤ)
        (m₂ : M₂ ⟶ M) (n₂ : N₂ ⟶ N) (_ : Mono m₂) (_ : Mono n₂)
        (m₁₂ : M₁ ⟶ M₂) (n₁₂ : N₁ ⟶ N₂) (_ : Mono m₁₂) (_ : Mono n₁₂)
        (b₂ : E.obj M₂ ⟶ N₂),
      m₁₂ ≫ m₂ = m₁ ∧ n₁₂ ≫ n₂ = n₁ ∧ E.map m₂ ≫ b = b₂ ≫ n₂ ∧
      (∀ i : ℤ,
        let H := DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i
        kernel.ι (H.map (α.app M₁ ≫
          (DerivedCategory.Q (C := ModuleCat.{max u v w} B)).map b₁)) ≫
          H.map (T.map
            ((DerivedCategory.Q (C := ModuleCat.{max u v w} A)).map m₁₂)) = 0) ∧
      (∀ i : ℤ,
        let H := DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i
        imageSubobject (H.map
          ((DerivedCategory.Q (C := ModuleCat.{max u v w} B)).map n₁₂)) ≤
          imageSubobject (H.map (α.app M₂ ≫
            (DerivedCategory.Q (C := ModuleCat.{max u v w} B)).map b₂))) ∧
      Cardinal.mk ((Σ i : ℤ, M₂.X i) ⊕ (Σ i : ℤ, N₂.X i)) ≤
        max (Cardinal.lift.{w} κ)
          (Cardinal.mk ((Σ i : ℤ, M₁.X i) ⊕ (Σ i : ℤ, N₁.X i))) := by
  refine ⟨max (max (lift.{v} #A) (lift.{u} #B)) ℵ₀, ?_⟩
  intro E _ T α hT M N b hb M₁ N₁ m₁ n₁ _ _ b₁ hcomm
  let κ := max (lift.{w} (max (max (lift.{v} #A) (lift.{u} #B)) ℵ₀))
    #((Σ i, M₁.X i) ⊕ (Σ i, N₁.X i))
  obtain ⟨hκ, hA, hB⟩ : ℵ₀ ≤ κ ∧ _ ∧ _ := aleph0_le_and_mk_le_max.{u, v, w} A B _
  have hsize : #((Σ i, M₁.X i) ⊕ (Σ i, N₁.X i)) ≤ κ := le_max_right _ _
  have hM₁ (i : ℤ) := (mk_term_le_mk_sum_left (X := (M₁.X ·)) (Y := (N₁.X ·)) i).trans hsize
  have hN₁ (i : ℤ) := (mk_term_le_mk_sum_right (X := (M₁.X ·)) (Y := (N₁.X ·)) i).trans hsize
  have hdir := boundedCompatiblePairs_directed f M M₁ N N₁ m₁ n₁ b hκ hA hB hM₁ hN₁
  obtain ⟨hcM, hcN⟩ := boundedCompatiblePairs_cover f M M₁ N N₁ m₁ n₁ b hκ hA hB hM₁ hN₁
  have := isFiltered_of_bounded_directed hκ hdir
  have (i : ℤ) := derivedBaseChangeHomology_preservesFilteredColimits_ulift f T α
    (J := BoundedCompatiblePairs E b (rangeFamily m₁) (rangeFamily n₁) κ) i
  let j : BoundedCompatiblePairs E b (rangeFamily m₁) (rangeFamily n₁) κ :=
    ⟨⟨rangeFamily m₁, rangeFamily n₁⟩, le_rfl, le_rfl, rangeFamily_compatible E m₁ n₁ b b₁ hcomm,
      (mk_sum_rangeFamily_le m₁ n₁).trans hsize⟩
  obtain ⟨k, h, hk⟩ := exists_boundedCompatiblePair_killing_kernel α hκ hdir hcM hcN j
    (mk_derivedBaseChange_homology_le_ulift f T α _ hκ hA hB
      fun i ↦ (mk_term_le_mk_sum_left i).trans j.2.2.2.2)
  have hsq : E.map (toRangeFamily m₁) ≫ pairComparison j = b₁ ≫ toRangeFamily n₁ := by
    rwa [← cancel_mono j.1.2.ι, Category.assoc, ← pairComparison_ι, ← E.map_comp_assoc,
      Category.assoc]
  have key (i : ℤ) := kernel_and_image_of_comp α (DerivedCategory.homologyFunctor _ i) _ _ _ _ _ _ _
    hsq (hk i).1 (hk i).2
  have hm : (toRangeFamily m₁ ≫ SubcomplexFamily.map h.1) ≫ k.1.1.ι = m₁ := rfl
  have hn : (toRangeFamily n₁ ≫ SubcomplexFamily.map h.2) ≫ k.1.2.ι = n₁ := rfl
  exact ⟨_, _, k.1.1.ι, k.1.2.ι, inferInstance, inferInstance,
    toRangeFamily m₁ ≫ SubcomplexFamily.map h.1, toRangeFamily n₁ ≫ SubcomplexFamily.map h.2,
    mono_of_mono_fac hm, mono_of_mono_fac hn, pairComparison k, hm, hn,
    pairComparison_ι k, fun i ↦ (key i).1, fun i ↦ (key i).2, k.2.2.2.2⟩

end DCAG.SubcomplexEnlargement
