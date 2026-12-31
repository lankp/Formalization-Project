/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjKoszulComplex/Complex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjKoszulComplex.SignedKoszul
public import SchemeTheory.ConstructionsOfSchemes.ProjKoszulComplex.TwistStalk

/-!
# The Koszul complex of the coordinates on projective space

Let `A` be a ring and `X = ℙⁿ_A`. For an integer `a` the Koszul complex of the coordinates
`X₀, …, Xₙ`, twisted by `a`, is

`0 ⟶ 𝒪_X(a) ⟶ … ⟶ 𝒪_X(a+j)^{⊕ binom(n+1, j)} ⟶ … ⟶ 𝒪_X(a+n+1) ⟶ 0`.

The summands in degree `j` are indexed by the subsets of `{0, …, n}` with `j` elements. The
differential maps the summand of `s` to that of `s ∪ {i}`, for `i ∉ s`, by multiplication by `Xᵢ`
with the Koszul sign of `i` in `s`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjKoszulComplex.twistMulX`: multiplication by `Xᵢ` as a morphism
  `𝒪_X(d) ⟶ 𝒪_X(e)`, for `e = 1 + d`.
* `DCAG.AlgebraicGeometry.ProjKoszulComplex.koszulTerm`: the term of degree `j`.
* `DCAG.AlgebraicGeometry.ProjKoszulComplex.koszulCoeff`: the matrix entries of the differential.
* `DCAG.AlgebraicGeometry.ProjKoszulComplex.koszulDiff`: the differential from degree `j` to degree
  `j + 1`.
* `DCAG.AlgebraicGeometry.ProjKoszulComplex.koszulComplex`: the complex.

## Main results

* `DCAG.AlgebraicGeometry.ProjKoszulComplex.koszulDiff_comp_koszulDiff`: the differential squares to
  zero.

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 0BQS](https://stacks.math.columbia.edu/tag/0BQS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.ProjKoszulComplex

universe u

open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.AlgebraicGeometry.ProjTrivialization

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

/-! ### Components of a composite of biproduct matrices -/

/-- The components of a composite of two morphisms between finite biproducts are given by the
product of matrices. -/
theorem biproduct_ι_comp_comp_π {C : Type*} [Category C] [Preadditive C]
    [HasFiniteBiproducts C] {J K L : Type} [Finite J] [Fintype K] [Finite L]
    (F : J → C) (G : K → C) (H : L → C) (φ : ⨁ F ⟶ ⨁ G) (ψ : ⨁ G ⟶ ⨁ H) (s : J) (u : L) :
    (biproduct.ι F s ≫ φ ≫ ψ) ≫ biproduct.π H u =
      ∑ t : K, (biproduct.ι F s ≫ φ ≫ biproduct.π G t) ≫
        (biproduct.ι G t ≫ ψ ≫ biproduct.π H u) :=
  calc (biproduct.ι F s ≫ φ ≫ ψ) ≫ biproduct.π H u
      = (biproduct.ι F s ≫ φ ≫ (∑ t : K, biproduct.π G t ≫ biproduct.ι G t) ≫ ψ) ≫
          biproduct.π H u := by rw [biproduct.total, Category.id_comp]
    _ = ∑ t : K, (biproduct.ι F s ≫ φ ≫ biproduct.π G t) ≫
          (biproduct.ι G t ≫ ψ ≫ biproduct.π H u) := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]

/-- If `f' ≫ g' = f ≫ g` and `z w + z' w' = 0`, then `(z f) ≫ (w g) + (z' f') ≫ (w' g') = 0`. -/
theorem zsmul_comp_add_zsmul_comp_eq_zero {C : Type*} [Category C] [Preadditive C]
    {P Q R : C} (f f' : P ⟶ Q) (g g' : Q ⟶ R) (hcomm : f' ≫ g' = f ≫ g) (z w z' w' : ℤ)
    (hzw : z * w + z' * w' = 0) :
    (z • f) ≫ (w • g) + (z' • f') ≫ (w' • g') = 0 := by
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, smul_smul, smul_smul, hcomm, ← add_zsmul, hzw, zero_zsmul]

variable (A : Type u) [CommRing A] (n : ℕ)

/-- The homogeneous ideal of a point of `Proj A[X₀, …, Xₙ]` is prime. -/
instance isPrime_toIdeal_koszul (x : ProjectiveSpectrum.top (polyGrading A n)) :
    x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

/-! ### Multiplication by a coordinate -/

/-- Multiplication by the coordinate `Xᵢ`, as a morphism `𝒪_X(d) ⟶ 𝒪_X(e)` of twisting sheaves on
`X = Proj A[X₀, …, Xₙ]`, for an integer `e` equal to `1 + d`. -/
def twistMulX (i : Fin (n + 1)) (d e : ℤ) (he : (1 : ℤ) + d = e) :
    twistingSheaf (polyGrading A n) d ⟶ twistingSheaf (polyGrading A n) e :=
  twistMulLeftIntOf (polyGrading A n) ⟨MvPolynomial.X i, X_mem_one A n i⟩ d e
    (by rw [Nat.cast_one]; exact he)

/-- Homogeneous elements of the same degree and value define the same multiplication map. -/
private theorem twistMulLeftIntOf_congr {k : ℕ} {α β : polyGrading A n k}
    (h : (α : MvPolynomial (Fin (n + 1)) A) = (β : MvPolynomial (Fin (n + 1)) A)) (d e : ℤ)
    (he he' : (k : ℤ) + d = e) :
    twistMulLeftIntOf (polyGrading A n) α d e he =
      twistMulLeftIntOf (polyGrading A n) β d e he' := by
  obtain rfl : α = β := Subtype.ext h
  rfl

/-- Multiplications by two coordinates commute. -/
theorem twistMulX_comp_comm (i i' : Fin (n + 1)) (d e g : ℤ) (he : (1 : ℤ) + d = e)
    (hg : (1 : ℤ) + e = g) :
    twistMulX A n i d e he ≫ twistMulX A n i' e g hg =
      twistMulX A n i' d e he ≫ twistMulX A n i e g hg :=
  have he' : ((1 : ℕ) : ℤ) + d = e := by rw [Nat.cast_one]; exact he
  have hg' : ((1 : ℕ) : ℤ) + e = g := by rw [Nat.cast_one]; exact hg
  (twistMulLeftIntOf_comp (polyGrading A n) ⟨MvPolynomial.X i, X_mem_one A n i⟩
      ⟨MvPolynomial.X i', X_mem_one A n i'⟩ d e g he' hg').trans
    ((twistMulLeftIntOf_congr A n (mul_comm _ _) d g _ _).trans
      (twistMulLeftIntOf_comp (polyGrading A n) ⟨MvPolynomial.X i', X_mem_one A n i'⟩
        ⟨MvPolynomial.X i, X_mem_one A n i⟩ d e g he' hg').symm)

/-! ### The terms and the differential -/

variable (a : ℤ)

/-- The family of copies of `𝒪_X(a+j)` indexed by the subsets of the coordinates with `j`
elements. -/
abbrev koszulFamily (j : ℤ) :
    koszulIndex (n + 1) j → SheafOfModules.{u} (projRingSheaf (polyGrading A n)) :=
  fun _ ↦ twistingSheaf (polyGrading A n) (a + j)

/-- The term of degree `j` of the Koszul complex: the direct sum of copies of `𝒪_X(a+j)` indexed by
the subsets of the coordinates with `j` elements. It is zero for `j` outside `[0, n+1]`. -/
abbrev koszulTerm (j : ℤ) : SheafOfModules.{u} (projRingSheaf (polyGrading A n)) :=
  ⨁ koszulFamily A n a j

/-- The entry of the Koszul differential for `s` and `t`: multiplication by `Xᵢ` with the Koszul
sign of `i` in `s` if `t` is `s` with a new element `i`, and zero otherwise. -/
def koszulCoeff (j : ℤ) (s : koszulIndex (n + 1) j) (t : koszulIndex (n + 1) (j + 1)) :
    twistingSheaf (polyGrading A n) (a + j) ⟶ twistingSheaf (polyGrading A n) (a + (j + 1)) :=
  ∑ i : Fin (n + 1), if t.1 = insert i s.1 ∧ i ∉ s.1 then
    koszulSign i s.1 • twistMulX A n i (a + j) (a + (j + 1)) (by ring) else 0

/-- If `t` is `s` with a new element `i`, the entry for `s` and `t` is multiplication by `Xᵢ` with
its sign. -/
theorem koszulCoeff_eq (j : ℤ) (s : koszulIndex (n + 1) j) (t : koszulIndex (n + 1) (j + 1))
    {i : Fin (n + 1)} (hi : i ∉ s.1) (ht : t.1 = insert i s.1) :
    koszulCoeff A n a j s t =
      koszulSign i s.1 • twistMulX A n i (a + j) (a + (j + 1)) (by ring) := by
  classical
  refine Eq.trans (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_) (ite_eq_left ⟨ht, hi⟩)
  intro b _ hb
  refine ite_eq_right fun h ↦ hb ?_
  have hbt : b ∈ insert i s.1 := ht ▸ h.1 ▸ Finset.mem_insert_self b s.1
  exact (Finset.mem_insert.1 hbt).resolve_right h.2

/-- If `t` is not `s` with a new element, the entry for `s` and `t` is zero. -/
theorem koszulCoeff_eq_zero (j : ℤ) (s : koszulIndex (n + 1) j)
    (t : koszulIndex (n + 1) (j + 1)) (h : ∀ i : Fin (n + 1), i ∉ s.1 → t.1 ≠ insert i s.1) :
    koszulCoeff A n a j s t = 0 :=
  Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hc ↦ h i hc.2 hc.1

/-- The differential of the Koszul complex from degree `j` to degree `j + 1`, with matrix entries
`koszulCoeff`. -/
def koszulDiff (j : ℤ) : koszulTerm A n a j ⟶ koszulTerm A n a (j + 1) :=
  biproduct.matrix (koszulCoeff A n a j)

/-- The component of `koszulDiff` from the summand of `s` to that of `t` is `koszulCoeff`. -/
theorem biproduct_ι_comp_koszulDiff_comp_π (j : ℤ) (s : koszulIndex (n + 1) j)
    (t : koszulIndex (n + 1) (j + 1)) :
    biproduct.ι (koszulFamily A n a j) s ≫ koszulDiff A n a j ≫
        biproduct.π (koszulFamily A n a (j + 1)) t =
      koszulCoeff A n a j s t := by
  rw [koszulDiff, ← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]

/-- The two composites from `s` to `s ∪ {i, i'}` cancel: both are multiplication by `Xᵢ Xᵢ'`, with
opposite signs. -/
private theorem signed_pair_cancel (j : ℤ) {i i' : Fin (n + 1)} (hii' : i ≠ i')
    {s : Finset (Fin (n + 1))} (hi : i ∉ s) (hi' : i' ∉ s)
    (h1 : (1 : ℤ) + (a + j) = a + (j + 1))
    (h2 : (1 : ℤ) + (a + (j + 1)) = a + (j + 1 + 1)) :
    (koszulSign i s • twistMulX A n i (a + j) (a + (j + 1)) h1) ≫
        (koszulSign i' (insert i s) •
          twistMulX A n i' (a + (j + 1)) (a + (j + 1 + 1)) h2) +
      (koszulSign i' s • twistMulX A n i' (a + j) (a + (j + 1)) h1) ≫
        (koszulSign i (insert i' s) •
          twistMulX A n i (a + (j + 1)) (a + (j + 1 + 1)) h2) = 0 :=
  zsmul_comp_add_zsmul_comp_eq_zero _ _ _ _
    (twistMulX_comp_comm A n i' i (a + j) (a + (j + 1)) (a + (j + 1 + 1)) h1 h2) _ _ _ _
    (koszulSign_pair_add_eq_zero hii' hi hi')

/-- The product of the entries for `s`, `t` and for `t`, `u` is zero unless `t` is `s` with a new
element and is contained in `u`. -/
private theorem koszulCoeff_comp_eq_zero_or (j : ℤ) (s : koszulIndex (n + 1) j)
    (u : koszulIndex (n + 1) (j + 1 + 1)) (t : koszulIndex (n + 1) (j + 1)) :
    koszulCoeff A n a j s t ≫ koszulCoeff A n a (j + 1) t u = 0 ∨
      ∃ i : Fin (n + 1), i ∉ s.1 ∧ t.1 = insert i s.1 ∧ t.1 ⊆ u.1 := by
  by_cases hts : ∃ i : Fin (n + 1), i ∉ s.1 ∧ t.1 = insert i s.1
  · obtain ⟨i, hi, hti⟩ := hts
    by_cases htu : t.1 ⊆ u.1
    · exact Or.inr ⟨i, hi, hti, htu⟩
    · refine Or.inl ((congrArg (CategoryStruct.comp _)
        (koszulCoeff_eq_zero A n a (j + 1) t u fun i' _ h ↦ ?_)).trans comp_zero)
      exact htu (by rw [h]; exact Finset.subset_insert i' t.1)
  · exact Or.inl ((congrArg (fun f ↦ f ≫ _)
      (koszulCoeff_eq_zero A n a j s t fun i hi h ↦ hts ⟨i, hi, h⟩)).trans zero_comp)

/-- If `s ⊆ u` and `u` has two elements more than `s`, then `u` is `s` with two new elements. -/
private theorem exists_eq_insert_insert {j : ℤ} {s : koszulIndex (n + 1) j}
    {u : koszulIndex (n + 1) (j + 1 + 1)} (hsu : s.1 ⊆ u.1) :
    ∃ i i' : Fin (n + 1), i ≠ i' ∧ i ∉ s.1 ∧ i' ∉ s.1 ∧ u.1 = insert i (insert i' s.1) := by
  obtain ⟨i, i', hii', hxy⟩ := Finset.card_eq_two.1 (show (u.1 \ s.1).card = 2 by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsu]
    have hs := s.2
    have hu := u.2
    lia)
  have hi : i ∈ u.1 \ s.1 := by simp [hxy]
  have hi' : i' ∈ u.1 \ s.1 := by simp [hxy]
  refine ⟨i, i', hii', (Finset.mem_sdiff.1 hi).2, (Finset.mem_sdiff.1 hi').2, ?_⟩
  rw [← Finset.sdiff_union_of_subset hsu, hxy, Finset.insert_union, Finset.singleton_union]

/-- If `u` is `s` with two new elements, the products of the entries for `s`, `t` and for `t`, `u`
have sum zero over all `t`. -/
private theorem sum_koszulCoeff_comp_eq_zero {j : ℤ} {s : koszulIndex (n + 1) j}
    {u : koszulIndex (n + 1) (j + 1 + 1)} {i i' : Fin (n + 1)} (hii' : i ≠ i') (hi : i ∉ s.1)
    (hi' : i' ∉ s.1) (hu : u.1 = insert i (insert i' s.1)) :
    ∑ t, koszulCoeff A n a j s t ≫ koszulCoeff A n a (j + 1) t u = 0 := by
  classical
  have hi₂ : i ∉ insert i' s.1 := by simp [hii', hi]
  have hi'₂ : i' ∉ insert i s.1 := by simp [hii'.symm, hi']
  have hne : koszulInsert s hi ≠ koszulInsert s hi' := fun h ↦ hi'₂ <| by
    rw [show insert i s.1 = insert i' s.1 from congrArg Subtype.val h]
    exact Finset.mem_insert_self i' s.1
  refine (Finset.sum_eq_add_of_mem (koszulInsert s hi) (koszulInsert s hi')
    (Finset.mem_univ _) (Finset.mem_univ _) hne fun t _ ht ↦ ?_).trans ?_
  · obtain h | ⟨k, hk, htk, htu⟩ := koszulCoeff_comp_eq_zero_or A n a j s u t
    · exact h
    have hku : k ∈ insert i (insert i' s.1) := hu ▸ htu (htk ▸ Finset.mem_insert_self k s.1)
    simp only [Finset.mem_insert, hk, or_false] at hku
    obtain rfl | rfl := hku
    · exact absurd (Subtype.ext htk) ht.1
    · exact absurd (Subtype.ext htk) ht.2
  · exact (congrArg₂ HAdd.hAdd
      (congrArg₂ CategoryStruct.comp (koszulCoeff_eq A n a j s _ hi rfl)
        (koszulCoeff_eq A n a (j + 1) _ u hi'₂ (hu.trans (Finset.insert_comm i i' s.1))))
      (congrArg₂ CategoryStruct.comp (koszulCoeff_eq A n a j s _ hi' rfl)
        (koszulCoeff_eq A n a (j + 1) _ u hi₂ hu))).trans
        (signed_pair_cancel A n a j hii' hi hi' (by ring) (by ring))

/-- Two consecutive differentials of the Koszul complex compose to zero. -/
theorem koszulDiff_comp_koszulDiff (j : ℤ) :
    koszulDiff A n a j ≫ koszulDiff A n a (j + 1) = 0 := by
  refine biproduct.hom_ext' _ _ fun s ↦ biproduct.hom_ext _ _ fun u ↦ ?_
  rw [comp_zero, zero_comp, biproduct_ι_comp_comp_π,
    Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) ↦
      congrArg₂ CategoryStruct.comp (biproduct_ι_comp_koszulDiff_comp_π A n a j s t)
        (biproduct_ι_comp_koszulDiff_comp_π A n a (j + 1) t u)]
  by_cases hsu : s.1 ⊆ u.1
  · obtain ⟨i, i', hii', hi, hi', hu⟩ := exists_eq_insert_insert n hsu
    exact sum_koszulCoeff_comp_eq_zero A n a hii' hi hi' hu
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    obtain h | ⟨k, _, htk, htu⟩ := koszulCoeff_comp_eq_zero_or A n a j s u t
    · exact h
    · exact absurd ((htk ▸ Finset.subset_insert k s.1).trans htu) hsu

/-! ### The complex -/

/-- The differential of the Koszul complex between arbitrary degrees: `koszulDiff` if the degrees
are consecutive, and zero otherwise. -/
def koszulD (j k : ℤ) : koszulTerm A n a j ⟶ koszulTerm A n a k :=
  if h : j + 1 = k then koszulDiff A n a j ≫ eqToHom (congrArg (koszulTerm A n a) h) else 0

/-- Between consecutive degrees `koszulD` is `koszulDiff`. -/
theorem koszulD_self (j : ℤ) : koszulD A n a j (j + 1) = koszulDiff A n a j := by
  rw [koszulD, dite_eq_left rfl, eqToHom_refl, Category.comp_id]

/-- Between degrees that are not consecutive `koszulD` is zero. -/
theorem koszulD_eq_zero (j k : ℤ) (h : ¬ j + 1 = k) : koszulD A n a j k = 0 :=
  dite_eq_right h

/-- The Koszul complex of the coordinates on `ℙⁿ_A`, twisted by `a`:

`0 ⟶ 𝒪_X(a) ⟶ … ⟶ 𝒪_X(a+j)^{⊕ binom(n+1, j)} ⟶ … ⟶ 𝒪_X(a+n+1) ⟶ 0`. -/
def koszulComplex : CochainComplex (SheafOfModules.{u} (projRingSheaf (polyGrading A n))) ℤ where
  X := koszulTerm A n a
  d := koszulD A n a
  shape i j h := koszulD_eq_zero A n a i j h
  d_comp_d' i j k hij hjk := by
    obtain rfl : j = i + 1 := hij.symm
    obtain rfl : k = i + 1 + 1 := hjk.symm
    rw [koszulD_self, koszulD_self, koszulDiff_comp_koszulDiff]

/-- The differential of `koszulComplex` from degree `j` to degree `j + 1` is `koszulDiff`. -/
theorem koszulComplex_d (j : ℤ) :
    (koszulComplex A n a).d j (j + 1) = koszulDiff A n a j :=
  koszulD_self A n a j

end DCAG.AlgebraicGeometry.ProjKoszulComplex

end
