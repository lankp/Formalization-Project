/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TopDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.LaurentCharts

/-!
# The Čech cohomology of a twisting sheaf in the top degree

Let `R` be a ring.  The Čech complex of `𝒪(d)` for the `n + 1` standard opens of the projective
space ends with the differential `s ↦ ∑ᵢ (-1)ⁱ sᵢ` from the sections over the opens `D₊(∏_{j ≠ i}
Tⱼ)` to those over `D₊(T₀ ⋯ Tₙ)`.  Its cokernel is free on the Laurent monomials of degree `d` with
negative exponents.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.negativeLaurentMonomials`: the vectors with sum `d` and entries
  `< 0`.
* `DCAG.ProjectiveSpace.Cohomology.negativeTwistPart`: the free module on these.
* `DCAG.ProjectiveSpace.Cohomology.topCechDiff`: the last differential.
* `DCAG.ProjectiveSpace.Cohomology.topCechCohomologyEquiv`: the isomorphism of its cokernel with
  `negativeTwistPart`.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.isCompl_negativeTwistPart`: `negativeTwistPart` is a complement
  of the image of `topCechDiff`.
* `DCAG.ProjectiveSpace.Cohomology.negativeTwistPart_eq_bot_of_le`: `negativeTwistPart` is zero for
  `d ≥ -n`.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public noncomputable section

open Finsupp

universe u

namespace DCAG.ProjectiveSpace.Cohomology

variable {R : Type u} [CommRing R] {n : ℕ} {d : ℤ}

section Monomials

/-- The vectors in `ℤⁿ⁺¹` with sum `d` and entries `< 0`, the exponents of the Laurent monomials of
degree `d` with negative exponents. -/
def negativeLaurentMonomials (n : ℕ) (d : ℤ) : Set (Fin (n + 1) → ℤ) :=
  {e | (∑ i, e i) = d ∧ ∀ i, e i < 0}

/-- A vector is in `negativeLaurentMonomials n d` if and only if its sum is `d` and its entries are
negative. -/
@[simp]
theorem mem_negativeLaurentMonomials {e : Fin (n + 1) → ℤ} :
    e ∈ negativeLaurentMonomials n d ↔ (∑ i, e i) = d ∧ ∀ i, e i < 0 :=
  Iff.rfl

/-- The monomials with negative exponents are among the monomials of the chart on which every
variable is invertible. -/
theorem negativeLaurentMonomials_subset_univ (n : ℕ) (d : ℤ) :
    negativeLaurentMonomials n d ⊆ laurentMonomials n d (Set.univ : Set (Fin (n + 1))) :=
  fun _ he => ⟨he.1, fun i hi => absurd (Set.mem_univ i) hi⟩

/-- The monomials of the chart on which every variable but `Tᵢ` is invertible are the Laurent
monomials of degree `d` with exponent of `Tᵢ` at least zero. -/
theorem laurentMonomials_compl_singleton (n : ℕ) (d : ℤ) (i : Fin (n + 1)) :
    laurentMonomials n d ({i}ᶜ : Set (Fin (n + 1))) =
      {e : Fin (n + 1) → ℤ | (∑ j, e j) = d ∧ 0 ≤ e i} := by
  ext e
  simp only [mem_laurentMonomials, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff,
    not_not]
  refine ⟨fun h => ⟨h.1, h.2 i rfl⟩, fun h => ⟨h.1, fun j hj => ?_⟩⟩
  subst hj
  exact h.2

/-- A Laurent monomial of degree `d` has a nonnegative exponent or only negative exponents. -/
theorem laurentMonomials_univ_eq_union (n : ℕ) (d : ℤ) :
    laurentMonomials n d (Set.univ : Set (Fin (n + 1))) =
      (⋃ i, laurentMonomials n d ({i}ᶜ : Set (Fin (n + 1)))) ∪ negativeLaurentMonomials n d := by
  ext e
  simp only [laurentMonomials_univ, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
    laurentMonomials_compl_singleton, mem_negativeLaurentMonomials]
  refine ⟨fun he => ?_, ?_⟩
  · rcases forall_or_exists_not (fun i => e i < 0) with h | ⟨i, hi⟩
    · exact Or.inr ⟨he, h⟩
    · exact Or.inl ⟨i, he, not_lt.1 hi⟩
  · rintro (⟨_, hi, _⟩ | ⟨hsum, _⟩)
    · exact hi
    · exact hsum

/-- A monomial with negative exponents is in no chart on which every variable but one is invertible.
-/
theorem disjoint_negativeLaurentMonomials (n : ℕ) (d : ℤ) :
    Disjoint (⋃ i, laurentMonomials n d ({i}ᶜ : Set (Fin (n + 1))))
      (negativeLaurentMonomials n d) := by
  rw [Set.disjoint_left]
  rintro e he hneg
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 he
  rw [laurentMonomials_compl_singleton] at hi
  exact absurd hi.2 (not_le.2 (hneg.2 i))

/-- There is a Laurent monomial of degree `d` in `n + 1` variables with negative exponents if and
only if `d ≤ -n - 1`. -/
theorem negativeLaurentMonomials_eq_empty_iff (n : ℕ) (d : ℤ) :
    negativeLaurentMonomials n d = ∅ ↔ -(n : ℤ) ≤ d := by
  refine ⟨fun h => ?_, fun hd => Set.eq_empty_iff_forall_notMem.2 fun e he => ?_⟩
  · by_contra hd
    rw [not_le] at hd
    refine Set.eq_empty_iff_forall_notMem.1 h
      (Function.update (fun _ => (-1 : ℤ)) 0 (d + n)) ⟨?_, fun i => ?_⟩
    · have hc : ((Finset.univ : Finset (Fin (n + 1))) \ {0}).card = n := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      rw [Finset.sum_update_of_mem (Finset.mem_univ 0), Finset.sum_const, hc, nsmul_eq_mul]
      ring
    · rcases eq_or_ne i 0 with hi | hi
      · subst hi; simpa using by lia
      · simp only [Function.update_of_ne hi]
        lia
  · have hle : (∑ i, e i) ≤ ∑ _i : Fin (n + 1), (-1 : ℤ) :=
      Finset.sum_le_sum fun i _ => by have := he.2 i; lia
    rw [he.1, Finset.sum_const, nsmul_eq_mul] at hle
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hle
    lia

end Monomials

section Charts

variable (R n d)

/-- The free module on the Laurent monomials of degree `d` with negative exponents. -/
def negativeTwistPart (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    Submodule R ((Fin (n + 1) → ℤ) →₀ R) :=
  Finsupp.supported R R (negativeLaurentMonomials n d)

/-- The module `negativeTwistPart R n d` is contained in the sections over `D₊(T₀ ⋯ Tₙ)`. -/
theorem negativeTwistPart_le_twistChart_univ :
    negativeTwistPart R n d ≤ twistChart R n d (Set.univ : Set (Fin (n + 1))) :=
  Finsupp.supported_mono (negativeLaurentMonomials_subset_univ n d)

/-- The homomorphism `s ↦ ∑ᵢ (-1)ⁱ sᵢ` from the families of sections of `𝒪(d)` over the opens
`D₊(∏_{j ≠ i} Tⱼ)` to the sections over `D₊(T₀ ⋯ Tₙ)`. -/
def topCechDiff (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    (∀ i : Fin (n + 1), twistChart R n d ({i}ᶜ : Set (Fin (n + 1)))) →ₗ[R]
      ((Fin (n + 1) → ℤ) →₀ R) :=
  ∑ i : Fin (n + 1), ((-1 : R) ^ (i : ℕ)) •
    ((twistChart R n d ({i}ᶜ : Set (Fin (n + 1)))).subtype ∘ₗ LinearMap.proj i)

/-- `topCechDiff R n d` sends `s` to the alternating sum `∑ᵢ (-1)ⁱ sᵢ`. -/
@[simp]
theorem topCechDiff_apply
    (s : ∀ i : Fin (n + 1), twistChart R n d ({i}ᶜ : Set (Fin (n + 1)))) :
    topCechDiff R n d s =
      ∑ i : Fin (n + 1), ((-1 : R) ^ (i : ℕ)) • (s i : (Fin (n + 1) → ℤ) →₀ R) := by
  simp [topCechDiff]

/-- The image of `topCechDiff` is the sum of the modules of sections over the opens `D₊(∏_{j ≠ i}
Tⱼ)`. -/
theorem range_topCechDiff :
    LinearMap.range (topCechDiff R n d) =
      ⨆ i, twistChart R n d ({i}ᶜ : Set (Fin (n + 1))) := by
  refine le_antisymm ?_ (iSup_le fun i x hx => ?_)
  · rintro x ⟨s, rfl⟩
    rw [topCechDiff_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (le_iSup (fun j => twistChart R n d ({j}ᶜ : Set (Fin (n + 1)))) i (s i).2)
  · refine ⟨Pi.single i ⟨((-1 : R) ^ (i : ℕ)) • x, Submodule.smul_mem _ _ hx⟩, ?_⟩
    rw [topCechDiff_apply, Finset.sum_eq_single i
      (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (fun h => absurd (Finset.mem_univ i) h)]
    rw [Pi.single_eq_same]
    change ((-1 : R) ^ (i : ℕ)) • (((-1 : R) ^ (i : ℕ)) • x) = x
    rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

/-- The image of `topCechDiff` is the free module on the Laurent monomials of degree `d` with a
nonnegative exponent. -/
private theorem range_topCechDiff_eq_supported :
    LinearMap.range (topCechDiff R n d) = Finsupp.supported R R
      (⋃ i, laurentMonomials n d ({i}ᶜ : Set (Fin (n + 1)))) := by
  exact (range_topCechDiff R n d).trans (Finsupp.supported_iUnion _).symm

/-- The image of `topCechDiff` is contained in the sections over `D₊(T₀ ⋯ Tₙ)`. -/
theorem range_topCechDiff_le_twistChart_univ :
    LinearMap.range (topCechDiff R n d) ≤
      twistChart R n d (Set.univ : Set (Fin (n + 1))) := by
  rw [range_topCechDiff]
  exact iSup_le fun i => twistChart_mono (Set.subset_univ _)

/-- The sections over `D₊(T₀ ⋯ Tₙ)` are the sum of the image of `topCechDiff` and
`negativeTwistPart`. -/
theorem topCechDiff_sup_negativeTwistPart :
    LinearMap.range (topCechDiff R n d) ⊔ negativeTwistPart R n d =
      twistChart R n d (Set.univ : Set (Fin (n + 1))) := by
  rw [range_topCechDiff_eq_supported, negativeTwistPart, twistChart,
    ← Finsupp.supported_union, ← laurentMonomials_univ_eq_union]

/-- The image of `topCechDiff` and `negativeTwistPart` intersect in zero. -/
theorem topCechDiff_disjoint_negativeTwistPart :
    Disjoint (LinearMap.range (topCechDiff R n d)) (negativeTwistPart R n d) := by
  rw [range_topCechDiff_eq_supported]
  exact Finsupp.disjoint_supported_supported (disjoint_negativeLaurentMonomials n d)

/-- The module `negativeTwistPart R n d` is zero for `d ≥ -n`. -/
theorem negativeTwistPart_eq_bot_of_le (hd : -(n : ℤ) ≤ d) :
    negativeTwistPart R n d = ⊥ := by
  rw [negativeTwistPart, (negativeLaurentMonomials_eq_empty_iff n d).2 hd,
    Finsupp.supported_empty]

/-- The module `negativeTwistPart R n d` is zero for `d ≥ 0`. -/
theorem negativeTwistPart_eq_bot_of_nonneg (hd : 0 ≤ d) :
    negativeTwistPart R n d = ⊥ :=
  negativeTwistPart_eq_bot_of_le R n d (le_trans (by lia) hd)

/-- In the sections over `D₊(T₀ ⋯ Tₙ)`, `negativeTwistPart` is a complement of the image of
`topCechDiff`. -/
theorem isCompl_negativeTwistPart :
    IsCompl
      ((LinearMap.range (topCechDiff R n d)).comap
        (twistChart R n d (Set.univ : Set (Fin (n + 1)))).subtype)
      ((negativeTwistPart R n d).comap
        (twistChart R n d (Set.univ : Set (Fin (n + 1)))).subtype) := by
  constructor
  · rw [_root_.disjoint_iff, ← Submodule.comap_inf,
      _root_.disjoint_iff.1 (topCechDiff_disjoint_negativeTwistPart R n d),
      Submodule.comap_bot, Submodule.ker_subtype]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : (x : (Fin (n + 1) → ℤ) →₀ R) ∈
        LinearMap.range (topCechDiff R n d) ⊔ negativeTwistPart R n d := by
      rw [topCechDiff_sup_negativeTwistPart]
      exact x.2
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx
    refine Submodule.mem_sup.2
      ⟨⟨y, range_topCechDiff_le_twistChart_univ R n d hy⟩, hy,
        ⟨z, negativeTwistPart_le_twistChart_univ R n d hz⟩, hz, Subtype.ext hyz⟩

/-- The isomorphism of the cokernel of `topCechDiff` with the free module on the Laurent monomials
of degree `d` with negative exponents. -/
def topCechCohomologyEquiv :
    (↥(twistChart R n d (Set.univ : Set (Fin (n + 1)))) ⧸
        (LinearMap.range (topCechDiff R n d)).comap
          (twistChart R n d (Set.univ : Set (Fin (n + 1)))).subtype) ≃ₗ[R]
      negativeTwistPart R n d :=
  (Submodule.quotientEquivOfIsCompl _ _ (isCompl_negativeTwistPart R n d)).trans
    (Submodule.comapSubtypeEquivOfLe (negativeTwistPart_le_twistChart_univ R n d))

/-- The basis of `negativeTwistPart` given by the monomials. -/
def negativeTwistPartEquivFinsupp :
    negativeTwistPart R n d ≃ₗ[R] (negativeLaurentMonomials n d →₀ R) :=
  Finsupp.supportedEquivFinsupp _

end Charts

end DCAG.ProjectiveSpace.Cohomology

end
