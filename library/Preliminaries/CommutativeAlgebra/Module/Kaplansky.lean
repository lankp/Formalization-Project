/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/Kaplansky.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Set.Countable
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.Tactic.ENatToNat
public import Preliminaries.CommutativeAlgebra.Module.Projective.CountablyGenerated

/-!
# Projective modules over a local ring are free

A module has *free summands* if every element of a direct summand with a finite free complement lies
in a free direct summand of it. A countably generated module with free summands is free, and a
projective module over a local ring has them.

## Main definitions

* `Module.HasFreeSummands`: the property above, called (P) in Stacks 0591.

## Main results

* `Module.HasFreeSummands.free`: a countably generated module with free summands is free.
* `Module.exists_free_mem_isCompl_of_projective`: every element of a projective module over a local
  ring lies in a free direct summand.
* `Module.free_of_projective_of_isLocalRing`: Kaplansky's theorem.

## Implementation notes

Kaplansky's theorem is not an instance: with `Module.Projective.of_free` it would make a loop.

## References

* [Stacks Project, Tag 0591](https://stacks.math.columbia.edu/tag/0591)
* [Stacks Project, Tag 0592](https://stacks.math.columbia.edu/tag/0592)
* [Stacks Project, Tag 0593](https://stacks.math.columbia.edu/tag/0593)
-/

@[expose] public section

universe u v

section HasFreeSummands

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable (R M) in
/-- A module `M` has *free summands* if for every decomposition `M = N ⊕ N'` with `N'` finite free
every element of `N` lies in a free direct summand of `N`. This is property (P) of Stacks 0591. -/
def Module.HasFreeSummands : Prop :=
  ∀ N N' : Submodule R M, IsCompl N N' → Module.Free R N' → Module.Finite R N' →
    ∀ x ∈ N, ∃ F G : Submodule R M, Disjoint F G ∧ F ⊔ G = N ∧ Module.Free R F ∧ x ∈ F

/-- An element of a free direct summand `F` of `N` lies in a finite free direct summand of `N`. -/
private theorem exists_finite_free_summand_mem {N F G : Submodule R M} (hd : Disjoint F G)
    (hN : F ⊔ G = N) [Module.Free R F] {x : M} (hx : x ∈ F) :
    ∃ F₀ G₀ : Submodule R M, Disjoint F₀ G₀ ∧ F₀ ⊔ G₀ = N ∧ Module.Free R F₀ ∧
      Module.Finite R F₀ ∧ x ∈ F₀ := by
  let b := Module.Free.chooseBasis R F
  let s : Set (Module.Free.ChooseBasisIndex R F) := (b.repr ⟨x, hx⟩).support
  let S := Submodule.span R (b '' s)
  let C := Submodule.span R (b '' sᶜ)
  have hSC : Disjoint (S.map F.subtype) (C.map F.subtype) := Submodule.disjoint_map
    F.injective_subtype (b.linearIndependent.disjoint_span_image disjoint_compl_right)
  have hF : S.map F.subtype ⊔ C.map F.subtype = F := by
    rw [← Submodule.map_sup, ← Submodule.span_union, ← Set.image_union, Set.union_compl_self,
      Set.image_univ, b.span_eq, Submodule.map_subtype_top]
  have hfree : Module.Free R S := by
    change Module.Free R (Submodule.span R (b '' s))
    rw [Set.image_eq_range]
    exact .of_basis (.span (b.linearIndependent.comp _ Subtype.val_injective))
  have hfin : Module.Finite R S := .span_of_finite R ((Finset.finite_toSet _).image b)
  let e := Submodule.equivMapOfInjective F.subtype F.injective_subtype S
  exact ⟨_, C.map F.subtype ⊔ G, hSC.disjoint_sup_right_of_disjoint_sup_left (hF.symm ▸ hd),
    by rw [← sup_assoc, hF, hN], .of_equiv e, .equiv e,
    ⟨⟨x, hx⟩, Module.Basis.mem_span_repr_support b _, rfl⟩⟩

/-- A sequence of submodules is independent if each is disjoint from the sum of those before it. -/
private theorem iSupIndep_of_disjoint_biSup_range (F : ℕ → Submodule R M)
    (hF : ∀ n, Disjoint (⨆ i ∈ Finset.range n, F i) (F n)) : iSupIndep F := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    intro v hv hsum
    rw [Finset.sum_insert fun h ↦ (hm m h).false] at hsum
    have hs : ∑ j ∈ s, v j ∈ ⨆ i ∈ Finset.range m, F i := Submodule.sum_mem _ fun j hj ↦
      le_biSup (f := F) (Finset.mem_range.2 (hm j hj)) (hv j (Finset.mem_insert_of_mem hj))
    have h0 : v m = 0 := Submodule.disjoint_def.1 (hF m) _
      (eq_neg_of_add_eq_zero_left hsum ▸ Submodule.neg_mem _ hs) (hv m (Finset.mem_insert_self m s))
    rw [h0, zero_add] at hsum
    intro i hi
    obtain rfl | hi := Finset.mem_insert.1 hi
    · exact h0
    · exact ih v (fun j hj ↦ hv j (Finset.mem_insert_of_mem hj)) hsum i hi

/-- The sum of two disjoint free submodules is free. -/
private theorem free_sup_of_disjoint {A B : Submodule R M} (h : Disjoint A B) [Module.Free R A]
    [Module.Free R B] : Module.Free R ↥(A ⊔ B) := by
  have hinj : Function.Injective (A.subtype.coprod B.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _ (by simpa using h)]
    simp
  exact .of_equiv ((LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (Submodule.sup_eq_range A B).symm))

/-- If `M` has free summands, a finite free direct summand `P` and an element `y` lie in a finite
free direct summand `P ⊕ F` with `F` free. -/
private theorem Module.HasFreeSummands.exists_disjoint (h : Module.HasFreeSummands R M)
    (P : {P : Submodule R M // (∃ Q, IsCompl P Q) ∧ Module.Free R P ∧ Module.Finite R P}) (y : M) :
    ∃ (P' : {P : Submodule R M // (∃ Q, IsCompl P Q) ∧ Module.Free R P ∧ Module.Finite R P})
      (F : Submodule R M), Disjoint P.1 F ∧ P.1 ⊔ F = P'.1 ∧ y ∈ P'.1 ∧ Module.Free R F := by
  obtain ⟨P, ⟨Q, hPQ⟩, hfree, hfin⟩ := P
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (hPQ.sup_eq_top ▸ Submodule.mem_top (x := y))
  obtain ⟨F, G, hd, hQ, _, hqF⟩ := h Q P hPQ.symm hfree hfin q hq
  obtain ⟨F₀, G₀, hd₀, hQ₀, _, _, hqF₀⟩ := exists_finite_free_summand_mem hd hQ hqF
  have hPF : Disjoint P F₀ := hPQ.disjoint.mono_right (hQ₀ ▸ le_sup_left)
  refine ⟨⟨P ⊔ F₀, ⟨G₀, hd₀.disjoint_sup_left_of_disjoint_sup_right (hQ₀ ▸ hPQ.disjoint), ?_⟩,
    free_sup_of_disjoint hPF, inferInstance⟩, F₀, hPF, rfl,
    Submodule.add_mem_sup hp hqF₀, inferInstance⟩
  rw [codisjoint_iff, sup_assoc, hQ₀, hPQ.sup_eq_top]

/-- **Stacks 0591.** A countably generated module with free summands is free. -/
@[stacks 0591]
theorem Module.HasFreeSummands.free (h : Module.HasFreeSummands R M)
    (hM : ∃ s : Set M, s.Countable ∧ Submodule.span R s = ⊤) : Module.Free R M := by
  classical
  obtain ⟨s, hs, hspan⟩ := hM
  obtain ⟨x, hx⟩ := (hs.insert 0).exists_eq_range (Set.insert_nonempty 0 s)
  choose next F hdisj hsup hmem hfree using h.exists_disjoint
  let P (n : ℕ) := Nat.rec (motive := fun _ ↦ {P : Submodule R M //
    (∃ Q, IsCompl P Q) ∧ Module.Free R P ∧ Module.Finite R P})
    ⟨⊥, ⟨⊤, isCompl_bot_top⟩, inferInstance, inferInstance⟩ (fun n P ↦ next P (x n)) n
  let A (n : ℕ) : Submodule R M := F (P n) (x n)
  have hP (n : ℕ) : (P n).1 = ⨆ i ∈ Finset.range n, A i := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.iSup_insert, ← ih, sup_comm]
      exact (hsup (P n) (x n)).symm
  have hA : ⨆ n, A n = ⊤ := by
    rw [← top_le_iff, ← hspan, ← Submodule.span_insert_zero, hx, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    have hn : x n ∈ (P (n + 1)).1 := hmem (P n) (x n)
    exact iSup₂_le (fun j _ ↦ le_iSup A j) (hP (n + 1) ▸ hn)
  have hind := iSupIndep_of_disjoint_biSup_range A fun n ↦ hP n ▸ hdisj (P n) (x n)
  have (n : ℕ) : Module.Free R (A n) := hfree (P n) (x n)
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hA
  exact .of_basis (hint.collectedBasis fun n ↦ Module.Free.chooseBasis R (A n))

end HasFreeSummands

section FreeSummand

variable {R : Type u} [CommRing R] {P : Type v} [AddCommGroup P] [Module R P]

/-- A projective module `P` is a direct summand of `P →₀ R` in such a way that a given element `x`
has as few nonzero coordinates as possible. -/
private theorem exists_minimal_splitting [Module.Projective R P] (x : P) :
    ∃ (i : P →ₗ[R] (P →₀ R)) (π : (P →₀ R) →ₗ[R] P),
      (∀ w, π (i w) = w) ∧
        ∀ (i' : P →ₗ[R] (P →₀ R)) (π' : (P →₀ R) →ₗ[R] P),
          (∀ w, π' (i' w) = w) → (i x).support.card ≤ (i' x).support.card := by
  have hne :
    {n |
        ∃ (i : P →ₗ[R] (P →₀ R)) (π : (P →₀ R) →ₗ[R] P),
          (∀ w, π (i w) = w) ∧ (i x).support.card = n}.Nonempty := by
    obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R P›
    exact ⟨_, s, Finsupp.linearCombination R id, hs, rfl⟩
  obtain ⟨i, π, hπ, hcard⟩ := Nat.sInf_mem hne
  refine ⟨i, π, hπ, fun i' π' h ↦ ?_⟩
  rw [hcard]
  exact Nat.sInf_le ⟨i', π', h, rfl⟩

/-- If the number of nonzero coordinates of `x` is minimal, then none of them is a linear
combination of the others. -/
private theorem not_eq_sum_erase_of_minimal [DecidableEq P] (i : P →ₗ[R] (P →₀ R))
    (π : (P →₀ R) →ₗ[R] P) (hπ : ∀ w, π (i w) = w) (x : P)
    (hmin :
      ∀ (i' : P →ₗ[R] (P →₀ R)) (π' : (P →₀ R) →ₗ[R] P),
        (∀ w, π' (i' w) = w) → (i x).support.card ≤ (i' x).support.card)
    (j : P) (hj : j ∈ (i x).support) (c : P → R) :
    (i x) j ≠ ∑ k ∈ (i x).support.erase j, (i x) k * c k := by
  intro heq
  let φ : (P →₀ R) →ₗ[R] R := ∑ k ∈ (i x).support.erase j, c k • Finsupp.lapply k
  have hφ w : φ w = ∑ k ∈ (i x).support.erase j, c k * w k := by simp [φ, LinearMap.sum_apply]
  have hφj r : φ (Finsupp.single j r) = 0 := by
    rw [hφ]
    exact Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.ne_of_mem_erase hk).symm]
  let g : (P →₀ R) →ₗ[R] (P →₀ R) := LinearMap.id - φ.smulRight (Finsupp.single j 1)
  let g' : (P →₀ R) →ₗ[R] (P →₀ R) := LinearMap.id + φ.smulRight (Finsupp.single j 1)
  have hgg' w : g' (g w) = w := by simp [g, g', hφj]
  have hix : (g ∘ₗ i) x = Finsupp.erase j (i x) := by
    rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      hφ, Finsupp.erase_eq_sub_single, Finsupp.smul_single', mul_one, heq]
    simp only [mul_comm]
  have hle :=
    hmin (g ∘ₗ i) (π ∘ₗ g') (fun w ↦ by rw [LinearMap.comp_apply, LinearMap.comp_apply, hgg', hπ])
  rw [hix, Finsupp.support_erase] at hle
  exact (Finset.card_erase_lt_of_mem hj).not_ge hle

/-- Let `a` be a vector over a local ring none of whose entries is a linear combination of the
others. A matrix `B` with `a B = a` is invertible. -/
private theorem isUnit_det_of_vecMul_eq_self [IsLocalRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (a : n → R) (B : Matrix n n R) (hrel : ∀ k, ∑ j, a j * B j k = a k)
    (hA : ∀ (j : n) (c : n → R), a j ≠ ∑ k ∈ Finset.univ.erase j, a k * c k) : IsUnit B.det := by
  have hnu (j k : n) : ¬IsUnit ((1 : Matrix n n R) j k - B j k) := by
    intro hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    refine hA j (fun l ↦ (B l k - (1 : Matrix n n R) l k) * w) ?_
    have h1 : ∑ l, a l * (B l k - (1 : Matrix n n R) l k) = 0 := by
      simp [mul_sub, hrel, Matrix.one_apply]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at h1
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    linear_combination -w * h1 - a j * hw
  have hres : (IsLocalRing.residue R).mapMatrix B = 1 := by
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue R).mapMatrix, ← map_sub]
    ext j k
    refine (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 fun hu ↦ ?_)
    exact hnu j k (by simpa using hu.neg)
  refine (isUnit_map_iff (IsLocalRing.residue R) _).1 ?_
  rw [RingHom.map_det, hres, Matrix.det_one]
  exact isUnit_one

/-- Elements `y j` of `P` are a basis of a direct summand if a linear map `q : P → Rⁿ` takes them to
the rows of an invertible matrix. -/
private theorem exists_isCompl_span_range {n : Type*} [Fintype n] [DecidableEq n] (y : n → P)
    (q : P →ₗ[R] n → R) (h : IsUnit (Matrix.of fun j ↦ q (y j)).det) :
    LinearIndependent R y ∧ ∃ N' : Submodule R P, IsCompl (Submodule.span R (Set.range y)) N' := by
  let B : Matrix n n R := Matrix.of fun j ↦ q (y j)
  let r : P →ₗ[R] n → R := B⁻¹.vecMulLinear ∘ₗ q
  have hr (c : n → R) : r (Fintype.linearCombination R y c) = c := by
    have hq : q (Fintype.linearCombination R y c) = Matrix.vecMul c B := by
      rw [Fintype.linearCombination_apply, map_sum, Matrix.vecMul_eq_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul q _ _
    simp [r, hq, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv B h]
  refine ⟨linearIndependent_iff_injective_fintypeLinearCombination.2
    (Function.LeftInverse.injective hr), ?_⟩
  rw [← Fintype.range_linearCombination]
  have hidem : IsIdempotentElem (Fintype.linearCombination R y ∘ₗ r) :=
    LinearMap.ext fun x ↦ congrArg (Fintype.linearCombination R y) (hr (r x))
  have h := LinearMap.IsIdempotentElem.isCompl hidem
  rw [LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (Function.RightInverse.surjective hr))] at h
  exact ⟨_, h⟩

end FreeSummand

/-- **Stacks 0592.** Every element of a projective module over a local ring lies in a free direct
summand. -/
@[stacks 0592]
theorem Module.exists_free_mem_isCompl_of_projective {R : Type*} [CommRing R] [IsLocalRing R]
    {P : Type*} [AddCommGroup P] [Module R P] [Module.Projective R P] (x : P) :
    ∃ N : Submodule R P, x ∈ N ∧ Module.Free R N ∧ ∃ N' : Submodule R P, IsCompl N N' := by
  classical
  obtain ⟨i, π, hπ, hmin⟩ := exists_minimal_splitting (R := R) x
  let T : Finset P := (i x).support
  let y (j : T) : P := π (Finsupp.single (j : P) (1 : R))
  let q : P →ₗ[R] T → R := LinearMap.pi fun k ↦ Finsupp.lapply (k : P) ∘ₗ i
  have hx : x = ∑ j : T, i x j • y j := by
    conv_lhs => rw [← hπ x, ← Finsupp.sum_single (i x), Finsupp.sum, map_sum, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← map_smul, Finsupp.smul_single', mul_one]
  have hrel (k : T) : ∑ j : T, i x j * q (y j) k = i x k := by
    have h := congrArg (fun z ↦ q z k) hx
    simpa [q] using h.symm
  have hA (j : T) (c : T → R) : i x j ≠ ∑ k ∈ Finset.univ.erase j, i x k * c k := by
    intro h
    refine not_eq_sum_erase_of_minimal i π hπ x hmin j j.2
      (fun k ↦ if h : k ∈ T then c ⟨k, h⟩ else 0) ?_
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)] at h
    rw [Finset.sum_erase_eq_sub j.2, ← Finset.sum_coe_sort]
    simpa [T] using h
  obtain ⟨hli, hN⟩ := exists_isCompl_span_range y q
    (isUnit_det_of_vecMul_eq_self (fun j : T ↦ i x j) _ hrel hA)
  refine ⟨_, ?_, .of_basis (.span hli), hN⟩
  rw [hx]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-- A projective module over a local ring has free summands. -/
theorem Module.HasFreeSummands.of_projective {R : Type*} [CommRing R] [IsLocalRing R] {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Projective R M] : Module.HasFreeSummands R M := by
  intro N N' h _ _ x hx
  have : Module.Projective R N :=
    .of_split N.subtype (N.projectionOnto N' h) (N.projectionOnto_comp_subtype h)
  obtain ⟨F, hmem, _, G, hFG⟩ := exists_free_mem_isCompl_of_projective (R := R) (⟨x, hx⟩ : N)
  refine ⟨F.map N.subtype, G.map N.subtype,
    Submodule.disjoint_map N.injective_subtype hFG.disjoint, ?_,
    .of_equiv (Submodule.equivMapOfInjective N.subtype N.injective_subtype F), ⟨x, hx⟩, hmem, rfl⟩
  rw [← Submodule.map_sup, hFG.sup_eq_top, Submodule.map_subtype_top]

/-- **Stacks 0593** (Kaplansky). A projective module over a local ring is free. -/
@[stacks 0593, sga "3 VIA 2.1.3"]
theorem Module.free_of_projective_of_isLocalRing {R : Type u} {P : Type v} [CommRing R]
    [AddCommGroup P] [Module R P] [IsLocalRing R] [Module.Projective R P] : Module.Free R P :=
  (Module.forall_free_of_projective_iff_forall_free_of_projective_of_countable_span R).mpr
    (fun _ _ _ _ hM ↦ Module.HasFreeSummands.of_projective.free hM) P ‹_›
