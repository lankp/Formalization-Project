/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.LinearAlgebra.GradedTensorRank
public import Preliminaries.CommutativeAlgebra.PowerSeries.ProductExponents
public import Preliminaries.DividedPowerAlgebra.TateResolution.StageDecomposition
public import Preliminaries.DividedPowerAlgebra.TateResolution.StandardBasis

/-!
# The tensor product decomposition of a divided power polynomial algebra

For a graded divided power polynomial algebra $P\langle X\rangle$, where `P` is the image of the
ground ring `R`, the multiplication gives isomorphisms
$P\langle V\rangle\otimes P\langle x\rangle\cong P\langle V,x\rangle$ for finite sets `V` of
variables and $x\notin V$, so that $P\langle V\rangle=\bigotimes_{x\in V}P\langle x\rangle$.  In the
statements on ranks, $R\to P$ is bijective.  For an `R`-algebra `k` which is a field and $k\langle
V\rangle=P\langle V\rangle\otimes_Rk$, this gives
$$\sum_n\operatorname{rank}_k(k\langle V\rangle_n)t^n
  =\prod_{x\in V}\sum_n\operatorname{rank}_k(k\langle x\rangle_n)t^n,$$
where the factor of `x` is $1+t^{|x|}$ for odd $|x|$ and $1/(1-t^{|x|})$ for even $|x|$.

## Main definitions

* `…GradedDividedPowerPolynomial.stageTensorEquiv`:
  $P\langle V\rangle\otimes P\langle x\rangle\cong P\langle V,x\rangle$, in each degree.
* `…GradedDividedPowerPolynomial.fiberTensorEquiv`:
  $k\langle V\rangle\otimes_kk\langle x\rangle\cong k\langle V,x\rangle$, in each degree.

## Main results

* `…GradedDividedPowerPolynomial.rankSeries_fiber_singleton`: the series of $k\langle x\rangle$.
* `…GradedDividedPowerPolynomial.rankSeries_fiber`: the series of $k\langle V\rangle$.

## Implementation notes

The algebra $P\langle V\rangle$ is AxiomMath's `GradedDividedPowerPolynomial.stage`, with the pieces
`stageGrade`; the pieces of a graded tensor product are `GradedModule.tensorPiece`.  The tensor
product over a finite set `V` is formed by adding one variable at a time.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Theorem 7.1.3.

## Tags

divided powers, tensor product, Hilbert series, Tate resolution
-/

@[expose] public section

universe u v w

open DirectSum TensorProduct Finset

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} (G : GradedDividedPowerPolynomial 𝒜 γ ι)

/-- The elements of degree `m` of $P\langle V,x\rangle$ are sums of the elements $a\,x^{(k)}$ with
`a` homogeneous in $P\langle V\rangle$ and $|a|+k|x|=m$. -/
theorem stageGrade_insert_le {V W : Finset G.Variable} {j : G.Variable} (hj : j ∉ V)
    (hW : ∀ i, i ∈ W ↔ i = j ∨ i ∈ V) {m : ℕ} {N : Submodule R A}
    (hN : ∀ i k, i + k * G.varDegree j = m → (Odd (G.varDegree j) → k ≤ 1) →
      ∀ a ∈ G.stageGrade V i, a * G.variablePower j k ∈ N) : G.stageGrade W m ≤ N := by
  intro c hc
  rcases Nat.even_or_odd (G.varDegree j) with he | ho
  · obtain ⟨K, b, hK, hb, rfl⟩ := (even_decomposition hj he hW).1 m c hc
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hk' : Odd (G.varDegree j) → k ≤ 1 := fun ho ↦ absurd he (Nat.not_even_iff_odd.2 ho)
    rw [IsStrictlyGradedComm.graded_comm (G.variablePower_mem_grade j k hk') (hb k hk).1,
      ((he.mul_left k).mul_right _).neg_one_pow, one_smul]
    exact hN _ k (Nat.sub_add_cancel (hK k hk)) hk' _ (hb k hk)
  · obtain ⟨b₀, b₁, h₀, h₁, hle, rfl⟩ := (odd_decomposition hj ho hW).1 m c hc
    refine N.add_mem (by simpa using hN m 0 (by simp) (fun _ ↦ zero_le_one) b₀ h₀) ?_
    rcases hle with hle | rfl
    · simpa using hN _ 1 (by rw [one_mul, Nat.sub_add_cancel hle]) (fun _ ↦ le_rfl) b₁ h₁
    · rw [zero_mul]
      exact N.zero_mem

/-- The coefficients in $P\langle V\rangle$ of the powers $x^{(k)}$ of a variable outside `V` are
unique. -/
theorem eq_zero_of_sum_mul_variablePower_eq_zero {V : Finset G.Variable} {j : G.Variable}
    (hj : j ∉ V) {s : Finset ℕ} (hs : ∀ k ∈ s, Odd (G.varDegree j) → k ≤ 1) {a : ℕ → A}
    (ha : ∀ k, a k ∈ G.stage V) (h : ∑ k ∈ s, a k * G.variablePower j k = 0) :
    ∀ k ∈ s, a k = 0 := by
  classical
  rcases Nat.even_or_odd (G.varDegree j) with he | ho
  · simp only [G.variablePower_of_even he] at h
    exact (stage_insert_even_decomposition G V (insert j V) j hj (fun _ ↦ mem_insert) he).2 s a ha h
  · let b : ℕ → A := fun k ↦ if k ∈ s then a k else 0
    have hb (k) : b k ∈ G.stage V := by
      simp only [b]
      split_ifs
      · exact ha k
      · exact zero_mem _
    have hsum : b 0 + b 1 * G.generator j = 0 := by
      have h2 : ∑ k ∈ range 2, b k * G.variablePower j k = 0 := by
        rw [← h, ← Finset.sum_subset (s₁ := s) (s₂ := range 2)
          (fun k hk ↦ mem_range.2 (Nat.lt_succ_of_le (hs k hk ho)))
          fun k _ hk ↦ by simp only [b, ite_eq_right hk, zero_mul]]
        exact Finset.sum_congr rfl fun k hk ↦ by simp only [b, ite_eq_left hk]
      simpa [Finset.sum_range_succ] using h2
    have h01 := (stage_insert_odd_decomposition G V (insert j V) j hj (fun _ ↦ mem_insert) ho).2
      _ _ (hb 0) (hb 1) hsum
    intro k hk
    have : k = 0 ∨ k = 1 := by have := hs k hk ho; lia
    rcases this with rfl | rfl
    · simpa [b, hk] using h01.1
    · simpa [b, hk] using h01.2

/-- An element of degree `q` of $P\langle x\rangle$ is a multiple of $x^{(k)}$, $k|x|=q$, when
$P$ is the image of the ground ring, and zero if there is no such power. -/
theorem exists_eq_smul_variablePower_of_mem_stageGrade_singleton
    (hP : Function.Surjective (algebraMap R P)) (j : G.Variable) {q : ℕ} {y : A}
    (hy : y ∈ G.stageGrade {j} q) : ∃ r : R, y = r • G.variablePower j (q / G.varDegree j) ∧
      (r ≠ 0 → q / G.varDegree j * G.varDegree j = q ∧
        (Odd (G.varDegree j) → q / G.varDegree j ≤ 1)) := by
  classical
  let N : Submodule R A :=
    if q / G.varDegree j * G.varDegree j = q ∧ (Odd (G.varDegree j) → q / G.varDegree j ≤ 1) then
      Submodule.span R {G.variablePower j (q / G.varDegree j)} else ⊥
  have hN : y ∈ N := by
    refine G.stageGrade_insert_le (V := ∅) (W := {j}) (j := j) (notMem_empty j) (by simp)
      (fun i k hik hk a ha ↦ ?_) hy
    obtain ⟨p, rfl⟩ := G.mem_stage_empty_iff.1 ha.2
    obtain ⟨r, rfl⟩ := hP p
    rw [ι.commutes, ← Algebra.smul_def]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hq : q / G.varDegree j = k := by
        rw [← hik, zero_add, Nat.mul_div_cancel _ (G.varDegree_pos j)]
      simp only [N, hq]
      rw [ite_eq_left ⟨by lia, hk⟩]
      exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
    · have h0 := DirectSum.decompose_of_mem_ne 𝒜 ha.1 hi.ne'
      rw [DirectSum.decompose_of_mem_same 𝒜 (G.coefficient_mem _), ι.commutes] at h0
      rw [Algebra.smul_def, h0, zero_mul]
      exact N.zero_mem
  by_cases h : q / G.varDegree j * G.varDegree j = q ∧ (Odd (G.varDegree j) → q / G.varDegree j ≤ 1)
  · simp only [N, ite_eq_left h] at hN
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hN
    exact ⟨r, rfl, fun _ ↦ h⟩
  · simp only [N, ite_eq_right h, Submodule.mem_bot] at hN
    exact ⟨0, by rw [hN, zero_smul], fun h ↦ (h rfl).elim⟩

/-- The multiplication $\bigoplus_{p+q=n}P\langle V\rangle_p\otimes P\langle x\rangle_q\to
P\langle W\rangle_n$, for sets of variables with $V\cup\{x\}\subseteq W$. -/
noncomputable def stageMul {V W : Finset G.Variable} {j : G.Variable} (hV : V ⊆ W) (hj : j ∈ W)
    (n : ℕ) : GradedModule.tensorPiece R (fun n ↦ G.stageGrade V n) (fun n ↦ G.stageGrade {j} n) n
      →ₗ[R] G.stageGrade W n :=
  DirectSum.toModule R _ _ fun p ↦ TensorProduct.lift <| LinearMap.mk₂ R
    (fun a b ↦ ⟨a * b, by
      have h := SetLike.mul_mem_graded a.2.1 b.2.1
      rwa [mem_antidiagonal.1 p.2] at h,
      mul_mem (G.stage_mono hV a.2.2) (G.stage_mono (singleton_subset_iff.2 hj) b.2.2)⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _)

/-- For finite sets $V\subseteq W$ of variables and a variable $x\in W$, the multiplication map
$\bigoplus_{p+q=n}P\langle V\rangle_p\otimes P\langle x\rangle_q\to P\langle W\rangle_n$ sends
$a \otimes b$ to the product $a b$ in `P⟨X⟩`. -/
@[simp]
theorem coe_stageMul_of_tmul {V W : Finset G.Variable} {j : G.Variable} (hV : V ⊆ W) (hj : j ∈ W)
    (n : ℕ) (p : antidiagonal n) (a : G.stageGrade V p.1.1) (b : G.stageGrade {j} p.1.2) :
    (G.stageMul hV hj n (DirectSum.lof R _ (fun p : antidiagonal n ↦
      G.stageGrade V p.1.1 ⊗[R] G.stageGrade {j} p.1.2) p (a ⊗ₜ b)) : A) = a * b := by
  rw [stageMul]
  exact congrArg (fun x : G.stageGrade W n ↦ (x : A)) (DirectSum.toModule_lof
    (M := fun p : antidiagonal n ↦ G.stageGrade V p.1.1 ⊗[R] G.stageGrade {j} p.1.2) R p (a ⊗ₜ b))

/-- Every element of $P\langle V\rangle_l\otimes P\langle x\rangle_m$ is a pure tensor
$a\otimes x^{(k)}$ with $k|x|=m$, and it is zero if there is no such power. -/
private theorem exists_eq_tmul_of_stageGrade_singleton (hP : Function.Surjective (algebraMap R P))
    (V : Finset G.Variable) (j : G.Variable) (l m : ℕ)
    (t : G.stageGrade V l ⊗[R] G.stageGrade {j} m) :
    ∃ (a : G.stageGrade V l) (b : G.stageGrade {j} m), t = a ⊗ₜ b ∧
      (m / G.varDegree j * G.varDegree j = m ∧ (Odd (G.varDegree j) → m / G.varDegree j ≤ 1) →
        (b : A) = G.variablePower j (m / G.varDegree j)) ∧
      (¬(m / G.varDegree j * G.varDegree j = m ∧
        (Odd (G.varDegree j) → m / G.varDegree j ≤ 1)) → a = 0) := by
  by_cases h : m / G.varDegree j * G.varDegree j = m ∧
      (Odd (G.varDegree j) → m / G.varDegree j ≤ 1)
  · let w : G.stageGrade {j} m := ⟨G.variablePower j (m / G.varDegree j),
      by simpa only [h.1] using G.variablePower_mem_grade j (m / G.varDegree j) h.2,
      G.variablePower_mem_stage (mem_singleton_self j) _⟩
    suffices ∃ a, t = a ⊗ₜ w by
      obtain ⟨a, ha⟩ := this
      exact ⟨a, w, ha, fun _ ↦ rfl, fun h' ↦ (h' h).elim⟩
    induction t with
    | tmul a y =>
      obtain ⟨r, hr, -⟩ := G.exists_eq_smul_variablePower_of_mem_stageGrade_singleton hP j y.2
      obtain rfl : y = r • w := Subtype.ext hr
      exact ⟨r • a, (smul_tmul r a w).symm⟩
    | add t t' ht ht' =>
      obtain ⟨a, rfl⟩ := ht
      obtain ⟨a', rfl⟩ := ht'
      exact ⟨a + a', (add_tmul _ _ _).symm⟩
  · refine ⟨0, 0, ?_, fun h' ↦ (h h').elim, fun _ ↦ rfl⟩
    rw [zero_tmul]
    induction t with
    | tmul a y =>
      obtain ⟨r, hr, hr0⟩ :=
        G.exists_eq_smul_variablePower_of_mem_stageGrade_singleton hP j y.2
      obtain rfl : r = 0 := by_contra fun h' ↦ h (hr0 h')
      obtain rfl : y = 0 := Subtype.ext (hr.trans (zero_smul _ _))
      exact tmul_zero _ _
    | add t t' ht ht' => rw [ht, ht', add_zero]

/-- A family indexed by the pairs $(l,m)$ with $l+m=n$ as a function of the exponent $k=m/|x|$. -/
private theorem exists_forall_apply_div_eq {V : Finset G.Variable} (j : G.Variable) {n : ℕ}
    (a : ∀ p : antidiagonal n, G.stageGrade V p.1.1) :
    ∃ a' : ℕ → A, (∀ k, a' k ∈ G.stage V) ∧ ∀ p : antidiagonal n,
      p.1.2 / G.varDegree j * G.varDegree j = p.1.2 → a' (p.1.2 / G.varDegree j) = a p := by
  let a' (k : ℕ) : A := if h : k * G.varDegree j ≤ n then
    a ⟨(n - k * G.varDegree j, k * G.varDegree j), mem_antidiagonal.2 (Nat.sub_add_cancel h)⟩
    else 0
  refine ⟨a', fun k ↦ ?_, fun p hp ↦ ?_⟩
  · simp only [a']
    split_ifs
    · exact (a _).2.2
    · exact zero_mem _
  · have h2 := mem_antidiagonal.1 p.2
    have hle : p.1.2 / G.varDegree j * G.varDegree j ≤ n := by rw [hp]; lia
    simp only [a', dite_eq_left hle]
    have : (⟨(n - p.1.2 / G.varDegree j * G.varDegree j, p.1.2 / G.varDegree j * G.varDegree j),
        mem_antidiagonal.2 (Nat.sub_add_cancel hle)⟩ : antidiagonal n) = p :=
      Subtype.ext (Prod.ext (by simp only [hp]; lia) hp)
    exact congrArg (fun q ↦ (a q : A)) this

private theorem injOn_div_of_mul_eq (n d : ℕ) :
    Set.InjOn (fun p : antidiagonal n ↦ p.1.2 / d) {p | p.1.2 / d * d = p.1.2} :=
  fun p hp q hq h ↦ by
    have h1 := mem_antidiagonal.1 p.2
    have h2 := mem_antidiagonal.1 q.2
    have h3 : p.1.2 = q.1.2 := by rw [← hp.out, ← hq.out, show p.1.2 / d = q.1.2 / d from h]
    exact Subtype.ext (Prod.ext (by lia) h3)

/-- The powers of a variable outside `V` are linearly independent over $P\langle V\rangle$, for sums
over pairs $(l,m)$ with $l+m=n$: if $\sum a_{l,m}x^{(m/|x|)}=0$ with $a_{l,m}\in P\langle
V\rangle_l$, where $|x|$ divides `m`, and $m\le|x|$ if $|x|$ is odd, then the $a_{l,m}$ vanish. -/
private theorem eq_zero_of_sum_antidiagonal_mul_variablePower_eq_zero {V : Finset G.Variable}
    {j : G.Variable} (hj : j ∉ V) {n : ℕ} (a : ∀ p : antidiagonal n, G.stageGrade V p.1.1)
    {F : Finset (antidiagonal n)} (hF : ∀ p ∈ F, p.1.2 / G.varDegree j * G.varDegree j = p.1.2 ∧
      (Odd (G.varDegree j) → p.1.2 / G.varDegree j ≤ 1))
    (h0 : ∑ p ∈ F, (a p : A) * G.variablePower j (p.1.2 / G.varDegree j) = 0)
    {p : antidiagonal n} (hp : p ∈ F) : a p = 0 := by
  classical
  obtain ⟨a', hmem, ha'⟩ := G.exists_forall_apply_div_eq j a
  have hinj : Set.InjOn (fun p : antidiagonal n ↦ p.1.2 / G.varDegree j) F :=
    (injOn_div_of_mul_eq n (G.varDegree j)).mono fun p hp ↦ (hF p hp).1
  have key := G.eq_zero_of_sum_mul_variablePower_eq_zero hj (a := a')
    (s := F.image fun p ↦ p.1.2 / G.varDegree j) (fun k hk ↦ by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hk
      exact (hF p hp).2) hmem (by
      rw [Finset.sum_image hinj]
      exact (Finset.sum_congr rfl fun p hp ↦ by rw [ha' p (hF p hp).1]).trans h0)
  exact Subtype.ext ((ha' p (hF p hp).1).symm.trans (key _ (mem_image_of_mem _ hp)))

private theorem injective_stageMul (hP : Function.Surjective (algebraMap R P))
    {V W : Finset G.Variable} {j : G.Variable} (hj : j ∉ V) (hV : V ⊆ W) (hW : j ∈ W) (n : ℕ) :
    Function.Injective (G.stageMul hV hW n) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  choose a b hab hb ha using fun p : antidiagonal n ↦
    G.exists_eq_tmul_of_stageGrade_singleton hP V j p.1.1 p.1.2 (z p)
  have hzsum : z = ∑ p, DirectSum.lof R _ (fun p : antidiagonal n ↦
      G.stageGrade V p.1.1 ⊗[R] G.stageGrade {j} p.1.2) p (a p ⊗ₜ b p) := by
    conv_lhs => rw [← DirectSum.sum_univ_of z]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hab p]; rfl
  have h0 := congrArg Subtype.val hz
  rw [hzsum, map_sum, AddSubmonoidClass.coe_finsetSum] at h0
  simp only [coe_stageMul_of_tmul] at h0
  classical
  let F : Finset (antidiagonal n) := univ.filter fun p ↦
    p.1.2 / G.varDegree j * G.varDegree j = p.1.2 ∧
      (Odd (G.varDegree j) → p.1.2 / G.varDegree j ≤ 1)
  have hF : ∑ p ∈ F, (a p : A) * G.variablePower j (p.1.2 / G.varDegree j) = 0 :=
    (Finset.sum_subset_zero_on_sdiff (subset_univ F) (fun p hp ↦ by
      rw [ha p fun h ↦ (mem_sdiff.1 hp).2 (mem_filter.2 ⟨mem_univ p, h⟩), ZeroMemClass.coe_zero,
        zero_mul]) fun p hp ↦ by rw [hb p (mem_filter.1 hp).2]).trans h0
  have ha0 (p : antidiagonal n) : a p = 0 := by
    by_cases hp : p ∈ F
    · exact G.eq_zero_of_sum_antidiagonal_mul_variablePower_eq_zero hj a
        (fun p hp ↦ (mem_filter.1 hp).2) hF hp
    · exact ha p fun h ↦ hp (mem_filter.2 ⟨mem_univ p, h⟩)
  rw [hzsum]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [ha0 p, zero_tmul, map_zero]

private theorem surjective_stageMul {V W : Finset G.Variable} {j : G.Variable} (hj : j ∉ V)
    (hW : ∀ i, i ∈ W ↔ i = j ∨ i ∈ V) (n : ℕ) :
    Function.Surjective
      (G.stageMul (R := R) (fun i hi ↦ (hW i).2 (.inr hi)) ((hW j).2 (.inl rfl)) n) := by
  let μ := G.stageMul (R := R) (fun i hi ↦ (hW i).2 (.inr hi)) ((hW j).2 (.inl rfl)) n
  have hle : G.stageGrade W n ≤ LinearMap.range ((G.stageGrade W n).subtype ∘ₗ μ) := by
    refine G.stageGrade_insert_le hj hW fun i k hik hk a ha ↦ ?_
    let p : antidiagonal n := ⟨(i, k * G.varDegree j), mem_antidiagonal.2 hik⟩
    let a₀ : G.stageGrade V p.1.1 := ⟨a, ha⟩
    let b₀ : G.stageGrade {j} p.1.2 := ⟨G.variablePower j k, G.variablePower_mem_grade j k hk,
      G.variablePower_mem_stage (mem_singleton_self j) _⟩
    refine LinearMap.mem_range.2 ⟨DirectSum.lof R _ (fun p : antidiagonal n ↦
        G.stageGrade V p.1.1 ⊗[R] G.stageGrade {j} p.1.2) p (a₀ ⊗ₜ b₀), ?_⟩
    exact G.coe_stageMul_of_tmul (fun i hi ↦ (hW i).2 (.inr hi)) ((hW j).2 (.inl rfl)) n p a₀ b₀
  rintro ⟨c, hc⟩
  obtain ⟨z, hz⟩ := hle hc
  exact ⟨z, Subtype.ext hz⟩

/-- The multiplication is bijective: $P\langle V\rangle\otimes P\langle x\rangle\cong P\langle
V,x\rangle$. -/
theorem bijective_stageMul (hP : Function.Surjective (algebraMap R P)) {V W : Finset G.Variable}
    {j : G.Variable} (hj : j ∉ V) (hW : ∀ i, i ∈ W ↔ i = j ∨ i ∈ V) (n : ℕ) :
    Function.Bijective
      (G.stageMul (fun i hi ↦ (hW i).2 (.inr hi)) ((hW j).2 (.inl rfl)) n) :=
  ⟨G.injective_stageMul hP hj _ _ n, G.surjective_stageMul hj hW n⟩

/-- **$P\langle V\rangle\otimes P\langle x\rangle\cong P\langle V,x\rangle$** for a variable
$x\notin V$, in each degree: the isomorphism given by the multiplication. -/
noncomputable def stageTensorEquiv (hP : Function.Surjective (algebraMap R P))
    {V W : Finset G.Variable} {j : G.Variable} (hj : j ∉ V) (hW : ∀ i, i ∈ W ↔ i = j ∨ i ∈ V)
    (n : ℕ) : GradedModule.tensorPiece R (fun n ↦ G.stageGrade V n) (fun n ↦ G.stageGrade {j} n) n
      ≃ₗ[R] G.stageGrade W n :=
  LinearEquiv.ofBijective _ (G.bijective_stageMul hP hj hW n)

/-! ### The pieces of `P⟨V⟩` -/

section Free

variable (hP : Function.Bijective (algebraMap R P))

include hP

omit hP in
private theorem subsingleton_stageGrade_singleton (hP : Function.Surjective (algebraMap R P))
    {j : G.Variable} {n : ℕ}
    (h : ¬(G.varDegree j ∣ n ∧ (Odd (G.varDegree j) → n ≤ G.varDegree j))) :
    Subsingleton (G.stageGrade {j} n) :=
  subsingleton_of_forall_eq 0 fun y ↦ by
    obtain ⟨r, hr, hr0⟩ := G.exists_eq_smul_variablePower_of_mem_stageGrade_singleton hP j y.2
    obtain rfl : r = 0 := by
      by_contra h'
      obtain ⟨h1, h2⟩ := hr0 h'
      refine h ⟨⟨_, by rw [mul_comm]; exact h1.symm⟩, fun ho ↦ ?_⟩
      rw [← h1]
      simpa using Nat.mul_le_mul_right (G.varDegree j) (h2 ho)
    exact Subtype.ext (hr.trans (zero_smul _ _))

/-- Let $R\to P$ be bijective.  The piece of degree `n` of $P\langle x\rangle$ is free of rank one
over `R` if $|x|$ divides `n` and, for odd $|x|$, $n\le|x|$, and zero otherwise. -/
theorem nonempty_stageGrade_singleton_equiv (j : G.Variable) (n : ℕ) :
    Nonempty (G.stageGrade {j} n ≃ₗ[R]
      (Fin (if G.varDegree j ∣ n ∧ (Odd (G.varDegree j) → n ≤ G.varDegree j) then 1 else 0) →
        R)) := by
  have hd := G.varDegree_pos j
  by_cases h : G.varDegree j ∣ n ∧ (Odd (G.varDegree j) → n ≤ G.varDegree j)
  · rw [ite_eq_left h]
    obtain ⟨⟨k, rfl⟩, ho⟩ := h
    have hk (h : Odd (G.varDegree j)) : k ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using ho h) hd
    let w : G.stageGrade {j} (G.varDegree j * k) := ⟨G.variablePower j k,
      mul_comm k _ ▸ G.variablePower_mem_grade j k hk,
      G.variablePower_mem_stage (mem_singleton_self j) _⟩
    refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ w)
      ⟨?_, fun y ↦ ?_⟩).symm.trans (LinearEquiv.funUnique (Fin 1) R R).symm⟩
    · refine (injective_iff_map_eq_zero _).2 fun r hr ↦ ?_
      have h0 : ι (algebraMap R P r) * G.variablePower j k = 0 := by
        rw [ι.commutes, ← Algebra.smul_def]
        exact congrArg Subtype.val hr
      have := G.eq_zero_of_sum_mul_variablePower_eq_zero (V := ∅) (notMem_empty j) (s := {k})
        (a := fun _ ↦ ι (algebraMap R P r)) (by simpa using hk) (fun _ ↦ G.coeff_mem_stage _ _)
        (by simpa using h0) k (mem_singleton_self k)
      exact hP.1 (G.coefficient_injective (this.trans (by simp)))
    · obtain ⟨r, hr, -⟩ := G.exists_eq_smul_variablePower_of_mem_stageGrade_singleton hP.2 j y.2
      rw [Nat.mul_div_cancel_left k hd] at hr
      exact ⟨r, Subtype.ext hr.symm⟩
  · rw [ite_eq_right h]
    have := G.subsingleton_stageGrade_singleton hP.2 h
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Let $R\to P$ be bijective.  The piece of degree `n` of `P⟨⟩ = P` is free of rank one over `R`
for `n = 0` and zero otherwise. -/
theorem nonempty_stageGrade_empty_equiv (n : ℕ) :
    Nonempty (G.stageGrade ∅ n ≃ₗ[R] (Fin (if n = 0 then 1 else 0) → R)) := by
  by_cases h : n = 0
  · rw [ite_eq_left h]
    subst h
    let f : R →ₗ[R] G.stageGrade ∅ 0 := (Algebra.linearMap R A).codRestrict _ fun r ↦
      ⟨ι.commutes r ▸ G.coefficient_mem _, ι.commutes r ▸ G.coeff_mem_stage _ _⟩
    refine ⟨((LinearEquiv.ofBijective f ⟨fun r s h ↦ ?_, fun y ↦ ?_⟩).symm).trans
      (LinearEquiv.funUnique (Fin 1) R R).symm⟩
    · have h' : algebraMap R A r = algebraMap R A s := congrArg Subtype.val h
      rw [← ι.commutes, ← ι.commutes] at h'
      exact hP.1 (G.coefficient_injective h')
    · obtain ⟨p, hp⟩ := G.mem_stage_empty_iff.1 y.2.2
      obtain ⟨r, rfl⟩ := hP.2 p
      exact ⟨r, Subtype.ext ((ι.commutes r).symm.trans hp)⟩
  · rw [ite_eq_right h]
    have : Subsingleton (G.stageGrade ∅ n) := subsingleton_of_forall_eq 0 fun y ↦ by
      obtain ⟨p, hp⟩ := G.mem_stage_empty_iff.1 y.2.2
      have h0 := DirectSum.decompose_of_mem_ne 𝒜 y.2.1 h
      rw [← hp, DirectSum.decompose_of_mem_same 𝒜 (G.coefficient_mem p), hp] at h0
      exact Subtype.ext h0
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Let $R\to P$ be bijective.  The pieces of $P\langle V\rangle$, for finite `V`, are finite free
`R`-modules. -/
theorem free_and_finite_stageGrade (V : Finset G.Variable) (n : ℕ) :
    Module.Free R (G.stageGrade V n) ∧ Module.Finite R (G.stageGrade V n) := by
  classical
  induction V using Finset.induction_on generalizing n with
  | empty =>
    obtain ⟨e⟩ := G.nonempty_stageGrade_empty_equiv hP n
    exact ⟨.of_equiv e.symm, .equiv e.symm⟩
  | @insert j V hj ih =>
    have h1 (n) := (ih n).1
    have h2 (n) := (ih n).2
    have h3 (n) : Module.Free R (G.stageGrade {j} n) :=
      .of_equiv (G.nonempty_stageGrade_singleton_equiv hP j n).some.symm
    have h4 (n) : Module.Finite R (G.stageGrade {j} n) :=
      .equiv (G.nonempty_stageGrade_singleton_equiv hP j n).some.symm
    let e := G.stageTensorEquiv hP.2 hj (fun _ ↦ mem_insert) n
    exact ⟨.of_equiv e, .equiv e⟩

end Free

/-! ### The algebras `k⟨V⟩` and their rank series -/

section Fiber

variable (k : Type w) [Field k] [Algebra R k]

/-- **$k\langle V\rangle\otimes_kk\langle x\rangle\cong k\langle V,x\rangle$** for a variable
$x\notin V$, in each degree, where $k\langle V\rangle=k\otimes_RP\langle V\rangle$. -/
noncomputable def fiberTensorEquiv (hP : Function.Surjective (algebraMap R P))
    {V W : Finset G.Variable} {j : G.Variable} (hj : j ∉ V) (hW : ∀ i, i ∈ W ↔ i = j ∨ i ∈ V)
    (n : ℕ) : GradedModule.tensorPiece k (fun n ↦ k ⊗[R] G.stageGrade V n)
      (fun n ↦ k ⊗[R] G.stageGrade {j} n) n ≃ₗ[k] k ⊗[R] G.stageGrade W n :=
  (GradedModule.tensorPieceBaseChange R k _ _ n).symm.trans
    ((G.stageTensorEquiv hP hj hW n).baseChange R k _ _)

variable (hP : Function.Bijective (algebraMap R P))

include hP

/-- The rank series of $k\langle x\rangle$: $1+t^{|x|}$ if $|x|$ is odd, $1/(1-t^{|x|})$ if $|x|$ is
even. -/
theorem rankSeries_fiber_singleton (j : G.Variable) :
    GradedModule.rankSeries k (fun n ↦ k ⊗[R] G.stageGrade {j} n) =
      (PowerSeries.productFactor (G.varDegree j)).val := by
  ext n
  obtain ⟨e⟩ := G.nonempty_stageGrade_singleton_equiv hP j n
  have : Nontrivial R := (algebraMap R k).domain_nontrivial
  have : Module.Free R (G.stageGrade {j} n) := .of_equiv e.symm
  rw [GradedModule.coeff_rankSeries, Module.finrank_baseChange, e.finrank_eq,
    Module.finrank_fin_fun, PowerSeries.coeff_productFactor (G.varDegree_pos j).ne']
  split_ifs <;> rfl

/-- **The rank series of $k\langle V\rangle=\bigotimes_{x\in V}k\langle x\rangle$** is the product
of those of the $k\langle x\rangle$. -/
theorem rankSeries_fiber (V : Finset G.Variable) :
    GradedModule.rankSeries k (fun n ↦ k ⊗[R] G.stageGrade V n) =
      (∏ j ∈ V, PowerSeries.productFactor (G.varDegree j)).val := by
  classical
  have : Nontrivial R := (algebraMap R k).domain_nontrivial
  induction V using Finset.induction_on with
  | empty =>
    ext n
    obtain ⟨e⟩ := G.nonempty_stageGrade_empty_equiv hP n
    have : Module.Free R (G.stageGrade ∅ n) := .of_equiv e.symm
    rw [GradedModule.coeff_rankSeries, Module.finrank_baseChange, e.finrank_eq,
      Module.finrank_fin_fun, prod_empty, Units.val_one, PowerSeries.coeff_one]
    split_ifs <;> rfl
  | @insert j V hj ih =>
    have h1 (V : Finset G.Variable) (n) := (G.free_and_finite_stageGrade hP V n).1
    have h2 (V : Finset G.Variable) (n) := (G.free_and_finite_stageGrade hP V n).2
    rw [prod_insert hj, mul_comm, Units.val_mul, ← ih, ← G.rankSeries_fiber_singleton k hP j,
      ← GradedModule.rankSeries_tensorPiece]
    ext n
    rw [GradedModule.coeff_rankSeries, GradedModule.coeff_rankSeries,
      (G.fiberTensorEquiv k hP.2 hj (fun _ ↦ mem_insert) n).finrank_eq]

end Fiber

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
