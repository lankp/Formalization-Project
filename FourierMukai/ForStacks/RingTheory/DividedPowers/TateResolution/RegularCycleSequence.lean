/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Algebra.BigOperators.Fin
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.EvenVariableSequence
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.RegularCycleSequenceDefs

/-!
# A divided power variable killing the first class of a regular sequence

Let $A$ be a strictly graded-commutative differential graded algebra and $z_1, \dots, z_r$ cycles of
odd degree $d$ whose classes $w_1, \dots, w_r$ form a regular sequence on $H(A)$, and let
$A\langle x \mid \partial x = z_1\rangle$ be the algebra obtained by adjoining a divided power
variable of degree $d + 1$.  Then $H(A) \to H(A\langle x\rangle)$ is surjective with kernel
$w_1 H(A)$, and $w_2, \dots, w_r$ form a regular sequence on $H(A\langle x\rangle)$.

## Main results

In the namespace `DividedPowers.TateResolution.IsRegularCycleSequence`:

* `exists_coeffEmbedding_add_differential`: $H(A) \to H(A\langle x\rangle)$ is surjective.
* `exists_eq_mul_add_differential_of_differential_eq_coeffEmbedding`: its kernel is $w_1 H(A)$.
* `evenVariable`: the classes of $z_2, \dots, z_r$ form a regular sequence on
  $H(A\langle x\rangle)$.

## Implementation notes

The statements are about cycles modulo boundaries.  They restate
`EvenVariableAlgebra.homologyMap_surjective_of_ker_gradeHomologyMulLeft_le_range` and
`EvenVariableAlgebra.ker_homologyMap_eq_range_gradeHomologyMulLeft`, which are about AxiomMath's
`gradeHomology`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Example 6.1.2, Remark 6.1.6 and
  Proposition 6.1.7.

## Tags

divided power variable, regular sequence, homology, differential graded algebra
-/

namespace DividedPowers.TateResolution

open EvenVariableAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A)
  [IsDifferentialGradedAlgebra 𝒜 dA]

/-- If the classes of $z_0, \dots, z_r$ form a regular sequence on $H(A)$
([Avr98, Example 6.1.2]), then multiplication by the class of $z_0$ is injective on $H_n(A)$ for
$n < d$. -/
theorem IsRegularCycleSequence.injective_gradeHomologyMulLeft {d r : ℕ} {z : Fin (r + 1) → A}
    (h : IsRegularCycleSequence 𝒜 dA d z) (hz : z 0 ∈ 𝒜 d) (hdz : dA (z 0) = 0) (n : ℕ)
    (hn : n < d) : Function.Injective (gradeHomologyMulLeft 𝒜 dA (z 0) hz hdz n) := by
  rw [injective_iff_map_eq_zero]
  intro q
  refine Submodule.Quotient.induction_on _ q fun x hq ↦ ?_
  rw [gradeHomologyMulLeft_mk_eq_zero_iff] at hq
  obtain ⟨c, hc, hdc⟩ := hq
  rw [gradeHomology_mk_eq_zero_iff]
  refine h.exists_differential_eq_of_lt 0 n hn ((x : 𝒜 n) : A) (gradeCycles.coe_mem x)
    (gradeCycles.differential_coe x) (fun _ ↦ 0)
    (fun _ ↦ zero_mem _) (fun _ ↦ map_zero _) c hc ?_
  rw [hdc]
  simp

/-- If the classes of $z_0, \dots, z_r$ form a regular sequence on $H(A)$
([Avr98, Example 6.1.2]), then every class of $H_{d+n}(A)$ killed by the class $w_0$ of $z_0$ is
$w_0$ times a class of $H_n(A)$. -/
theorem IsRegularCycleSequence.ker_gradeHomologyMulLeft_le_range {d r : ℕ} {z : Fin (r + 1) → A}
    (h : IsRegularCycleSequence 𝒜 dA d z) (hz : z 0 ∈ 𝒜 d) (hdz : dA (z 0) = 0) (n : ℕ) :
    LinearMap.ker (gradeHomologyMulLeft 𝒜 dA (z 0) hz hdz (d + n)) ≤
      LinearMap.range (gradeHomologyMulLeft 𝒜 dA (z 0) hz hdz n) := by
  intro q
  refine Submodule.Quotient.induction_on _ q fun x hq ↦ ?_
  rw [LinearMap.mem_ker, gradeHomologyMulLeft_mk_eq_zero_iff] at hq
  obtain ⟨c, hc, hdc⟩ := hq
  obtain ⟨a', c', ha', hda', hc', hx⟩ := h.exists_eq_sum_mul_add_differential 0 n
    ((x : 𝒜 (d + n)) : A) (gradeCycles.coe_mem x) (gradeCycles.differential_coe x) (fun _ ↦ 0)
    (fun _ ↦ zero_mem _) (fun _ ↦ map_zero _) c hc (by
      rw [hdc]
      simp)
  refine ⟨Submodule.Quotient.mk (gradeCycles.ofMem 𝒜 dA _ (ha' 0) (hda' 0)), ?_⟩
  rw [gradeHomologyMulLeft_mk_eq_mk_iff]
  refine ⟨-c', neg_mem hc', ?_⟩
  rw [hx, Fin.Iic_zero]
  simp

/-- If the annihilator of the class $w$ of a cycle $z$ in $H(A)$ is $w H(A)$, where cycles and
boundaries need not be homogeneous, then $w$ is a regular sequence of one class in the sense of
`IsRegularCycleSequence`. -/
theorem isRegularCycleSequence_of_forall_mem_range_sup {d : ℕ} {z : A} (hz : z ∈ 𝒜 d)
    (h : ∀ a ∈ LinearMap.ker dA, z * a ∈ LinearMap.range dA →
      a ∈ LinearMap.range dA ⊔ (LinearMap.ker dA).map (LinearMap.mulLeft R z)) :
    IsRegularCycleSequence 𝒜 dA d fun _ : Fin 1 ↦ z where
  exists_differential_eq_of_lt j m hm a ha hda b _ _ c _ hac := by
    obtain ⟨_, ⟨e, rfl⟩, _, ⟨b', -, rfl⟩, rfl⟩ := Submodule.mem_sup.1
      (h a hda ⟨c, by simpa [Subsingleton.elim j ⊥, Finset.Iio_bot] using hac.symm⟩)
    refine ⟨_, gradedPart_mem 𝒜 e (m + 1), ?_⟩
    rw [← gradedPart_differential, ← gradedPart_of_mem_same 𝒜 ha, gradedPart_add,
      LinearMap.mulLeft_apply, gradedPart_mul_of_left_mem_of_lt hz b' hm, add_zero]
  exists_eq_sum_mul_add_differential j n a ha hda b _ _ c _ hac := by
    obtain ⟨_, ⟨e, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩ := Submodule.mem_sup.1
      (h a hda ⟨c, by simpa [Subsingleton.elim j ⊥, Finset.Iio_bot] using hac.symm⟩)
    refine ⟨fun _ ↦ gradedPart 𝒜 b' n, _, fun _ ↦ gradedPart_mem 𝒜 b' n,
      fun _ ↦ (gradedPart_mem_homogeneousCycles hb' n).2, gradedPart_mem 𝒜 e (d + n + 1), ?_⟩
    rw [← gradedPart_differential, ← gradedPart_of_mem_same 𝒜 ha, gradedPart_add,
      LinearMap.mulLeft_apply, gradedPart_mul_of_left_mem hz, Subsingleton.elim j 0, Fin.Iic_zero,
      Finset.sum_singleton, add_comm]

variable [IsStrictlyGradedComm 𝒜]

/-- A cycle of degree $m < d$ of $A$ that is a boundary of $A\langle x\rangle$ is a boundary of
$A$ ([Avr98, Remark 6.1.6]; `EvenVariableAlgebra.homologyMap_injective_of_lt`). -/
theorem EvenVariableAlgebra.exists_differential_eq_of_differential_eq_coeffEmbedding {d : ℕ}
    (hd : Odd d) {z : A} (hz : z ∈ 𝒜 d) (hdz : dA z = 0) {m : ℕ} (hm : m < d) {a : A}
    (ha : a ∈ 𝒜 m) (hda : dA a = 0) {w : EvenVariableAlgebra A} (hw : w ∈ grade 𝒜 (d + 1) (m + 1))
    (hdw : evenPolynomialDifferential 𝒜 dA z w = coeffEmbedding a) :
    ∃ c ∈ 𝒜 (m + 1), dA c = a := by
  have h0 : homologyMap 𝒜 dA d z m (Submodule.Quotient.mk (gradeCycles.ofMem 𝒜 dA a ha hda)) =
      homologyMap 𝒜 dA d z m 0 := by
    rw [map_zero, homologyMap_mk_eq_zero_iff]
    exact ⟨w, hw, hdw⟩
  exact (gradeHomology_mk_eq_zero_iff 𝒜 dA _).1
    (homologyMap_injective_of_lt 𝒜 dA d z hz hdz hd hm h0)

/-- The product of $z$ and a cycle of $A$ is a boundary of
$A\langle x \mid \partial x = z\rangle$ ([Avr98, Remark 6.1.6];
`EvenVariableAlgebra.range_homologyConnecting_eq_ker_homologyMap`). -/
theorem EvenVariableAlgebra.exists_differential_eq_coeffEmbedding_mul {d : ℕ} (hd : Odd d)
    {z : A} (hz : z ∈ 𝒜 d) (hdz : dA z = 0) (n : ℕ) {a : A} (ha : a ∈ 𝒜 n) (hda : dA a = 0) :
    ∃ w ∈ grade 𝒜 (d + 1) (d + n + 1),
      evenPolynomialDifferential 𝒜 dA z w = coeffEmbedding (z * a) := by
  have h := (range_homologyConnecting_eq_ker_homologyMap 𝒜 dA d z hz hdz hd n).le
    ⟨homologyMap 𝒜 dA d z n (Submodule.Quotient.mk (gradeCycles.ofMem 𝒜 dA a ha hda)), rfl⟩
  rwa [LinearMap.mem_ker, homologyConnecting_homologyMap,
    gradeHomologyMulLeft_mk 𝒜 dA z hz hdz n _ (gradeCycles.ofMem 𝒜 dA (z * a)
      (SetLike.mul_mem_graded hz ha)
      (IsDifferentialGradedAlgebra.differential_mul_eq_zero hz hdz ha hda)) rfl,
    homologyMap_mk_eq_zero_iff] at h

variable {d r : ℕ} (hd : Odd d) {z : Fin (r + 1) → A} (h : IsRegularCycleSequence 𝒜 dA d z)

include hd h in
/-- If the classes of $z_0, \dots, z_r$ form a regular sequence on $H(A)$, every cycle of
$A\langle x \mid \partial x = z_0\rangle$ is a cycle of $A$ plus a boundary (used for
[Avr98, Proposition 6.1.7];
`EvenVariableAlgebra.homologyMap_surjective_of_ker_gradeHomologyMulLeft_le_range`). -/
theorem IsRegularCycleSequence.exists_coeffEmbedding_add_differential (hz : z 0 ∈ 𝒜 d)
    (hdz : dA (z 0) = 0) (n : ℕ) {y : EvenVariableAlgebra A} (hy : y ∈ grade 𝒜 (d + 1) n)
    (hdy : evenPolynomialDifferential 𝒜 dA (z 0) y = 0) :
    ∃ a ∈ 𝒜 n, dA a = 0 ∧ ∃ w ∈ grade 𝒜 (d + 1) (n + 1),
      y = coeffEmbedding a + evenPolynomialDifferential 𝒜 dA (z 0) w := by
  obtain ⟨q, hq⟩ := homologyMap_surjective_of_ker_gradeHomologyMulLeft_le_range 𝒜 dA d (z 0) hz
    hdz hd (h.injective_gradeHomologyMulLeft 𝒜 dA hz hdz)
    (h.ker_gradeHomologyMulLeft_le_range 𝒜 dA hz hdz) n
    (Submodule.Quotient.mk (gradeCycles.ofMem _ _ y hy hdy))
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [homologyMap_mk_eq_mk_iff] at hq
    obtain ⟨w, hw, hdw⟩ := hq
    refine ⟨_, gradeCycles.coe_mem x, gradeCycles.differential_coe x, -w, neg_mem hw, ?_⟩
    rw [map_neg, hdw, gradeCycles.coe_ofMem]
    simp

include hd h in
/-- If the classes of $z_0, \dots, z_r$ form a regular sequence on $H(A)$, a cycle of degree
$d + n$ of $A$ that is a boundary of $A\langle x \mid \partial x = z_0\rangle$ is $z_0$ times a
cycle of degree $n$ plus a boundary of $A$ (used for [Avr98, Proposition 6.1.7];
`EvenVariableAlgebra.ker_homologyMap_eq_range_gradeHomologyMulLeft`). -/
theorem IsRegularCycleSequence.exists_eq_mul_add_differential_of_differential_eq_coeffEmbedding
    (hz : z 0 ∈ 𝒜 d) (hdz : dA (z 0) = 0) (n : ℕ) {a : A} (ha : a ∈ 𝒜 (d + n)) (hda : dA a = 0)
    {w : EvenVariableAlgebra A} (hw : w ∈ grade 𝒜 (d + 1) (d + n + 1))
    (hdw : evenPolynomialDifferential 𝒜 dA (z 0) w = coeffEmbedding a) :
    ∃ a' ∈ 𝒜 n, dA a' = 0 ∧ ∃ c ∈ 𝒜 (d + n + 1), a = z 0 * a' + dA c := by
  have hker : Submodule.Quotient.mk (gradeCycles.ofMem 𝒜 dA a ha hda) ∈
      LinearMap.ker (homologyMap 𝒜 dA d (z 0) (d + n)) := by
    rw [LinearMap.mem_ker, homologyMap_mk_eq_zero_iff]
    exact ⟨w, hw, hdw⟩
  rw [ker_homologyMap_eq_range_gradeHomologyMulLeft 𝒜 dA d (z 0) hz hdz hd
    (h.injective_gradeHomologyMulLeft 𝒜 dA hz hdz)
    (h.ker_gradeHomologyMulLeft_le_range 𝒜 dA hz hdz) n] at hker
  obtain ⟨q, hq⟩ := hker
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [gradeHomologyMulLeft_mk_eq_mk_iff] at hq
    obtain ⟨c, hc, hdc⟩ := hq
    refine ⟨_, gradeCycles.coe_mem x, gradeCycles.differential_coe x, -c, neg_mem hc, ?_⟩
    rw [map_neg, hdc, gradeCycles.coe_ofMem]
    simp

/-- In $A\langle x\rangle$, the product of a cycle $\zeta$ of degree `d` of $A$ and
$a + \partial w$, with $a$ in $A$, is $\zeta a$ plus a boundary. -/
theorem EvenVariableAlgebra.exists_coeffEmbedding_mul_eq {d : ℕ} (hd : Odd d) {z ζ : A}
    (hz : z ∈ 𝒜 d) (hdz : dA z = 0) (hζ : ζ ∈ 𝒜 d) (hdζ : dA ζ = 0) (a : A) {m : ℕ}
    {w : EvenVariableAlgebra A} (hw : w ∈ grade 𝒜 (d + 1) (m + 1)) :
    ∃ w' ∈ grade 𝒜 (d + 1) (d + m + 1),
      coeffEmbedding ζ * (coeffEmbedding a + evenPolynomialDifferential 𝒜 dA z w) =
        coeffEmbedding (ζ * a) + evenPolynomialDifferential 𝒜 dA z w' := by
  have : Fact (Even (d + 1)) := ⟨hd.add_one⟩
  have := evenPolynomialDifferential_isDGA 𝒜 dA (d + 1) d.succ_pos z (by simpa using hz) hdz
  obtain ⟨w', hw', h⟩ :=
    IsDifferentialGradedAlgebra.exists_differential_eq_mul_differential
      (𝒜 := grade 𝒜 (d + 1)) (dA := evenPolynomialDifferential 𝒜 dA z) (z := coeffEmbedding ζ)
      ((coeffEmbedding_mem_grade_iff 𝒜 (d + 1) d ζ).2 hζ)
      (by rw [evenPolynomialDifferential_inclusion, hdζ, map_zero]) hw
  exact ⟨w', hw', by rw [mul_add, map_mul, h]⟩

include hd h in
/-- Let the classes $w_0, \dots, w_r$ of $z_0, \dots, z_r$ form a regular sequence on $H(A)$ and
let $a$ be a cycle of $A$.  If, in $H(A\langle x \mid \partial x = z_0\rangle)$, the product of
$w_{j+1}$ and the class of $a$ lies in $(w_1, \dots, w_j)$, then in $H(A)$ the product of $w_{j+1}$
and the class of $a$ lies in $(w_0, \dots, w_j)$. -/
theorem IsRegularCycleSequence.exists_succ_mul_eq_sum_Iio_succ_mul_add_differential
    (hz : ∀ i, z i ∈ 𝒜 d) (hdz : ∀ i, dA (z i) = 0) (j : Fin r) (m : ℕ) {a : A} (ha : a ∈ 𝒜 m)
    (hda : dA a = 0) {w : EvenVariableAlgebra A} (hw : w ∈ grade 𝒜 (d + 1) (m + 1))
    (b : Fin r → EvenVariableAlgebra A) (hb : ∀ i, b i ∈ grade 𝒜 (d + 1) m)
    (hdb : ∀ i, evenPolynomialDifferential 𝒜 dA (z 0) (b i) = 0) {c : EvenVariableAlgebra A}
    (hc : c ∈ grade 𝒜 (d + 1) (d + m + 1))
    (hrel : coeffEmbedding (z j.succ) *
        (coeffEmbedding a + evenPolynomialDifferential 𝒜 dA (z 0) w) =
      ∑ i ∈ Finset.Iio j, coeffEmbedding (z i.succ) * b i +
        evenPolynomialDifferential 𝒜 dA (z 0) c) :
    ∃ (β : Fin (r + 1) → A) (c' : A), (∀ i, β i ∈ 𝒜 m) ∧ (∀ i, dA (β i) = 0) ∧
      c' ∈ 𝒜 (d + m + 1) ∧ z j.succ * a = ∑ i ∈ Finset.Iio j.succ, z i * β i + dA c' := by
  choose β hβ hdβ v hv hbv using fun i ↦
    h.exists_coeffEmbedding_add_differential 𝒜 dA hd (hz 0) (hdz 0) m (hb i) (hdb i)
  obtain ⟨w', hw', e0⟩ := exists_coeffEmbedding_mul_eq 𝒜 dA hd (hz 0) (hdz 0) (hz j.succ)
    (hdz j.succ) a hw
  choose v' hv' e using fun i ↦ exists_coeffEmbedding_mul_eq 𝒜 dA hd (hz 0) (hdz 0) (hz i.succ)
    (hdz i.succ) (β i) (hv i)
  have hu : evenPolynomialDifferential 𝒜 dA (z 0) (c + ∑ i ∈ Finset.Iio j, v' i - w') =
      coeffEmbedding (z j.succ * a - ∑ i ∈ Finset.Iio j, z i.succ * β i) := by
    rw [e0] at hrel
    simp only [hbv, e, Finset.sum_add_distrib] at hrel
    rw [map_sub, map_add, map_sum, map_sub, map_sum, eq_sub_iff_add_eq, eq_sub_of_add_eq hrel]
    abel
  obtain ⟨a', ha', hda', c', hc', hac⟩ :=
    h.exists_eq_mul_add_differential_of_differential_eq_coeffEmbedding 𝒜 dA hd (hz 0) (hdz 0) m
      (sub_mem (SetLike.mul_mem_graded (hz _) ha)
        (sum_mem fun i _ ↦ SetLike.mul_mem_graded (hz _) (hβ i)))
      (by rw [map_sub, IsDifferentialGradedAlgebra.differential_mul_eq_zero (hz _) (hdz _) ha hda,
        IsDifferentialGradedAlgebra.differential_sum_mul_eq_zero _ (fun i ↦ hz i.succ)
          (fun i ↦ hdz i.succ) hβ hdβ, sub_zero])
      (sub_mem (add_mem hc (sum_mem fun i _ ↦ hv' i)) hw') hu
  refine ⟨Fin.cons a' β, c', Fin.cases ha' hβ, Fin.cases hda' hdβ, hc', ?_⟩
  rw [sub_eq_iff_eq_add] at hac
  rw [Fin.sum_Iio_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  rw [hac]
  abel

include hd in
/-- If the classes of the cycles $z_0, \dots, z_r$ of odd degree $d$ form a regular sequence on
$H(A)$, then the classes of $z_1, \dots, z_r$ form a regular sequence on
$H(A\langle x \mid \partial x = z_0\rangle)$ (used for [Avr98, Proposition 6.1.7]). -/
theorem IsRegularCycleSequence.evenVariable (h : IsRegularCycleSequence 𝒜 dA d z)
    (hz : ∀ i, z i ∈ 𝒜 d) (hdz : ∀ i, dA (z i) = 0) :
    IsRegularCycleSequence (EvenVariableAlgebra.grade 𝒜 (d + 1))
      (evenPolynomialDifferential 𝒜 dA (z 0)) d fun i : Fin r ↦ coeffEmbedding (z i.succ) where
  exists_differential_eq_of_lt j m hm y hy hdy b hb hdb c hc hrel := by
    obtain ⟨a, ha, hda, w, hw, rfl⟩ :=
      h.exists_coeffEmbedding_add_differential 𝒜 dA hd (hz 0) (hdz 0) m hy hdy
    obtain ⟨β, c', hβ, hdβ, hc', hrel'⟩ :=
      h.exists_succ_mul_eq_sum_Iio_succ_mul_add_differential 𝒜 dA hd hz hdz j m ha hda hw b hb hdb
        hc hrel
    obtain ⟨c₀, hc₀, rfl⟩ := h.exists_differential_eq_of_lt j.succ m hm a ha hda β hβ hdβ c' hc'
      hrel'
    exact ⟨coeffEmbedding c₀ + w,
      add_mem ((coeffEmbedding_mem_grade_iff 𝒜 (d + 1) (m + 1) c₀).2 hc₀) hw, by
        rw [map_add, evenPolynomialDifferential_inclusion]⟩
  exists_eq_sum_mul_add_differential j n y hy hdy b hb hdb c hc hrel := by
    obtain ⟨a, ha, hda, w, hw, rfl⟩ :=
      h.exists_coeffEmbedding_add_differential 𝒜 dA hd (hz 0) (hdz 0) (d + n) hy hdy
    obtain ⟨β, c', hβ, hdβ, hc', hrel'⟩ :=
      h.exists_succ_mul_eq_sum_Iio_succ_mul_add_differential 𝒜 dA hd hz hdz j (d + n) ha hda hw b
        hb hdb hc hrel
    obtain ⟨α, c₀, hα, hdα, hc₀, rfl⟩ := h.exists_eq_sum_mul_add_differential j.succ n a ha hda β
      hβ hdβ c' hc' hrel'
    obtain ⟨w₀, hw₀, hdw₀⟩ := exists_differential_eq_coeffEmbedding_mul 𝒜 dA hd (hz 0) (hdz 0) n
      (hα 0) (hdα 0)
    refine ⟨fun i ↦ coeffEmbedding (α i.succ), w₀ + coeffEmbedding c₀ + w,
      fun i ↦ (coeffEmbedding_mem_grade_iff 𝒜 (d + 1) n _).2 (hα _), fun i ↦ by
        rw [evenPolynomialDifferential_inclusion, hdα, map_zero],
      add_mem (add_mem hw₀ ((coeffEmbedding_mem_grade_iff 𝒜 (d + 1) _ c₀).2 hc₀)) hw, ?_⟩
    simp only [Fin.sum_Iic_succ, map_add, map_sum, map_mul, hdw₀,
      evenPolynomialDifferential_inclusion]
    abel

include hd h in
/-- Let the classes $w_0, \dots, w_r$ of $z_0, \dots, z_r$ form a regular sequence on $H(A)$ and
let $a$ be a cycle of degree $d + n$ of $A$.  If the class of $a$ in
$H(A\langle x \mid \partial x = z_0\rangle)$ lies in $(w_1, \dots, w_r)$, then the class of $a$ in
$H(A)$ lies in $(w_0, \dots, w_r)$. -/
theorem IsRegularCycleSequence.exists_sub_sum_mul_eq_differential (hz : ∀ i, z i ∈ 𝒜 d)
    (hdz : ∀ i, dA (z i) = 0) (n : ℕ) {a : A} (ha : a ∈ 𝒜 (d + n)) (hda : dA a = 0)
    (b : Fin r → EvenVariableAlgebra A) (hb : ∀ i, b i ∈ grade 𝒜 (d + 1) n)
    (hdb : ∀ i, evenPolynomialDifferential 𝒜 dA (z 0) (b i) = 0) {c : EvenVariableAlgebra A}
    (hc : c ∈ grade 𝒜 (d + 1) (d + n + 1))
    (hrel : evenPolynomialDifferential 𝒜 dA (z 0) c =
      coeffEmbedding a - ∑ i, coeffEmbedding (z i.succ) * b i) :
    ∃ (a' : Fin (r + 1) → A) (c' : A), (∀ i, a' i ∈ 𝒜 n) ∧ (∀ i, dA (a' i) = 0) ∧
      c' ∈ 𝒜 (d + n + 1) ∧ a - ∑ i, z i * a' i = dA c' := by
  choose β hβ hdβ v hv hbv using fun i ↦
    h.exists_coeffEmbedding_add_differential 𝒜 dA hd (hz 0) (hdz 0) n (hb i) (hdb i)
  choose v' hv' e using fun i ↦ exists_coeffEmbedding_mul_eq 𝒜 dA hd (hz 0) (hdz 0) (hz i.succ)
    (hdz i.succ) (β i) (hv i)
  have hu : evenPolynomialDifferential 𝒜 dA (z 0) (c + ∑ i, v' i) =
      coeffEmbedding (a - ∑ i, z i.succ * β i) := by
    simp only [hbv, e, Finset.sum_add_distrib] at hrel
    rw [map_add, map_sum, map_sub, map_sum, hrel]
    abel
  obtain ⟨a₀, ha₀, hda₀, c', hc', hac⟩ :=
    h.exists_eq_mul_add_differential_of_differential_eq_coeffEmbedding 𝒜 dA hd (hz 0) (hdz 0) n
      (sub_mem ha (sum_mem fun i _ ↦ SetLike.mul_mem_graded (hz _) (hβ i)))
      (by simp [map_sub, map_sum, hda, fun i ↦
        IsDifferentialGradedAlgebra.differential_mul_eq_zero (hz i.succ) (hdz _) (hβ i) (hdβ i)])
      (add_mem hc (sum_mem fun i _ ↦ hv' i)) hu
  refine ⟨Fin.cons a₀ β, c', Fin.cases ha₀ hβ, Fin.cases hda₀ hdβ, hc', ?_⟩
  rw [Fin.sum_univ_succ, Fin.cons_zero, ← sub_sub, sub_right_comm]
  simp only [Fin.cons_succ]
  rw [hac, add_sub_cancel_left]

end DividedPowers.TateResolution
