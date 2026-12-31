/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DirectSum
public import Preliminaries.DifferentialGradedAlgebra.CohomologicalRegrading
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableSequence
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariable
public import Preliminaries.HomologicalAlgebra.SpectralSequence.ModuleFiltration
public import Preliminaries.Tags.Attribute

/-!
# The spectral sequence of a divided power variable

Let $A$ be a strictly graded-commutative differential graded algebra, $z$ a cycle of odd degree $d$
with class $w$, and $A\langle x\rangle$ the algebra obtained by adjoining a divided power variable
$x$ with $\partial x = z$.  The submodules $\sum_{i\le p}Ax^{(i)}$ filter $A\langle x\rangle$, and
the spectral sequence of the filtration has the second page
$${}^2E_{0,q} = H_q(A)/wH_{q-d}(A), \qquad
  {}^2E_{p,q} = (0:_{H(A)}w)_{q-pd}/wH_{q-(p+1)d}(A) \quad (p\ge1).$$
If $(0:_{H(A)}w)_m = wH_{m-d}(A)$ for all $m<s$, it determines $H_n(A\langle x\rangle)$ for
$n\le2d+s$.

## Main definitions

* `DividedPowers.TateResolution.mulClassRange`, `DividedPowers.TateResolution.mulClassAnnihilator`:
  the submodules $wH_{k-d}(A)$ and $(0:_{H(A)}w)_k$ of $H_k(A)$.

In the namespace `DividedPowers.TateResolution.EvenVariableAlgebra`:

* `filteredComplex`: the filtered complex $A\langle x\rangle$.
* `secondPageZeroEquiv`, `secondPageEquiv`: the terms of the second page.
* `homologyQuotientMap`, `homologyLeadingClass`: the maps of the short exact sequences.

## Main results

In the namespace `DividedPowers.TateResolution.EvenVariableAlgebra`:

* `isZero_secondPage`, `pageEquivSecondPage`: the vanishing on the second page, and the terms which
  do not change from the second page on.
* `homologyQuotientMap_bijective`, `homologyQuotientMap_exact`: the homology of
  $A\langle x\rangle$ in the degrees up to $2d+s$.

## Implementation notes

AxiomMath's spectral sequence of a filtered complex (Stacks, Tag 012M) is cohomological, with
decreasing filtrations.  The complex $A\langle x\rangle$ is placed in the degrees $\le0$
(`cohomologicalGrade`), and the step $p$ of the filtration is $\sum_{i\le-p}Ax^{(i)}$.  The terms
are computed on elements with `CochainComplex.pageCycles` and `CochainComplex.pageBoundaries`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 6.1.6.
* [Stacks] The Stacks Project, Tag 012M.

## Tags

Tate resolution, divided power variable, spectral sequence
-/

@[expose] public section

universe u v

open CategoryTheory CochainComplex Limits

namespace DividedPowers.TateResolution

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A)

/-! ### Multiples and annihilators of a class -/

/-- The submodule $wH_{k-d}(A)$ of $H_k(A)$, for the class `w` of a cycle `z` of degree `d`: the
classes of the cycles `zb` for cycles `b`; it is zero for $k<d$. -/
def mulClassRange (z : A) (k : ℕ) : Submodule R (gradeHomology 𝒜 dA k) :=
  (((LinearMap.ker dA).map (LinearMap.mulLeft R z)).comap
    ((𝒜 k).subtype ∘ₗ (gradeCycles 𝒜 dA k).subtype)).map (Submodule.mkQ _)

/-- The annihilator $(0:_{H(A)}w)_k$ in $H_k(A)$ of the class `w` of a cycle `z`. -/
def mulClassAnnihilator (z : A) {d : ℕ} (hz : z ∈ 𝒜 d) (hdz : dA z = 0) (k : ℕ)
    [IsDifferentialGradedAlgebra 𝒜 dA] : Submodule R (gradeHomology 𝒜 dA k) :=
  LinearMap.ker (gradeHomologyMulLeft 𝒜 dA z hz hdz k)

variable {𝒜 dA} in
/-- The class of a cycle `x` lies in $wH(A)$ if and only if `x` is `zb` plus a boundary, for a cycle
`b`. -/
theorem mk_mem_mulClassRange_iff {z : A} {k : ℕ}
    [IsDifferentialGradedAlgebra 𝒜 dA] (x : gradeCycles 𝒜 dA k) :
    (Submodule.Quotient.mk x : gradeHomology 𝒜 dA k) ∈ mulClassRange 𝒜 dA z k ↔
      ∃ b, dA b = 0 ∧ z * b ∈ 𝒜 k ∧ ∃ c ∈ 𝒜 (k + 1), z * b + dA c = ((x : 𝒜 k) : A) := by
  constructor
  · rintro ⟨y, ⟨b, hb, hby⟩, hyx⟩
    obtain ⟨c, hc, hdc⟩ := (gradeHomology_mk_eq_mk_iff 𝒜 dA x y).1 hyx.symm
    have hby' : z * b = ((y : 𝒜 k) : A) := hby
    exact ⟨b, hb, hby' ▸ gradeCycles.coe_mem y, c, hc, by rw [hdc, hby', add_sub_cancel]⟩
  · rintro ⟨b, hb, hzb, c, hc, hx⟩
    have hdy : dA (z * b) = 0 := by
      have h := gradeCycles.differential_coe x
      rw [← hx, map_add, IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) (d := dA) c,
        add_zero] at h
      exact h
    refine ⟨gradeCycles.ofMem 𝒜 dA (z * b) hzb hdy, ⟨b, hb, rfl⟩, ?_⟩
    refine ((gradeHomology_mk_eq_mk_iff 𝒜 dA x _).2 ⟨c, hc, ?_⟩).symm
    rw [← hx, gradeCycles.coe_ofMem, add_sub_cancel_left]

variable {𝒜 dA} in
/-- The class of a cycle `x` is annihilated by `w` if and only if `zx` is a boundary. -/
theorem mk_mem_mulClassAnnihilator_iff [IsDifferentialGradedAlgebra 𝒜 dA] {z : A} {d k : ℕ}
    {hz : z ∈ 𝒜 d} {hdz : dA z = 0} (x : gradeCycles 𝒜 dA k) :
    (Submodule.Quotient.mk x : gradeHomology 𝒜 dA k) ∈ mulClassAnnihilator 𝒜 dA z hz hdz k ↔
      ∃ c ∈ 𝒜 (d + k + 1), dA c = z * ((x : 𝒜 k) : A) :=
  LinearMap.mem_ker.trans (gradeHomologyMulLeft_mk_eq_zero_iff 𝒜 dA z hz hdz k x)

/-- If `zb` has degree `k`, then `b` can be replaced by an element which is homogeneous of degree
$k-d$, or zero if $k<d$; if `b` is a cycle, so is the new element. -/
theorem exists_homogeneous_mul_eq {d k : ℕ} {z b : A} [IsDifferentialGradedAlgebra 𝒜 dA]
    (hz : z ∈ 𝒜 d) (hb : dA b = 0) (hzb : z * b ∈ 𝒜 k) :
    ∃ b', dA b' = 0 ∧ z * b' = z * b ∧ ((∃ j, d + j = k ∧ b' ∈ 𝒜 j) ∨ k < d ∧ b' = 0) := by
  rcases lt_or_ge k d with hk | hk
  · exact ⟨0, map_zero _, by rw [mul_zero, ← gradedPart_of_mem_same 𝒜 hzb,
      gradedPart_mul_of_left_mem_of_lt hz b hk], Or.inr ⟨hk, rfl⟩⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨gradedPart 𝒜 b j, ?_, ?_, Or.inl ⟨j, rfl, gradedPart_mem 𝒜 b j⟩⟩
    · cases j with
      | zero => exact IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (gradedPart_mem 𝒜 b 0)
      | succ j => rw [← gradedPart_differential, hb, gradedPart_zero]
    · rw [← gradedPart_mul_of_left_mem hz, gradedPart_of_mem_same 𝒜 hzb]

/-- In the degrees below `d` the submodule $wH_{k-d}(A)$ is zero. -/
theorem mulClassRange_eq_bot [IsDifferentialGradedAlgebra 𝒜 dA] {z : A} {d k : ℕ} (hz : z ∈ 𝒜 d)
    (hk : k < d) : mulClassRange 𝒜 dA z k = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, -, hzb, c, hc, hx⟩ := (mk_mem_mulClassRange_iff x).1 hx
  rw [← gradedPart_of_mem_same 𝒜 hzb, gradedPart_mul_of_left_mem_of_lt hz b hk, zero_add] at hx
  exact (gradeHomology_mk_eq_zero_iff 𝒜 dA x).2 ⟨c, hc, hx⟩

/-- In the degree $d+n$ the submodule $wH_n(A)$ is the image of the multiplication by `w`. -/
theorem mulClassRange_add [IsDifferentialGradedAlgebra 𝒜 dA] {z : A} {d : ℕ} (hz : z ∈ 𝒜 d)
    (hdz : dA z = 0) (n : ℕ) :
    mulClassRange 𝒜 dA z (d + n) = LinearMap.range (gradeHomologyMulLeft 𝒜 dA z hz hdz n) := by
  ext x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [mk_mem_mulClassRange_iff]
  constructor
  · rintro ⟨b, hb, hzb, c, hc, hx⟩
    obtain ⟨b', hb', hzb', ⟨j, hj, hbj⟩ | ⟨h, -⟩⟩ := exists_homogeneous_mul_eq 𝒜 dA hz hb hzb
    · obtain rfl : j = n := by lia
      refine ⟨Submodule.Quotient.mk (gradeCycles.ofMem 𝒜 dA b' hbj hb'),
        (gradeHomologyMulLeft_mk_eq_mk_iff 𝒜 dA z hz hdz j _ x).2 ⟨-c, neg_mem hc, ?_⟩⟩
      rw [gradeCycles.coe_ofMem, hzb', ← hx, map_neg, sub_add_cancel_left]
    · lia
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨c, hc, hcx⟩ := (gradeHomologyMulLeft_mk_eq_mk_iff 𝒜 dA z hz hdz n b x).1 hb
    exact ⟨_, gradeCycles.differential_coe b, SetLike.mul_mem_graded hz (gradeCycles.coe_mem b),
      -c, neg_mem hc, by rw [map_neg, hcx, neg_sub, add_sub_cancel]⟩

namespace EvenVariableAlgebra

omit [GradedAlgebra 𝒜] in
variable {𝒜} in
/-- For a variable `x` of degree `K` and an element `a` of degree `k`, the element $ax^{(i)}$ of
$A\langle x\rangle$ has degree $iK+k$. -/
theorem monomial_mem_grade_add {K i k : ℕ} {a : A} (ha : a ∈ 𝒜 k) :
    monomial i a ∈ grade 𝒜 K (i * K + k) :=
  Nat.add_comm k _ ▸ monomial_mem_grade 𝒜 K i k ha

omit [GradedAlgebra 𝒜] in
variable {𝒜} in
/-- The coefficient of $x^{(i)}$ in an element of degree $iK+k$ has degree `k`. -/
theorem coeff_mem_of_mem_grade_add {K i k : ℕ} {y : EvenVariableAlgebra A}
    (hy : y ∈ grade 𝒜 K (i * K + k)) : y.coeff i ∈ 𝒜 k := by
  simpa using coeff_mem_of_mem_grade hy (Nat.le_add_right (i * K) k)

variable [IsDifferentialGradedAlgebra 𝒜 dA] [IsStrictlyGradedComm 𝒜] {d : ℕ} {z : A}
  (hz : z ∈ 𝒜 d) (hdz : dA z = 0) (hd : Odd d)

/-! ### The filtered complex -/

local notation "∂" => evenPolynomialDifferential 𝒜 dA z
local notation "𝒳" => cohomologicalGrade (grade 𝒜 (d + 1))
local notation "Φ" => fun p : ℤ ↦ coeffFiltration R A (-p)

include hz hdz hd in
/-- For a cycle `z` of odd degree `d`, the algebra $A\langle x\rangle$ with `x` of degree $d+1$ and
$\partial x=z$ is a differential graded algebra. -/
theorem isDifferentialGradedAlgebra_evenPolynomialDifferential :
    IsDifferentialGradedAlgebra (grade 𝒜 (d + 1)) ∂ :=
  have : Fact (Even (d + 1)) := ⟨hd.add_one⟩
  evenPolynomialDifferential_isDGA 𝒜 dA d.succ_pos (by simpa using hz) hdz

include hz hdz hd in
/-- For a cycle `z` of odd degree, the differential of $A\langle x\mid\partial x=z\rangle$ raises
the cohomological degree by one. -/
theorem evenPolynomialDifferential_mem_cohomologicalGrade (n : ℤ) (x : EvenVariableAlgebra A)
    (hx : x ∈ 𝒳 n) : ∂ x ∈ 𝒳 (n + 1) := by
  have := isDifferentialGradedAlgebra_evenPolynomialDifferential 𝒜 dA hz hdz hd
  rcases lt_or_ge 0 n with hn | hn
  · rw [eq_zero_of_mem_cohomologicalGrade_of_pos _ hn hx, map_zero]
    exact zero_mem _
  · obtain ⟨_ | m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by lia⟩
    · rw [cohomologicalGrade_neg_natCast] at hx
      rw [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := grade 𝒜 (d + 1)) (d := ∂) hx]
      exact zero_mem _
    · rw [cohomologicalGrade_neg_natCast] at hx
      rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring, cohomologicalGrade_neg_natCast]
      exact IsDifferentialGradedAlgebra.d_mem hx

include hz hdz hd in
/-- For a cycle `z` of odd degree, the differential of $A\langle x\mid\partial x=z\rangle$ has
square zero. -/
theorem evenPolynomialDifferential_evenPolynomialDifferential (x : EvenVariableAlgebra A) :
    ∂ (∂ x) = 0 :=
  have := isDifferentialGradedAlgebra_evenPolynomialDifferential 𝒜 dA hz hdz hd
  IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := grade 𝒜 (d + 1)) x

/-- The submodules $\sum_{i\le-p}Ax^{(i)}$ of $A\langle x\rangle$ decrease as `p` increases. -/
theorem antitone_coeffFiltration_neg : Antitone fun p : ℤ ↦ coeffFiltration R A (-p) :=
  fun _ _ h ↦ coeffFiltration_mono R (neg_le_neg h)

omit [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] in
variable (d) in
/-- The filtration of $A\langle x\rangle$ is finite in every degree. -/
theorem exists_cohomologicalGrade_le_and_eq_bot (n : ℤ) :
    ∃ a b, 𝒳 n ≤ (Φ) a ∧ (Φ) b ⊓ 𝒳 n = ⊥ := by
  refine ⟨min n 0, 1, fun x hx ↦ ?_, ?_⟩
  · rcases lt_or_ge 0 n with hn | hn
    · rw [eq_zero_of_mem_cohomologicalGrade_of_pos _ hn hx]
      exact zero_mem _
    · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn
      rw [cohomologicalGrade_neg_natCast] at hx
      exact mem_coeffFiltration_of_mem_grade R 𝒜 d.succ_pos
        (by rw [min_eq_left hn]; push_cast; nlinarith) hx
  · rw [show (Φ) 1 = ⊥ from coeffFiltration_eq_bot R (by simp), bot_inf_eq]

/-- **The filtration of the complex $A\langle x\rangle$** by the submodules
$\sum_{i\le p}Ax^{(i)}$ ([Avr98, Remark 6.1.6]). The homological degrees `p` and `n` are the
degrees `-p` and `-n`. -/
noncomputable def filteredComplex : Filtered (ModuleCat.{v} R) :=
  filteredOfSubmodules ∂ 𝒳 (evenPolynomialDifferential_mem_cohomologicalGrade 𝒜 dA hz hdz hd)
    (fun _ x _ ↦ evenPolynomialDifferential_evenPolynomialDifferential 𝒜 dA hz hdz hd x)
    Φ antitone_coeffFiltration_neg
    fun _ _ hx ↦ evenPolynomialDifferential_mem_coeffFiltration 𝒜 dA z R hx

/-! ### The second page on elements -/

variable (P k : ℕ)

section

omit [IsDifferentialGradedAlgebra 𝒜 dA]

include hz hd in
/-- For `z` of odd degree, $(-1)^{|b|}bz=zb$. -/
theorem signRingHom_mul_eq (b : A) : signRingHom 𝒜 1 b * z = z * b := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add b b' hb hb' => rw [map_add, add_mul, hb, hb', mul_add]
  | @homogeneous n b =>
    rw [signRingHom_of_mem 𝒜 1 n b.2, IsStrictlyGradedComm.graded_comm (𝒜 := 𝒜) hz b.2, one_mul,
      smul_mul_assoc, pow_mul, hd.neg_one_pow]

include hz hd in
/-- For `z` of odd degree, the coefficient of $x^{(i)}$ in the differential of $\sum a_ix^{(i)}$ in
$A\langle x\mid\partial x=z\rangle$ is $\partial a_i+za_{i+1}$. -/
theorem coeff_evenPolynomialDifferential (y : EvenVariableAlgebra A) (i : ℕ) :
    (∂ y).coeff i = dA (y.coeff i) + z * y.coeff (i + 1) := by
  rw [evenPolynomialDifferential_coeff, signRingHom_mul_eq 𝒜 hz hd]

include hz hd in
/-- The elements of $Z^2_{p,q}$, for $p=P$ and $p+q=P(d+1)+k$: the elements
$y=\sum_{i\le P}a_ix^{(i)}$ of degree $P(d+1)+k$ with $\partial a_P=0$ and
$\partial a_{P-1}+za_P=0$. -/
theorem mem_pageCycles_two_iff {m : ℕ} {y : EvenVariableAlgebra A} :
    y ∈ pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) (-(m : ℤ)) ↔
      (y ∈ coeffFiltration R A P ∧ y ∈ grade 𝒜 (d + 1) m) ∧ dA (y.coeff P) = 0 ∧
        ∀ i, i + 1 = P → dA (y.coeff i) + z * y.coeff P = 0 := by
  rw [mem_pageCycles, cohomologicalGrade_neg_natCast, neg_neg]
  refine and_congr_right fun hy ↦ ?_
  have hyP : y.coeff (P + 1) = 0 := hy.1 _ (by push_cast; lia)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h P (by lia)
      rwa [coeff_evenPolynomialDifferential 𝒜 dA hz hd, hyP, mul_zero, add_zero] at this
    · rintro i rfl
      have := h i (by push_cast; lia)
      rwa [coeff_evenPolynomialDifferential 𝒜 dA hz hd] at this
  · rintro ⟨h0, h1⟩ i hi
    rw [coeff_evenPolynomialDifferential 𝒜 dA hz hd]
    obtain hi' | rfl | hi' : i + 1 = P ∨ i = P ∨ P < i := by lia
    · rw [hi']
      exact h1 i hi'
    · rw [h0, hyP, mul_zero, add_zero]
    · rw [hy.1 i (by lia), hy.1 (i + 1) (by push_cast; lia), map_zero, mul_zero, add_zero]

end

include hz hd in
private theorem exists_of_mem_pageBoundaries_two {y : EvenVariableAlgebra A}
    (hy : y ∈ pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) (-((P * (d + 1) + k : ℕ) : ℤ)))
    (h : y ∈ pageBoundaries ∂ 𝒳 Φ 2 (-(P : ℤ)) (-((P * (d + 1) + k : ℕ) : ℤ))) :
    ∃ b, dA b = 0 ∧ z * b ∈ 𝒜 k ∧ ∃ c ∈ 𝒜 (k + 1), z * b + dA c = y.coeff P := by
  have hn : -((P * (d + 1) + k : ℕ) : ℤ) - 1 = -((P * (d + 1) + (k + 1) : ℕ) : ℤ) := by
    push_cast; ring
  have hyk : y.coeff P ∈ 𝒜 k := coeff_mem_of_mem_grade_add (by
    simpa only [cohomologicalGrade_neg_natCast] using (mem_pageCycles.1 hy).1.2)
  rw [mem_pageBoundaries, hn] at h
  obtain ⟨u, hu, v, hv, rfl⟩ := h
  have hvP : v.coeff (P + 1 + 1) = 0 := (mem_pageCycles.1 hv).1.1 _ (by push_cast; lia)
  have hdv : dA (v.coeff (P + 1)) = 0 := by
    have := (mem_pageCycles.1 hv).2 (P + 1) (by push_cast; lia)
    rwa [coeff_evenPolynomialDifferential 𝒜 dA hz hd, hvP, mul_zero, add_zero] at this
  have huP : u.coeff P = 0 := (mem_pageCycles.1 hu).1.1 _ (by lia)
  have hvk : v.coeff P ∈ 𝒜 (k + 1) := coeff_mem_of_mem_grade_add (by
    simpa only [cohomologicalGrade_neg_natCast] using (mem_pageCycles.1 hv).1.2)
  have he : (u + ∂ v).coeff P = z * v.coeff (P + 1) + dA (v.coeff P) := by
    rw [coeff_add, Finsupp.add_apply, huP, zero_add,
      coeff_evenPolynomialDifferential 𝒜 dA hz hd, add_comm]
  refine ⟨v.coeff (P + 1), hdv, ?_, v.coeff P, hvk, he.symm⟩
  rw [he] at hyk
  simpa using sub_mem hyk (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := dA) hvk)

omit [IsStrictlyGradedComm 𝒜] in
include hz in
/-- A cycle `b` with `zb` homogeneous may be replaced by one for which $bx^{(P+1)}$ is
homogeneous. -/
private theorem exists_monomial_succ_mem_grade {b : A} (hb : dA b = 0) (hzb : z * b ∈ 𝒜 k) :
    ∃ b', dA b' = 0 ∧ z * b' = z * b ∧
      monomial (P + 1) b' ∈ grade 𝒜 (d + 1) (P * (d + 1) + (k + 1)) := by
  obtain ⟨b', hb', hzb', hj⟩ := exists_homogeneous_mul_eq 𝒜 dA hz hb hzb
  refine ⟨b', hb', hzb', ?_⟩
  rcases hj with ⟨j, rfl, hj⟩ | ⟨-, rfl⟩
  · have := monomial_mem_grade 𝒜 (d + 1) (P + 1) j hj
    rwa [show j + (P + 1) * (d + 1) = P * (d + 1) + (d + j + 1) by ring] at this
  · rw [monomial_zero]
    exact zero_mem _

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
include hz hd in
/-- The coefficients of $\partial(bx^{(P+1)}+cx^{(P)})$ in degrees `≥ P`, for a cycle `b`. -/
private theorem coeff_evenPolynomialDifferential_monomial_succ_add {b c : A} (hb : dA b = 0)
    {i : ℕ} (hi : P ≤ i) :
    (∂ (monomial (P + 1) b + monomial P c)).coeff i = if i = P then z * b + dA c else 0 := by
  rw [coeff_evenPolynomialDifferential 𝒜 dA hz hd, coeff_add, coeff_monomial,
    coeff_monomial, Finsupp.add_apply, Finsupp.add_apply]
  obtain rfl | rfl | hi : i = P ∨ i = P + 1 ∨ P + 1 < i := by lia
  · rw [Finsupp.single_eq_of_ne (by lia), Finsupp.single_eq_same, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by lia), zero_add, add_zero, ite_eq_left rfl, add_comm]
  · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by lia),
      Finsupp.single_eq_of_ne (by lia), Finsupp.single_eq_of_ne (by lia), add_zero, hb,
      add_zero, mul_zero, add_zero, ite_eq_right (by lia)]
  · rw [Finsupp.single_eq_of_ne (by lia), Finsupp.single_eq_of_ne (by lia),
      Finsupp.single_eq_of_ne (by lia), Finsupp.single_eq_of_ne (by lia), add_zero, map_zero,
      mul_zero, add_zero, ite_eq_right (by lia)]

include hz hdz hd in
private theorem mem_pageBoundaries_two_of_eq {y : EvenVariableAlgebra A}
    (hy : y ∈ pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) (-((P * (d + 1) + k : ℕ) : ℤ)))
    {b c : A} (hb : dA b = 0) (hzb : z * b ∈ 𝒜 k) (hc : c ∈ 𝒜 (k + 1))
    (h : z * b + dA c = y.coeff P) :
    y ∈ pageBoundaries ∂ 𝒳 Φ 2 (-(P : ℤ)) (-((P * (d + 1) + k : ℕ) : ℤ)) := by
  have hn : -((P * (d + 1) + k : ℕ) : ℤ) - 1 = -((P * (d + 1) + (k + 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [mem_pageBoundaries, hn]
  obtain ⟨b', hb', hzb', hbg⟩ := exists_monomial_succ_mem_grade 𝒜 dA hz P k hb hzb
  let v := monomial (P + 1) b' + monomial P c
  have hdv (i : ℕ) (hi : P ≤ i) : (∂ v).coeff i = if i = P then y.coeff P else 0 := by
    rw [coeff_evenPolynomialDifferential_monomial_succ_add 𝒜 dA hz hd P hb' hi, hzb', h]
  have hvX : v ∈ 𝒳 (-((P * (d + 1) + (k + 1) : ℕ) : ℤ)) := by
    rw [cohomologicalGrade_neg_natCast]
    exact add_mem hbg (monomial_mem_grade_add hc)
  obtain ⟨⟨hyΦ, hyX⟩, hdy⟩ := mem_pageCycles.1 hy
  refine ⟨y - ∂ v, mem_pageCycles.2 ⟨⟨?_, sub_mem hyX ?_⟩, ?_⟩, v,
    mem_pageCycles.2 ⟨⟨?_, hvX⟩, ?_⟩, sub_add_cancel _ _⟩
  · intro i hi
    rw [coeff_sub, Finsupp.sub_apply, hdv i (by lia)]
    split_ifs with h
    · rw [h, sub_self]
    · rw [hyΦ i (by lia), sub_zero]
  · have := evenPolynomialDifferential_mem_cohomologicalGrade 𝒜 dA hz hdz hd _ v hvX
    rwa [← hn, sub_add_cancel] at this
  · rw [map_sub, evenPolynomialDifferential_evenPolynomialDifferential 𝒜 dA hz hdz hd, sub_zero]
    rwa [show -(P : ℤ) + 2 = -(P : ℤ) + 1 + (2 - 1) by ring] at hdy
  · exact add_mem (monomial_mem_coeffFiltration _ (by push_cast; lia) _)
      (monomial_mem_coeffFiltration _ (by lia) _)
  · intro i hi
    rw [hdv i (by lia), ite_eq_right (by lia)]

include hz hdz hd in
/-- An element of $Z^2_{p,q}$ lies in $D^2_{p,q}$ if and only if its leading coefficient is `zb`
plus a boundary, for a cycle `b`. -/
theorem mem_pageBoundaries_two_iff {y : EvenVariableAlgebra A}
    (hy : y ∈ pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) (-((P * (d + 1) + k : ℕ) : ℤ))) :
    y ∈ pageBoundaries ∂ 𝒳 Φ 2 (-(P : ℤ)) (-((P * (d + 1) + k : ℕ) : ℤ)) ↔
      ∃ b, dA b = 0 ∧ z * b ∈ 𝒜 k ∧ ∃ c ∈ 𝒜 (k + 1), z * b + dA c = y.coeff P :=
  ⟨exists_of_mem_pageBoundaries_two 𝒜 dA hz hd P k hy, fun ⟨_, hb, hzb, _, hc, h⟩ ↦
    mem_pageBoundaries_two_of_eq 𝒜 dA hz hdz hd P k hy hb hzb hc h⟩

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
include hz hd in
/-- **The second page in terms of leading coefficients**: every class of degree `k` which is
annihilated by the class of `z` (every class, for $P=0$) is the class of the leading coefficient
of an element of $Z^2_{p,q}$, for $p=P$ and $p+q=P(d+1)+k$. -/
theorem exists_mem_pageCycles_two {a : A} (ha : a ∈ 𝒜 k) (hda : dA a = 0)
    (hza : P ≠ 0 → ∃ c ∈ 𝒜 (d + k + 1), dA c = z * a) :
    ∃ y ∈ pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) (-((P * (d + 1) + k : ℕ) : ℤ)), y.coeff P = a := by
  cases P with
  | zero =>
    refine ⟨monomial 0 a, (mem_pageCycles_two_iff 𝒜 dA hz hd 0).2 ⟨⟨?_, ?_⟩, ?_, by lia⟩, by simp⟩
    · exact monomial_mem_coeffFiltration _ le_rfl _
    · exact monomial_mem_grade_add ha
    · simpa using hda
  | succ P =>
    obtain ⟨c, hc, hdc⟩ := hza P.succ_ne_zero
    refine ⟨monomial (P + 1) a - monomial P c,
      (mem_pageCycles_two_iff 𝒜 dA hz hd (P + 1)).2 ⟨⟨?_, ?_⟩, ?_, fun i hi ↦ ?_⟩, by simp⟩
    · exact sub_mem (monomial_mem_coeffFiltration _ le_rfl _)
        (monomial_mem_coeffFiltration _ (by push_cast; lia) _)
    · refine sub_mem (monomial_mem_grade_add ha) ?_
      have := monomial_mem_grade 𝒜 (d + 1) P _ hc
      rwa [show d + k + 1 + P * (d + 1) = (P + 1) * (d + 1) + k by ring] at this
    · simpa using hda
    · obtain rfl : i = P := by lia
      simp [hdc]

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
include hz hd in
/-- The leading coefficient of an element of $Z^2_{p,q}$, for $p=P$ and $p+q=P(d+1)+k$, is a cycle
of degree `k`, whose product with `z` is a boundary if $P\ge1$. -/
theorem coeff_of_mem_pageCycles_two {y : EvenVariableAlgebra A}
    (hy : y ∈ pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) (-((P * (d + 1) + k : ℕ) : ℤ))) :
    y.coeff P ∈ 𝒜 k ∧ dA (y.coeff P) = 0 ∧
      (P ≠ 0 → ∃ c ∈ 𝒜 (d + k + 1), dA c = z * y.coeff P) := by
  obtain ⟨⟨-, hyg⟩, h0, h1⟩ := (mem_pageCycles_two_iff 𝒜 dA hz hd P).1 hy
  refine ⟨coeff_mem_of_mem_grade_add hyg, h0, fun hP ↦ ?_⟩
  obtain ⟨P, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP
  refine ⟨-y.coeff P, neg_mem (coeff_mem_of_mem_grade_add (K := d + 1) ?_), ?_⟩
  · rwa [show P * (d + 1) + (d + k + 1) = (P + 1) * (d + 1) + k by ring]
  · rw [map_neg, neg_eq_iff_add_eq_zero]
    exact h1 P rfl

/-- The map from $Z^2_{p,q}$ to $H_k(A)$, for $p=P$ and $p+q=n=P(d+1)+k$, which sends an element to
the class of its leading coefficient. -/
noncomputable def leadingClass {n : ℤ} (hn : n = -((P * (d + 1) + k : ℕ) : ℤ)) :
    pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) n →ₗ[R] gradeHomology 𝒜 dA k where
  toFun y := Submodule.Quotient.mk (gradeCycles.ofMem 𝒜 dA (y.1.coeff P)
    (coeff_of_mem_pageCycles_two 𝒜 dA hz hd P k (hn ▸ y.2)).1
    (coeff_of_mem_pageCycles_two 𝒜 dA hz hd P k (hn ▸ y.2)).2.1)
  map_add' _ _ := rfl
  map_smul' r y := congrArg Submodule.Quotient.mk (gradeCycles.ext (by
    simp [gradeCycles.coe_ofMem]))

include hdz in
/-- For $n=P(d+1)+k$, the class in $H_k(A)$ of the leading coefficient of an element of
$Z^2_{P,n-P}$ lies in $wH_{k-d}(A)$ if and only if the element lies in the denominator of the second
page. -/
theorem leadingClass_mem_mulClassRange_iff {n : ℤ} (hn : n = -((P * (d + 1) + k : ℕ) : ℤ))
    (y : pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) n) :
    leadingClass 𝒜 dA hz hd P k hn y ∈ mulClassRange 𝒜 dA z k ↔
      y.1 ∈ pageBoundaries ∂ 𝒳 Φ 2 (-(P : ℤ)) n := by
  subst hn
  exact (mk_mem_mulClassRange_iff _).trans
    (mem_pageBoundaries_two_iff 𝒜 dA hz hdz hd P k y.2).symm

/-- For $P\ge1$ and $n=P(d+1)+k$, the class in $H_k(A)$ of the leading coefficient of an element of
$Z^2_{P,n-P}$ is annihilated by the class `w` of `z`. -/
theorem leadingClass_mem_mulClassAnnihilator {n : ℤ} (hn : n = -((P * (d + 1) + k : ℕ) : ℤ))
    (hP : P ≠ 0) (y : pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) n) :
    leadingClass 𝒜 dA hz hd P k hn y ∈ mulClassAnnihilator 𝒜 dA z hz hdz k :=
  (mk_mem_mulClassAnnihilator_iff _).2
    ((coeff_of_mem_pageCycles_two 𝒜 dA hz hd P k (hn ▸ y.2)).2.2 hP)

/-- Let $n=P(d+1)+k$. A class in $H_k(A)$, which is annihilated by `w` if $P\ge1$, is the class of
the leading coefficient of an element of $Z^2_{P,n-P}$. -/
theorem exists_leadingClass_eq {n : ℤ} (hn : n = -((P * (d + 1) + k : ℕ) : ℤ))
    (a : gradeHomology 𝒜 dA k) (ha : P ≠ 0 → a ∈ mulClassAnnihilator 𝒜 dA z hz hdz k) :
    ∃ y, leadingClass 𝒜 dA hz hd P k hn y = a := by
  subst hn
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, hy, hyx⟩ := exists_mem_pageCycles_two 𝒜 dA hz hd P k (gradeCycles.coe_mem x)
    (gradeCycles.differential_coe x) fun hP ↦ (mk_mem_mulClassAnnihilator_iff x).1 (ha hP)
  exact ⟨⟨y, hy⟩, congrArg _ (gradeCycles.ext hyx)⟩

include hz hdz hd in
/-- **The vanishing on the second page** ([Avr98, Remark 6.1.6]): if
$(0:_{H(A)}w)_m\subseteq wH_{m-d}(A)$ for all $m<s$, then ${}^2E_{p,q}=0$ for $p\ge1$ and
$q<dp+s$. -/
theorem pageCycles_two_le_pageBoundaries {s P m : ℕ}
    (hs : ∀ m < s, mulClassAnnihilator 𝒜 dA z hz hdz m ≤ mulClassRange 𝒜 dA z m)
    (hP : P ≠ 0) (hm : m < P * (d + 1) + s) :
    pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) (-(m : ℤ)) ≤ pageBoundaries ∂ 𝒳 Φ 2 (-(P : ℤ)) (-(m : ℤ)) := by
  intro y hy
  rcases le_or_gt (P * (d + 1)) m with hPm | hPm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hPm
    exact (leadingClass_mem_mulClassRange_iff 𝒜 dA hz hdz hd P k rfl ⟨y, hy⟩).1
      (hs k (by lia) (leadingClass_mem_mulClassAnnihilator 𝒜 dA hz hdz hd P k rfl hP _))
  · refine mem_pageBoundaries_of_mem_succ antitone_coeffFiltration_neg hy ?_
    have hyP : y.coeff P = 0 := by
      have := (mem_pageCycles.1 hy).1.2
      rw [cohomologicalGrade_neg_natCast] at this
      simpa [hPm.not_ge] using this P
    intro i hi
    obtain rfl | hi : i = P ∨ P < i := by lia
    · exact hyP
    · exact (mem_pageCycles.1 hy).1.1 i (by lia)

/-! ### Convergence -/

omit [IsDifferentialGradedAlgebra 𝒜 dA] [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] in
/-- An element of the first step of the filtration is its constant coefficient. -/
theorem coeffEmbedding_coeff_zero_of_mem {y : EvenVariableAlgebra A}
    (hy : y ∈ coeffFiltration R A 0) : coeffEmbedding (y.coeff 0) = y := by
  ext i
  rw [coeffEmbedding_apply, coeff_monomial]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hi.ne', hy i (by exact_mod_cast hi)]

omit [IsDifferentialGradedAlgebra 𝒜 dA] [IsStrictlyGradedComm 𝒜] in
/-- The class of a cycle in the first step of the filtration comes from $H(A)$. -/
theorem mk_mem_range_homologyMap {n : ℕ}
    (y : gradeCycles (grade 𝒜 (d + 1)) ∂ n)
    (hy : ((y : grade 𝒜 (d + 1) n) : EvenVariableAlgebra A) ∈ coeffFiltration R A 0) :
    Submodule.Quotient.mk y ∈ LinearMap.range (homologyMap 𝒜 dA d z n) := by
  have hy' := coeffEmbedding_coeff_zero_of_mem hy
  have h0 := (coeffEmbedding_mem_grade_iff 𝒜 (d + 1) n _).1 (hy'.symm ▸ gradeCycles.coe_mem y)
  have hd0 := coeffEmbedding_injective ((evenPolynomialDifferential_inclusion 𝒜 dA z _).symm.trans
    ((congrArg ∂ hy').trans ((gradeCycles.differential_coe y).trans (map_zero _).symm)))
  exact ⟨Submodule.Quotient.mk (gradeCycles.ofMem 𝒜 dA _ h0 hd0), homologyMap_mk 𝒜 dA d z n _ y
    hy'.symm⟩

variable {s : ℕ} (hs : ∀ m < s, mulClassAnnihilator 𝒜 dA z hz hdz m ≤ mulClassRange 𝒜 dA z m)

include hz hdz hd hs in
/-- The convergence of the spectral sequence in the degrees `n` in which the terms
${}^2E_{p,n-p}$ vanish for $p>P$: a cycle of degree `n` differs by a boundary from a cycle
$\sum_{i\le P}a_ix^{(i)}$. -/
theorem exists_mk_eq_mk_of_lt {n : ℕ} (hn : n < (P + 1) * (d + 1) + s)
    (y : gradeCycles (grade 𝒜 (d + 1)) ∂ n) :
    ∃ y' : gradeCycles (grade 𝒜 (d + 1)) ∂ n,
      ((y' : grade 𝒜 (d + 1) n) : EvenVariableAlgebra A) ∈ coeffFiltration R A P ∧
        (Submodule.Quotient.mk y' : gradeHomology (grade 𝒜 (d + 1)) ∂ n) =
          Submodule.Quotient.mk y := by
  have hyn := gradeCycles.coe_mem y
  obtain ⟨y', hy', hyn', hdy', v, hv, hyv⟩ := exists_add_eq_of_forall_pageCycles_le ∂ 𝒳
    (evenPolynomialDifferential_mem_cohomologicalGrade 𝒜 dA hz hdz hd)
    (fun _ x _ ↦ evenPolynomialDifferential_evenPolynomialDifferential 𝒜 dA hz hdz hd x)
    Φ antitone_coeffFiltration_neg
    (fun _ _ hx ↦ evenPolynomialDifferential_mem_coeffFiltration 𝒜 dA z R hx)
    (exists_cohomologicalGrade_le_and_eq_bot 𝒜 d)
    (p := -(P : ℤ)) (n := -(n : ℤ)) zero_le_two
    (fun p' hp' ↦ by
      obtain ⟨Q, rfl⟩ : ∃ Q : ℕ, p' = -(Q : ℤ) := ⟨p'.natAbs, by lia⟩
      refine pageCycles_two_le_pageBoundaries 𝒜 dA hz hdz hd hs (by lia) (hn.trans_le ?_)
      gcongr
      lia)
    (by rwa [cohomologicalGrade_neg_natCast]) (gradeCycles.differential_coe y)
  rw [cohomologicalGrade_neg_natCast] at hyn'
  rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
    cohomologicalGrade_neg_natCast] at hv
  have := isDifferentialGradedAlgebra_evenPolynomialDifferential 𝒜 dA hz hdz hd
  refine ⟨gradeCycles.ofMem _ _ y' hyn' hdy', by simpa using hy', Eq.symm ?_⟩
  rw [gradeHomology_mk_eq_mk_iff]
  exact ⟨v, hv, by rw [gradeCycles.coe_ofMem, ← hyv, add_sub_cancel_left]⟩

include hz hdz hd hs in
/-- The terms of the pages $E^r$, for $r\ge2$, from which a differential maps to $E^r_{P,n-P}$
vanish in the degrees $n\le(P+2)(d+1)+s-2$. -/
theorem pageCycles_sub_le_pageBoundaries {n : ℕ} (hn : n + 1 < (P + 2) * (d + 1) + s) (r : ℤ)
    (hr : 2 ≤ r) : pageCycles ∂ 𝒳 Φ r (-(P : ℤ) - r) (-(n : ℤ) - 1) ≤
      pageBoundaries ∂ 𝒳 Φ r (-(P : ℤ) - r) (-(n : ℤ) - 1) := by
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_two.trans hr)
  rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
    show -(P : ℤ) - (r : ℕ) = -((P + r : ℕ) : ℤ) by push_cast; ring]
  refine pageCycles_le_pageBoundaries_of_le ∂ 𝒳
    (evenPolynomialDifferential_mem_cohomologicalGrade 𝒜 dA hz hdz hd)
    (fun _ x _ ↦ evenPolynomialDifferential_evenPolynomialDifferential 𝒜 dA hz hdz hd x)
    Φ antitone_coeffFiltration_neg
    (fun _ _ hx ↦ evenPolynomialDifferential_mem_coeffFiltration 𝒜 dA z R hx) zero_le_two hr
    (pageCycles_two_le_pageBoundaries 𝒜 dA hz hdz hd hs (by lia) (hn.trans_le ?_))
  gcongr
  exact_mod_cast hr

include hz hdz hd hs in
/-- The boundaries of degree `n` in the step `P` of the filtration are zero in
${}^2E_{P,n-P}$, if the terms which map to it vanish. -/
theorem mem_pageBoundaries_two_of_eq_differential {n : ℕ} (hn : n + 1 < (P + 2) * (d + 1) + s)
    {v : EvenVariableAlgebra A} (hv : v ∈ grade 𝒜 (d + 1) (n + 1))
    (hdv : ∂ v ∈ coeffFiltration R A P) :
    ∂ v ∈ pageBoundaries ∂ 𝒳 Φ 2 (-(P : ℤ)) (-(n : ℤ)) := by
  have hn' : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  exact mem_pageBoundaries_of_forall_le
    (evenPolynomialDifferential_mem_cohomologicalGrade 𝒜 dA hz hdz hd)
    (fun _ x _ ↦ evenPolynomialDifferential_evenPolynomialDifferential 𝒜 dA hz hdz hd x)
    antitone_coeffFiltration_neg
    (fun _ _ hx ↦ evenPolynomialDifferential_mem_coeffFiltration 𝒜 dA z R hx)
    (exists_cohomologicalGrade_le_and_eq_bot 𝒜 d)
    (pageCycles_sub_le_pageBoundaries 𝒜 dA hz hdz hd P hs hn)
    (by rwa [hn', cohomologicalGrade_neg_natCast]) (by simpa using hdv)

include hz hdz hd hs in
/-- **[Avr98, Remark 6.1.6]**: if $(0:_{H(A)}w)_m\subseteq wH_{m-d}(A)$ for all $m<s$, then
$H_n(A)\to H_n(A\langle x\rangle)$ is surjective for $n\le d+s$. -/
theorem homologyMap_surjective_of_le_add {n : ℕ} (hn : n ≤ d + s) :
    Function.Surjective (homologyMap 𝒜 dA d z n) := by
  intro y
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨y', hy', hyy'⟩ := exists_mk_eq_mk_of_lt 𝒜 dA hz hdz hd 0 hs (by lia) y
  exact hyy' ▸ mk_mem_range_homologyMap 𝒜 dA y' (by simpa using hy')

include hz hdz hd hs in
/-- **[Avr98, Remark 6.1.6]**: if $(0:_{H(A)}w)_m\subseteq wH_{m-d}(A)$ for all $m<s$, then the
kernel of $H_n(A)\to H_n(A\langle x\rangle)$ is $wH_{n-d}(A)$ for $n\le2d+s$. -/
theorem ker_homologyMap_eq_mulClassRange {n : ℕ} (hn : n ≤ 2 * d + s) :
    LinearMap.ker (homologyMap 𝒜 dA d z n) = mulClassRange 𝒜 dA z n := by
  ext x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hx := gradeCycles.coe_mem x
  have hxE := (coeffEmbedding_mem_grade_iff 𝒜 (d + 1) n _).2 hx
  have hxΦ : coeffEmbedding ((x : 𝒜 n) : A) ∈ coeffFiltration R A 0 :=
    monomial_mem_coeffFiltration R le_rfl _
  have hn0 : -(n : ℤ) = -((0 * (d + 1) + n : ℕ) : ℤ) := by simp
  have hxZ : coeffEmbedding ((x : 𝒜 n) : A) ∈
      pageCycles ∂ 𝒳 Φ 2 (-((0 : ℕ) : ℤ)) (-(n : ℤ)) := by
    refine mem_pageCycles.2 ⟨⟨by simpa using hxΦ, by rwa [cohomologicalGrade_neg_natCast]⟩, ?_⟩
    rw [evenPolynomialDifferential_inclusion,
      gradeCycles.differential_coe, map_zero]
    exact zero_mem _
  have hcl : leadingClass 𝒜 dA hz hd 0 n hn0 ⟨_, hxZ⟩ = Submodule.Quotient.mk x :=
    congrArg Submodule.Quotient.mk (gradeCycles.ext (by simp [gradeCycles.coe_ofMem]))
  rw [LinearMap.mem_ker, homologyMap_mk_eq_zero_iff, ← hcl,
    leadingClass_mem_mulClassRange_iff 𝒜 dA hz hdz hd]
  constructor
  · rintro ⟨v, hv, hvx⟩
    change coeffEmbedding _ ∈ _
    rw [← hvx]
    exact mem_pageBoundaries_two_of_eq_differential 𝒜 dA hz hdz hd 0 hs (by lia) hv
      (hvx ▸ by simpa using hxΦ)
  · intro h
    obtain ⟨u, hu, v, hv, huv⟩ := mem_pageBoundaries.1 h
    have hu0 : u = 0 := (Submodule.mem_bot R).1
      ((coeffFiltration_eq_bot (A := A) R (p := -(-((0 : ℕ) : ℤ) + 1)) (by lia)).le hu.1.1)
    refine ⟨v, ?_, by simpa [hu0] using huv⟩
    simpa only [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      cohomologicalGrade_neg_natCast] using (mem_pageCycles.1 hv).1.2

/-! ### The second page -/

/-- The map from $Z^2_{p,q}$ to $(0:_{H(A)}w)_k/wH_{k-d}(A)$, for $p=P\ge1$ and
$p+q=n=P(d+1)+k$, which sends an element to the class of its leading coefficient. -/
noncomputable def leadingClassQuotient {n : ℤ} (hn : n = -((P * (d + 1) + k : ℕ) : ℤ))
    (hP : P ≠ 0) :
    pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) n →ₗ[R] mulClassAnnihilator 𝒜 dA z hz hdz k ⧸
      (mulClassRange 𝒜 dA z k).submoduleOf (mulClassAnnihilator 𝒜 dA z hz hdz k) :=
  Submodule.mkQ _ ∘ₗ LinearMap.codRestrict _ (leadingClass 𝒜 dA hz hd P k hn)
    (leadingClass_mem_mulClassAnnihilator 𝒜 dA hz hdz hd P k hn hP)

/-- For $P\ge1$ and $n=P(d+1)+k$, the map $Z^2_{P,n-P}\to(0:_{H(A)}w)_k/wH_{k-d}(A)$ given by the
leading coefficient is surjective. -/
theorem leadingClassQuotient_surjective {n : ℤ} (hn : n = -((P * (d + 1) + k : ℕ) : ℤ))
    (hP : P ≠ 0) : Function.Surjective (leadingClassQuotient 𝒜 dA hz hdz hd P k hn hP) := by
  intro a
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := exists_leadingClass_eq 𝒜 dA hz hdz hd P k hn a fun _ ↦ ha
  exact ⟨y, rfl⟩

/-- For $P\ge1$ and $n=P(d+1)+k$, an element of $Z^2_{P,n-P}$ goes to zero in
$(0:_{H(A)}w)_k/wH_{k-d}(A)$ if and only if it lies in the denominator of the second page. -/
theorem leadingClassQuotient_eq_zero_iff {n : ℤ} (hn : n = -((P * (d + 1) + k : ℕ) : ℤ))
    (hP : P ≠ 0) (y : pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) n) :
    leadingClassQuotient 𝒜 dA hz hdz hd P k hn hP y = 0 ↔
      y.1 ∈ pageBoundaries ∂ 𝒳 Φ 2 (-(P : ℤ)) n :=
  (Submodule.Quotient.mk_eq_zero _).trans
    (leadingClass_mem_mulClassRange_iff 𝒜 dA hz hdz hd P k hn y)

/-- The class in ${}^2E_{p,q}$ of an element of $Z^2_{p,q}$, for $p=P$ and $q=Pd+k$. -/
noncomputable def secondPageClass :
    pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) (-(P : ℤ) + -((P * d + k : ℕ) : ℤ)) →ₗ[R]
      (((filteredSpectralSequence (filteredComplex 𝒜 dA hz hdz hd)).page 2 zero_le_two).X
        (-(P : ℤ), -((P * d + k : ℕ) : ℤ)) : ModuleCat.{v} R) :=
  pageClass ∂ 𝒳 (evenPolynomialDifferential_mem_cohomologicalGrade 𝒜 dA hz hdz hd)
    (fun _ x _ ↦ evenPolynomialDifferential_evenPolynomialDifferential 𝒜 dA hz hdz hd x)
    Φ antitone_coeffFiltration_neg
    (fun _ _ hx ↦ evenPolynomialDifferential_mem_coeffFiltration 𝒜 dA z R hx) 2 _ _ zero_le_two

/-- Every element of ${}^2E_{p,q}$, for $q=pd+k$ with $k\ge0$, is the class of an element of
$Z^2_{p,q}$. -/
theorem secondPageClass_surjective :
    Function.Surjective (secondPageClass 𝒜 dA hz hdz hd P k) :=
  pageClass_surjective ∂ 𝒳 (evenPolynomialDifferential_mem_cohomologicalGrade 𝒜 dA hz hdz hd)
    (fun _ x _ ↦ evenPolynomialDifferential_evenPolynomialDifferential 𝒜 dA hz hdz hd x)
    Φ antitone_coeffFiltration_neg
    (fun _ _ hx ↦ evenPolynomialDifferential_mem_coeffFiltration 𝒜 dA z R hx) 2 _ _ zero_le_two

/-- The class in ${}^2E_{p,q}$ of an element of $Z^2_{p,q}$, for $q=pd+k$ with $k\ge0$, is zero if
and only if the element lies in the denominator of the second page. -/
theorem secondPageClass_eq_zero_iff
    (y : pageCycles ∂ 𝒳 Φ 2 (-(P : ℤ)) (-(P : ℤ) + -((P * d + k : ℕ) : ℤ))) :
    secondPageClass 𝒜 dA hz hdz hd P k y = 0 ↔
      y.1 ∈ pageBoundaries ∂ 𝒳 Φ 2 (-(P : ℤ)) (-(P : ℤ) + -((P * d + k : ℕ) : ℤ)) :=
  pageClass_eq_zero_iff ∂ 𝒳 (evenPolynomialDifferential_mem_cohomologicalGrade 𝒜 dA hz hdz hd)
    (fun _ x _ ↦ evenPolynomialDifferential_evenPolynomialDifferential 𝒜 dA hz hdz hd x)
    Φ antitone_coeffFiltration_neg
    (fun _ _ hx ↦ evenPolynomialDifferential_mem_coeffFiltration 𝒜 dA z R hx) zero_le_two y

private theorem neg_add_neg_eq (P k d : ℕ) :
    -(P : ℤ) + -((P * d + k : ℕ) : ℤ) = -((P * (d + 1) + k : ℕ) : ℤ) := by
  push_cast; ring

/-- **Remark 6.1.6** ([Avr98]), the second page for $p=0$: ${}^2E_{0,q}=H_q(A)/wH_{q-d}(A)$.

Source statement: "Its module ${}^2E_{p,q}$ is the homology of the complex
$$H_{q-d(p+1)}(A) \xrightarrow{w} H_{q-dp}(A) \xrightarrow{w} H_{q-d(p-1)}(A),$$
so for all $q$ there are equalities ${}^2E_{0,q} = \frac{H_q(A)}{w H_{q-d}(A)}$ and
${}^2E_{p,q} = \frac{(0 :_{H(A)} w)_{q-pd}}{w H_{q-(p+1)d}(A)}$ when $p \ge 1$."

The spectral sequence is AxiomMath's, of the filtered complex `filteredComplex`; the position
$(p,q)$ of the source is $(-p,-q)$.  The isomorphism sends the class of an element
$\sum a_ix^{(i)}$ to the class of its leading coefficient. -/
@[paper Avr98 "6.1.6" "(second page, p = 0)"]
noncomputable def secondPageZeroEquiv :
    (((filteredSpectralSequence (filteredComplex 𝒜 dA hz hdz hd)).page 2 zero_le_two).X
      (-((0 : ℕ) : ℤ), -((0 * d + k : ℕ) : ℤ)) : ModuleCat.{v} R) ≃ₗ[R]
      gradeHomology 𝒜 dA k ⧸ mulClassRange 𝒜 dA z k :=
  ((secondPageClass 𝒜 dA hz hdz hd 0 k).quotKerEquivOfSurjective
    (secondPageClass_surjective 𝒜 dA hz hdz hd _ _)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ (LinearMap.ker (Submodule.mkQ (mulClassRange 𝒜 dA z k) ∘ₗ
      leadingClass 𝒜 dA hz hd 0 k (by exact neg_add_neg_eq 0 k d))) (by
        ext y
        rw [LinearMap.mem_ker, LinearMap.mem_ker, secondPageClass_eq_zero_iff, LinearMap.comp_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          leadingClass_mem_mulClassRange_iff 𝒜 dA hz hdz hd]) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ ((Submodule.mkQ_surjective _).comp fun a ↦
      exists_leadingClass_eq 𝒜 dA hz hdz hd 0 k _ a fun h ↦ (h rfl).elim)

/-- **Remark 6.1.6** ([Avr98]), the second page for $p=P\ge1$:
${}^2E_{p,pd+k}=(0:_{H(A)}w)_k/wH_{k-d}(A)$.

Source statement: "Its module ${}^2E_{p,q}$ is the homology of the complex
$$H_{q-d(p+1)}(A) \xrightarrow{w} H_{q-dp}(A) \xrightarrow{w} H_{q-d(p-1)}(A),$$
so for all $q$ there are equalities ${}^2E_{0,q} = \frac{H_q(A)}{w H_{q-d}(A)}$ and
${}^2E_{p,q} = \frac{(0 :_{H(A)} w)_{q-pd}}{w H_{q-(p+1)d}(A)}$ when $p \ge 1$."

The spectral sequence is AxiomMath's, of the filtered complex `filteredComplex`; the position
$(p,q)$ of the source is $(-p,-q)$.  For $q<pd$ the term is zero, by `isZero_secondPage` with
$s=0$. -/
@[paper Avr98 "6.1.6" "(second page, p ≥ 1)"]
noncomputable def secondPageEquiv (hP : P ≠ 0) :
    (((filteredSpectralSequence (filteredComplex 𝒜 dA hz hdz hd)).page 2 zero_le_two).X
      (-(P : ℤ), -((P * d + k : ℕ) : ℤ)) : ModuleCat.{v} R) ≃ₗ[R]
      mulClassAnnihilator 𝒜 dA z hz hdz k ⧸
        (mulClassRange 𝒜 dA z k).submoduleOf (mulClassAnnihilator 𝒜 dA z hz hdz k) :=
  ((secondPageClass 𝒜 dA hz hdz hd P k).quotKerEquivOfSurjective
    (secondPageClass_surjective 𝒜 dA hz hdz hd _ _)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ (LinearMap.ker
      (leadingClassQuotient 𝒜 dA hz hdz hd P k (by exact neg_add_neg_eq P k d) hP)) (by
        ext y
        rw [LinearMap.mem_ker, LinearMap.mem_ker, secondPageClass_eq_zero_iff,
          leadingClassQuotient_eq_zero_iff]) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _
      (leadingClassQuotient_surjective 𝒜 dA hz hdz hd P k _ hP)

/-- **Remark 6.1.6** ([Avr98]), the first two columns from the second page on:
${}^rE_{0,q}={}^2E_{0,q}$ for $q\le2d+s$ and ${}^rE_{1,q}={}^2E_{1,q}$ for $q\le3d+s$, for all
$r\ge2$.

Source statement: "Setting $s = \inf\{n \mid (0 :_{H(A)} w)_n \ne w H_{n-d}(A)\}$, we get
${}^2E_{p,q} = 0$ for $p \ge 1$ and $q < dp + s$.  Since ${}^rd_{p,q}$ maps ${}^rE_{p,q}$ to
${}^rE_{p-r,q+r-1}$, we have ${}^2E_{0,q} = {}^\infty E_{0,q}$ for $q \le 2d + s$ and
${}^2E_{1,q} = {}^\infty E_{1,q}$ for $q \le 3d + s$."

This is the second statement, with $p=P\in\{0,1\}$: all the pages from the second one on have the
same term.  The number `s` is any one with $(0:_{H(A)}w)_m\subseteq wH_{m-d}(A)$ for all $m<s$, for
example the infimum in the source, or any number if the infimum is infinite. -/
@[paper Avr98 "6.1.6" "(first two columns)"]
noncomputable def pageEquivSecondPage (hP : P ≤ 1) {q : ℕ} (hq : q ≤ (P + 2) * d + s) {r : ℤ}
    (hr : 2 ≤ r) :
    (((filteredSpectralSequence (filteredComplex 𝒜 dA hz hdz hd)).page r
      (zero_le_two.trans hr)).X (-(P : ℤ), -(q : ℤ)) : ModuleCat.{v} R) ≃ₗ[R]
    (((filteredSpectralSequence (filteredComplex 𝒜 dA hz hdz hd)).page 2 zero_le_two).X
      (-(P : ℤ), -(q : ℤ)) : ModuleCat.{v} R) :=
  have hpq : -(P : ℤ) + -(q : ℤ) = -((P + q : ℕ) : ℤ) := by push_cast; ring
  have hZ (r : ℤ) (hr : 2 ≤ r) (y : EvenVariableAlgebra A) :
      y ∈ pageCycles ∂ 𝒳 Φ r (-(P : ℤ)) (-(P : ℤ) + -(q : ℤ)) ↔
        (y ∈ (Φ) (-(P : ℤ)) ∧ y ∈ 𝒳 (-(P : ℤ) + -(q : ℤ))) ∧ ∂ y = 0 := by
    have hbot : coeffFiltration R A (-(-(P : ℤ) + r)) = ⊥ := coeffFiltration_eq_bot R (by lia)
    rw [mem_pageCycles, hbot, Submodule.mem_bot]
  pageEquiv (evenPolynomialDifferential_mem_cohomologicalGrade 𝒜 dA hz hdz hd)
    (fun _ x _ ↦ evenPolynomialDifferential_evenPolynomialDifferential 𝒜 dA hz hdz hd x)
    antitone_coeffFiltration_neg
    (fun _ _ hx ↦ evenPolynomialDifferential_mem_coeffFiltration 𝒜 dA z R hx) zero_le_two
    (zero_le_two.trans hr)
    (Submodule.ext fun y ↦ (hZ r hr y).trans (hZ 2 le_rfl y).symm)
    fun y hy ↦ mem_pageBoundaries_iff_of_forall_le
      (fun _ x _ ↦ evenPolynomialDifferential_evenPolynomialDifferential 𝒜 dA hz hdz hd x)
      antitone_coeffFiltration_neg hr (fun r' hr' ↦ hpq ▸
        pageCycles_sub_le_pageBoundaries 𝒜 dA hz hdz hd P hs (by nlinarith) r' hr')
      ((hZ r hr y).2 ((hZ 2 le_rfl y).1 hy))

include hs in
/-- **Remark 6.1.6** ([Avr98]), the vanishing on the second page.

Source statement: "Setting $s = \inf\{n \mid (0 :_{H(A)} w)_n \ne w H_{n-d}(A)\}$, we get
${}^2E_{p,q} = 0$ for $p \ge 1$ and $q < dp + s$.  Since ${}^rd_{p,q}$ maps ${}^rE_{p,q}$ to
${}^rE_{p-r,q+r-1}$, we have ${}^2E_{0,q} = {}^\infty E_{0,q}$ for $q \le 2d + s$ and
${}^2E_{1,q} = {}^\infty E_{1,q}$ for $q \le 3d + s$."

This is the first statement, with $p=P$.  The number `s` is any one with $(0:_{H(A)}w)_m\subseteq
wH_{m-d}(A)$ for all $m<s$, for example the infimum in the source, or any number if the infimum is
infinite. -/
@[paper Avr98 "6.1.6" "(vanishing on the second page)"]
theorem isZero_secondPage (hP : P ≠ 0) {q : ℕ} (hq : q < d * P + s) :
    IsZero (((filteredSpectralSequence (filteredComplex 𝒜 dA hz hdz hd)).page 2 zero_le_two).X
      (-(P : ℤ), -(q : ℤ))) := by
  refine (isZero_page_iff ∂ 𝒳
    (evenPolynomialDifferential_mem_cohomologicalGrade 𝒜 dA hz hdz hd)
    (fun _ x _ ↦ evenPolynomialDifferential_evenPolynomialDifferential 𝒜 dA hz hdz hd x)
    Φ antitone_coeffFiltration_neg
    (fun _ _ hx ↦ evenPolynomialDifferential_mem_coeffFiltration 𝒜 dA z R hx) zero_le_two).2 ?_
  rw [show -(P : ℤ) + -(q : ℤ) = -((P + q : ℕ) : ℤ) by push_cast; ring]
  exact pageCycles_two_le_pageBoundaries 𝒜 dA hz hdz hd hs hP (by nlinarith)

/-! ### The isomorphisms and the short exact sequences -/

omit [IsDifferentialGradedAlgebra 𝒜 dA] [IsStrictlyGradedComm 𝒜] in
/-- The elements of $Z^2_{1,n-1}$ are the cycles $a_0+a_1x$ of degree `n`. -/
theorem mem_pageCycles_two_one_iff {n : ℕ} {y : EvenVariableAlgebra A} :
    y ∈ pageCycles ∂ 𝒳 Φ 2 (-((1 : ℕ) : ℤ)) (-(n : ℤ)) ↔
      y ∈ coeffFiltration R A 1 ∧ y ∈ grade 𝒜 (d + 1) n ∧ ∂ y = 0 := by
  rw [mem_pageCycles, cohomologicalGrade_neg_natCast, and_assoc]
  refine and_congr (by simp) (and_congr_right fun _ ↦ ?_)
  rw [coeffFiltration_eq_bot R (by simp), Submodule.mem_bot]

/-- The class in $H_n(A\langle x\rangle)$ of an element of $Z^2_{1,n-1}$, which is a cycle. -/
noncomputable def pageCyclesOneClass (n : ℕ) :
    pageCycles ∂ 𝒳 Φ 2 (-((1 : ℕ) : ℤ)) (-(n : ℤ)) →ₗ[R]
      gradeHomology (grade 𝒜 (d + 1)) ∂ n where
  toFun y := Submodule.Quotient.mk (gradeCycles.ofMem (grade 𝒜 (d + 1)) ∂ y.1
    ((mem_pageCycles_two_one_iff 𝒜 dA).1 y.2).2.1 ((mem_pageCycles_two_one_iff 𝒜 dA).1 y.2).2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hz hdz hd hs in
/-- If $(0:_{H(A)}w)_m\subseteq wH_{m-d}(A)$ for all $m<s$, every class in $H_n(A\langle x\rangle)$
with $n\le2d+s$ is the class of an element of $Z^2_{1,n-1}$, that is of a cycle $a_0+a_1x$. -/
theorem pageCyclesOneClass_surjective {n : ℕ} (hn : n ≤ 2 * d + s) :
    Function.Surjective (pageCyclesOneClass 𝒜 dA (d := d) (z := z) n) := by
  intro y
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨y', hy', hyy'⟩ := exists_mk_eq_mk_of_lt 𝒜 dA hz hdz hd 1 hs (by lia) y
  exact ⟨⟨_, (mem_pageCycles_two_one_iff 𝒜 dA).2 ⟨by simpa using hy', gradeCycles.coe_mem y',
    gradeCycles.differential_coe y'⟩⟩, hyy'⟩

include hs in
/-- Let $(0:_{H(A)}w)_m\subseteq wH_{m-d}(A)$ for all $m<s$, and $n=d+1+k\le2d+s$. If the class of a
cycle $a_0+a_1x$ in $H_n(A\langle x\rangle)$ is zero, then so is the class of $a_1$ in
$(0:_{H(A)}w)_k/wH_{k-d}(A)$. -/
theorem ker_pageCyclesOneClass_le {n : ℕ} (hn : n ≤ 2 * d + s)
    (hk : -(n : ℤ) = -((1 * (d + 1) + k : ℕ) : ℤ)) :
    LinearMap.ker (pageCyclesOneClass 𝒜 dA (d := d) (z := z) n) ≤
      LinearMap.ker (leadingClassQuotient 𝒜 dA hz hdz hd 1 k hk one_ne_zero) := by
  intro y hy
  have := isDifferentialGradedAlgebra_evenPolynomialDifferential 𝒜 dA hz hdz hd
  obtain ⟨v, hv, hvy⟩ := (gradeHomology_mk_eq_zero_iff (grade 𝒜 (d + 1)) ∂ _).1 hy
  replace hvy : ∂ v = y.1 := hvy
  refine (leadingClassQuotient_eq_zero_iff 𝒜 dA hz hdz hd 1 k hk one_ne_zero y).2 (hvy ▸ ?_)
  refine mem_pageBoundaries_two_of_eq_differential 𝒜 dA hz hdz hd 1 hs (by lia) hv ?_
  rw [hvy]
  simpa using ((mem_pageCycles_two_one_iff 𝒜 dA).1 y.2).1

/-- The map $H_n(A\langle x\rangle)\to(0:_{H(A)}w)_k/wH_{k-d}(A)$ for $n=d+1+k\le2d+s$, where
$(0:_{H(A)}w)_m\subseteq wH_{m-d}(A)$ for all $m<s$: the class of a cycle $a_0+a_1x$ goes to the
class of $a_1$ ([Avr98, Remark 6.1.6]). -/
noncomputable def homologyLeadingClass {n : ℕ} (hn : n ≤ 2 * d + s) (hk : n = d + 1 + k) :
    gradeHomology (grade 𝒜 (d + 1)) ∂ n →ₗ[R] mulClassAnnihilator 𝒜 dA z hz hdz k ⧸
      (mulClassRange 𝒜 dA z k).submoduleOf (mulClassAnnihilator 𝒜 dA z hz hdz k) :=
  (LinearMap.ker (pageCyclesOneClass 𝒜 dA n)).liftQ
      (leadingClassQuotient 𝒜 dA hz hdz hd 1 k (by rw [hk, one_mul]) one_ne_zero)
      (ker_pageCyclesOneClass_le 𝒜 dA hz hdz hd k hs hn _) ∘ₗ
    ((pageCyclesOneClass 𝒜 dA n).quotKerEquivOfSurjective
      (pageCyclesOneClass_surjective 𝒜 dA hz hdz hd hs hn)).symm.toLinearMap

/-- Let $(0:_{H(A)}w)_m\subseteq wH_{m-d}(A)$ for all $m<s$, and $n=d+1+k\le2d+s$. The map
$H_n(A\langle x\rangle)\to(0:_{H(A)}w)_k/wH_{k-d}(A)$ sends the class of a cycle in $Z^2_{1,n-1}$ to
the class of its leading coefficient. -/
theorem homologyLeadingClass_pageCyclesOneClass {n : ℕ} (hn : n ≤ 2 * d + s)
    (hk : n = d + 1 + k) (y : pageCycles ∂ 𝒳 Φ 2 (-((1 : ℕ) : ℤ)) (-(n : ℤ))) :
    homologyLeadingClass 𝒜 dA hz hdz hd k hs hn hk (pageCyclesOneClass 𝒜 dA n y) =
      leadingClassQuotient 𝒜 dA hz hdz hd 1 k (by rw [hk, one_mul]) one_ne_zero y := by
  rw [homologyLeadingClass, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- The map $H_n(A\langle x\rangle)\to(0:_{H(A)}w)_{n-d-1}/wH_{n-2d-1}(A)$ is surjective for
$d+1\le n\le2d+s$ ([Avr98, Remark 6.1.6]). -/
theorem homologyLeadingClass_surjective {n : ℕ} (hn : n ≤ 2 * d + s) (hk : n = d + 1 + k) :
    Function.Surjective (homologyLeadingClass 𝒜 dA hz hdz hd k hs hn hk) := by
  intro a
  obtain ⟨y, rfl⟩ := leadingClassQuotient_surjective 𝒜 dA hz hdz hd 1 k
    (n := -(n : ℤ)) (by rw [hk, one_mul]) one_ne_zero a
  exact ⟨_, homologyLeadingClass_pageCyclesOneClass 𝒜 dA hz hdz hd k hs hn hk y⟩

include hz hdz hd in
private theorem pageCyclesOneClass_mem_range_homologyMap {n : ℕ}
    {y : pageCycles ∂ 𝒳 Φ 2 (-((1 : ℕ) : ℤ)) (-(n : ℤ))}
    (h : y.1 ∈ pageBoundaries ∂ 𝒳 Φ 2 (-((1 : ℕ) : ℤ)) (-(n : ℤ))) :
    pageCyclesOneClass 𝒜 dA n y ∈ LinearMap.range (homologyMap 𝒜 dA d z n) := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_pageBoundaries.1 h
  have hun : u ∈ grade 𝒜 (d + 1) n := by
    simpa only [cohomologicalGrade_neg_natCast] using (mem_pageCycles.1 hu).1.2
  have hvn : v ∈ grade 𝒜 (d + 1) (n + 1) := by
    simpa only [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      cohomologicalGrade_neg_natCast] using (mem_pageCycles.1 hv).1.2
  have hdu : ∂ u = 0 := by
    have h2 := ((mem_pageCycles_two_one_iff 𝒜 dA).1 y.2).2.2
    rwa [← huv, map_add, evenPolynomialDifferential_evenPolynomialDifferential 𝒜 dA hz hdz hd,
      add_zero] at h2
  have he : pageCyclesOneClass 𝒜 dA n y =
      Submodule.Quotient.mk (gradeCycles.ofMem (grade 𝒜 (d + 1)) ∂ u hun hdu) :=
    (gradeHomology_mk_eq_mk_iff _ _ _ _).2 ⟨v, hvn, by
      simp only [gradeCycles.coe_ofMem]
      rw [← huv, add_sub_cancel_left]⟩
  exact he ▸ mk_mem_range_homologyMap 𝒜 dA _ (by simpa using hu.1.1)

include hz hdz hd hs in
private theorem mem_pageBoundaries_two_of_pageCyclesOneClass_mem_range {n : ℕ}
    (hn : n ≤ 2 * d + s) {y : pageCycles ∂ 𝒳 Φ 2 (-((1 : ℕ) : ℤ)) (-(n : ℤ))}
    (h : pageCyclesOneClass 𝒜 dA n y ∈ LinearMap.range (homologyMap 𝒜 dA d z n)) :
    y.1 ∈ pageBoundaries ∂ 𝒳 Φ 2 (-((1 : ℕ) : ℤ)) (-(n : ℤ)) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w, hw, hwx⟩ := (homologyMap_mk_eq_mk_iff 𝒜 dA d z n x _).1 hx
  rw [gradeCycles.coe_ofMem] at hwx
  have hy : y.1 = coeffEmbedding ((x : 𝒜 n) : A) + ∂ (-w) := by
    rw [map_neg, hwx]
    abel
  have hx0 : coeffEmbedding ((x : 𝒜 n) : A) ∈ coeffFiltration R A 0 :=
    monomial_mem_coeffFiltration R le_rfl _
  have hy1 := ((mem_pageCycles_two_one_iff 𝒜 dA).1 y.2).1
  have hxZ : coeffEmbedding ((x : 𝒜 n) : A) ∈
      pageCycles ∂ 𝒳 Φ 2 (-((1 : ℕ) : ℤ)) (-(n : ℤ)) :=
    (mem_pageCycles_two_one_iff 𝒜 dA).2 ⟨coeffFiltration_mono R zero_le_one hx0,
      (coeffEmbedding_mem_grade_iff 𝒜 (d + 1) n _).2 (gradeCycles.coe_mem x), by
        rw [evenPolynomialDifferential_inclusion, gradeCycles.differential_coe, map_zero]⟩
  rw [hy]
  refine add_mem (mem_pageBoundaries_of_mem_succ antitone_coeffFiltration_neg hxZ
      (by simpa using hx0))
    (mem_pageBoundaries_two_of_eq_differential 𝒜 dA hz hdz hd 1 hs (by lia) (neg_mem hw) ?_)
  rw [← sub_eq_iff_eq_add'.2 hy]
  simpa using sub_mem hy1 (coeffFiltration_mono R zero_le_one hx0)

/-- The kernel of $H_n(A\langle x\rangle)\to(0:_{H(A)}w)_{n-d-1}/wH_{n-2d-1}(A)$ is the image of
$H_n(A)$ for $d+1\le n\le2d+s$ ([Avr98, Remark 6.1.6]). -/
theorem ker_homologyLeadingClass {n : ℕ} (hn : n ≤ 2 * d + s) (hk : n = d + 1 + k) :
    LinearMap.ker (homologyLeadingClass 𝒜 dA hz hdz hd k hs hn hk) =
      LinearMap.range (homologyMap 𝒜 dA d z n) := by
  ext q
  obtain ⟨y, rfl⟩ := pageCyclesOneClass_surjective 𝒜 dA hz hdz hd hs hn q
  have := isDifferentialGradedAlgebra_evenPolynomialDifferential 𝒜 dA hz hdz hd
  rw [LinearMap.mem_ker, homologyLeadingClass_pageCyclesOneClass, leadingClassQuotient_eq_zero_iff]
  exact ⟨pageCyclesOneClass_mem_range_homologyMap 𝒜 dA hz hdz hd,
    mem_pageBoundaries_two_of_pageCyclesOneClass_mem_range 𝒜 dA hz hdz hd hs hn⟩

include hz hdz hd in
/-- The submodule $wH(A)$, for the class `w` of `z`, lies in the kernel of
$H(A)\to H(A\langle x\rangle)$. -/
theorem mulClassRange_le_ker_homologyMap (n : ℕ) :
    mulClassRange 𝒜 dA z n ≤ LinearMap.ker (homologyMap 𝒜 dA d z n) := by
  rcases lt_or_ge n d with hn | hn
  · exact (mulClassRange_eq_bot 𝒜 dA hz hn).le.trans bot_le
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine (mulClassRange_add 𝒜 dA hz hdz k).le.trans (le_trans ?_
      (range_homologyConnecting_eq_ker_homologyMap 𝒜 dA d z hz hdz hd k).le)
    rintro _ ⟨x, rfl⟩
    exact ⟨_, homologyConnecting_homologyMap 𝒜 dA d z hz hdz hd k x⟩

/-- The map $\iota_n$ from $H_n(A)/wH_{n-d}(A)$ to $H_n(A\langle x\rangle)$. -/
noncomputable def homologyQuotientMap (n : ℕ) :
    gradeHomology 𝒜 dA n ⧸ mulClassRange 𝒜 dA z n →ₗ[R] gradeHomology (grade 𝒜 (d + 1)) ∂ n :=
  (mulClassRange 𝒜 dA z n).liftQ (homologyMap 𝒜 dA d z n)
    (mulClassRange_le_ker_homologyMap 𝒜 dA hz hdz hd n)

/-- The image of $\iota_n\colon H_n(A)/wH_{n-d}(A)\to H_n(A\langle x\rangle)$ is that of
$H_n(A)\to H_n(A\langle x\rangle)$. -/
theorem range_homologyQuotientMap (n : ℕ) :
    LinearMap.range (homologyQuotientMap 𝒜 dA hz hdz hd n) =
      LinearMap.range (homologyMap 𝒜 dA d z n) :=
  Submodule.range_liftQ _ _ _

include hs in
/-- If $(0:_{H(A)}w)_m\subseteq wH_{m-d}(A)$ for all $m<s$, the map
$\iota_n\colon H_n(A)/wH_{n-d}(A)\to H_n(A\langle x\rangle)$ is injective for $n\le2d+s$. -/
theorem homologyQuotientMap_injective {n : ℕ} (hn : n ≤ 2 * d + s) :
    Function.Injective (homologyQuotientMap 𝒜 dA hz hdz hd n) :=
  LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _
    (ker_homologyMap_eq_mulClassRange 𝒜 dA hz hdz hd hs hn).le)

include hs in
/-- **Remark 6.1.6** ([Avr98]), the isomorphisms $\iota_n$ for $n\le d+s$.

Source statement: "The spectral sequence converges to $H(A\langle x\rangle)$, so for
$n \le s$ the inclusion $\iota : A \hookrightarrow A\langle X\rangle$ induces isomorphisms
$$\iota_n : \frac{H_n(A)}{w H_{n-d}(A)} \cong H_n(A\langle X\rangle) \quad\text{for}\quad
0 \le n \le d + s,$$ and short exact sequences
$$0 \to \frac{H_n(A)}{w H_{n-d}(A)} \xrightarrow{\iota_n} H_n(A\langle x\rangle) \to
\frac{(0 :_{H(A)} w)_{n-d-1}}{w H_{n-2d-1}(A)} \to 0 \quad\text{for}\quad
d + s + 1 \le n \le 2d + s$$"

This is the first statement.  The number `s` is any one with $(0:_{H(A)}w)_m\subseteq wH_{m-d}(A)$
for all $m<s$, for example the infimum in the source, or any number if the infimum is infinite. -/
@[paper Avr98 "6.1.6" "(isomorphisms)"]
theorem homologyQuotientMap_bijective {n : ℕ} (hn : n ≤ d + s) :
    Function.Bijective (homologyQuotientMap 𝒜 dA hz hdz hd n) := by
  refine ⟨homologyQuotientMap_injective 𝒜 dA hz hdz hd hs (by lia), LinearMap.range_eq_top.1 ?_⟩
  rw [range_homologyQuotientMap, LinearMap.range_eq_top]
  exact homologyMap_surjective_of_le_add 𝒜 dA hz hdz hd hs hn

/-- **Remark 6.1.6** ([Avr98]), the short exact sequences: for $n=d+1+k\le2d+s$, the map $\iota_n$
is injective, its image is the kernel of `homologyLeadingClass`, and the latter is surjective.

Source statement: "The spectral sequence converges to $H(A\langle x\rangle)$, so for
$n \le s$ the inclusion $\iota : A \hookrightarrow A\langle X\rangle$ induces isomorphisms
$$\iota_n : \frac{H_n(A)}{w H_{n-d}(A)} \cong H_n(A\langle X\rangle) \quad\text{for}\quad
0 \le n \le d + s,$$ and short exact sequences
$$0 \to \frac{H_n(A)}{w H_{n-d}(A)} \xrightarrow{\iota_n} H_n(A\langle x\rangle) \to
\frac{(0 :_{H(A)} w)_{n-d-1}}{w H_{n-2d-1}(A)} \to 0 \quad\text{for}\quad
d + s + 1 \le n \le 2d + s$$"

This is the second statement; it holds also for $d+1\le n\le d+s$.  The number `s` is any one with
$(0:_{H(A)}w)_m\subseteq wH_{m-d}(A)$ for all $m<s$, for example the infimum in the source, or any
number if the infimum is infinite. -/
@[paper Avr98 "6.1.6" "(short exact sequences)"]
theorem homologyQuotientMap_exact {n : ℕ} (hn : n ≤ 2 * d + s) (hk : n = d + 1 + k) :
    Function.Injective (homologyQuotientMap 𝒜 dA hz hdz hd n) ∧
      Function.Exact (homologyQuotientMap 𝒜 dA hz hdz hd n)
        (homologyLeadingClass 𝒜 dA hz hdz hd k hs hn hk) ∧
      Function.Surjective (homologyLeadingClass 𝒜 dA hz hdz hd k hs hn hk) := by
  refine ⟨homologyQuotientMap_injective 𝒜 dA hz hdz hd hs hn, LinearMap.exact_iff.2 ?_,
    homologyLeadingClass_surjective 𝒜 dA hz hdz hd k hs hn hk⟩
  rw [range_homologyQuotientMap, ker_homologyLeadingClass]

end EvenVariableAlgebra

end DividedPowers.TateResolution
