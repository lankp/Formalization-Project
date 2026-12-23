/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.OddVariableSequence
import FourierMukai.Tags.Attribute
import StacksFrontier.RingTheory.DividedPowers.TateResolution.EvenVariableFiltration

/-!
# The homology sequence of a divided power variable

Let $A$ be a strictly graded-commutative differential graded algebra, $z$ a cycle of odd degree
$d$ with class $w$, and $A\langle x\rangle$ the algebra obtained by adjoining a divided power
variable $x$ of degree $d + 1$ with $\partial x = z$.  The map
$\vartheta\bigl(\sum a_i x^{(i)}\bigr) = \sum a_i x^{(i-1)}$ commutes with the differentials and
there is an exact sequence
$$\dots \to H_{n+d+1}(A\langle x\rangle) \xrightarrow{\vartheta} H_n(A\langle x\rangle)
  \xrightarrow{\eth} H_{d+n}(A) \to H_{d+n}(A\langle x\rangle) \xrightarrow{\vartheta}
  H_{n-1}(A\langle x\rangle) \to \dots$$
whose connecting map $\eth$ restricts on the image of $H_n(A)$ to multiplication by $w$.

## Main definitions

* `DividedPowers.TateResolution.EvenVariableAlgebra.lower`: the map $\vartheta$.
* `DividedPowers.TateResolution.EvenVariableAlgebra.raise`: the map
  $\sum a_i x^{(i)} \mapsto \sum a_i x^{(i+1)}$.
* `DividedPowers.TateResolution.EvenVariableAlgebra.homologyMap`,
  `DividedPowers.TateResolution.EvenVariableAlgebra.homologyShift`,
  `DividedPowers.TateResolution.EvenVariableAlgebra.homologyConnecting`: the three maps of the
  sequence.

## Main results

In the namespace `DividedPowers.TateResolution.EvenVariableAlgebra`:

* `range_homologyMap_eq_ker_homologyShift`, `range_homologyShift_eq_ker_homologyConnecting`,
  `range_homologyConnecting_eq_ker_homologyMap`: the sequence is exact.
* `homologyConnecting_homologyMap`: the connecting map on the image of $H_n(A)$.
* `homologyMap_injective_of_lt`, `homologyMap_surjective_of_le`: the map induced by the
  inclusion is injective in the degrees below `d` and surjective in the degrees up to `d`.
* `homologyMap_surjective_of_ker_gradeHomologyMulLeft_le_range`,
  `ker_homologyMap_eq_range_gradeHomologyMulLeft`: if $w$ is regular on $H(A)$, then
  $H(A) \to H(A\langle x\rangle)$ is surjective with kernel $w H(A)$.

## Implementation notes

The differential of $A\langle x\rangle$ is the one of [Avr98, Construction 6.1.1], AxiomMath's
`evenPolynomialDifferential` (Stacks, Tag 09PM).  The Leibniz rule and the value on $x$ do not
determine a differential on $A\langle x\rangle$, because of the divided powers $x^{(i)}$; so,
unlike for an exterior variable, the differential is named.

The sequence is the homology sequence (`GradeHomologySequence`) of the short exact sequence of
chain maps $0 \to A \to A\langle x\rangle \xrightarrow{\vartheta} A\langle x\rangle \to 0$,
`EvenVariableAlgebra.isShortExactPair`, with the third term shifted by $d + 1$ (`shiftGrade`).

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 6.1.6 and Proposition 6.1.7.

## Tags

Tate resolution, divided power variable, homology exact sequence
-/

namespace DividedPowers.TateResolution

/-- A homogeneous element of odd degree of a strictly graded-commutative algebra has square
zero. -/
theorem IsStrictlyGradedComm.mul_self_eq_zero_of_odd {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {𝒜 : ℕ → Submodule R A} [IsStrictlyGradedComm 𝒜] {z : A} {d : ℕ}
    (hz : z ∈ 𝒜 d) (hd : Odd d) : z * z = 0 := by
  obtain ⟨k, rfl⟩ := hd
  simpa [sq] using IsStrictlyGradedComm.odd_sq_zero (𝒜 := 𝒜) hz

/-! ### Lowering and raising the divided powers of the variable -/

namespace EvenVariableAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The map $\sum a_i x^{(i)} \mapsto \sum a_i x^{(i-1)}$ of [Avr98, Remark 6.1.6]. -/
noncomputable def lower : EvenVariableAlgebra A →ₗ[R] EvenVariableAlgebra A where
  toFun x := ⟨x.coeff.comapDomain (· + 1) (add_left_injective 1).injOn⟩
  map_add' x y := by
    ext i
    simp [Finsupp.comapDomain_apply]
  map_smul' r x := by
    ext i
    simp [Finsupp.comapDomain_apply]

@[simp]
theorem coeff_lower (x : EvenVariableAlgebra A) (i : ℕ) :
    (lower (R := R) x).coeff i = x.coeff (i + 1) :=
  rfl

/-- The map $\sum a_i x^{(i)} \mapsto \sum a_i x^{(i+1)}$. -/
noncomputable def raise : EvenVariableAlgebra A →ₗ[R] EvenVariableAlgebra A where
  toFun x := ⟨x.coeff.mapDomain (· + 1)⟩
  map_add' x y := by
    ext i
    simp [Finsupp.mapDomain_add]
  map_smul' r x := by
    ext i
    simp [Finsupp.mapDomain_smul]

@[simp]
theorem coeff_raise_succ (x : EvenVariableAlgebra A) (i : ℕ) :
    (raise (R := R) x).coeff (i + 1) = x.coeff i :=
  Finsupp.mapDomain_apply_of_injective (add_left_injective 1) _ _

@[simp]
theorem coeff_raise_zero (x : EvenVariableAlgebra A) : (raise (R := R) x).coeff 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

@[simp]
theorem lower_raise (x : EvenVariableAlgebra A) : lower (R := R) (raise (R := R) x) = x := by
  ext i
  simp

theorem lower_coeffEmbedding (a : A) : lower (R := R) (coeffEmbedding a) = 0 := by
  ext i
  simp [coeffEmbedding]

variable (𝒜 : ℕ → Submodule R A)

theorem lower_mem_grade {K n : ℕ} {x : EvenVariableAlgebra A} (hx : x ∈ grade 𝒜 K (n + K)) :
    lower (R := R) x ∈ grade 𝒜 K n := by
  intro i
  have h := hx (i + 1)
  rw [Nat.succ_mul] at h
  rw [coeff_lower]
  generalize i * K = t at h ⊢
  by_cases ht : t ≤ n
  · rw [ite_eq_left (by lia : t + K ≤ n + K), show n + K - (t + K) = n - t by lia] at h
    rwa [ite_eq_left ht]
  · rw [ite_eq_right (by lia : ¬ t + K ≤ n + K)] at h
    rwa [ite_eq_right ht]

theorem raise_mem_grade {K n : ℕ} {x : EvenVariableAlgebra A} (hx : x ∈ grade 𝒜 K n) :
    raise (R := R) x ∈ grade 𝒜 K (n + K) := by
  intro i
  cases i with
  | zero => simp
  | succ i =>
    have h := hx i
    rw [coeff_raise_succ, Nat.succ_mul]
    generalize i * K = t at h ⊢
    by_cases ht : t ≤ n
    · rw [ite_eq_left ht] at h
      rwa [ite_eq_left (by lia : t + K ≤ n + K), show n + K - (t + K) = n - t by lia]
    · rw [ite_eq_right ht] at h
      rwa [ite_eq_right (by lia : ¬ t + K ≤ n + K)]

/-- The map $\sum a_i x^{(i)} \mapsto \sum a_i x^{(i-1)}$ lowers the degrees by that of `x`, and is
zero on the elements of smaller degree. -/
theorem lower_mem_shiftGrade {K n : ℕ} {x : EvenVariableAlgebra A} (hx : x ∈ grade 𝒜 (K + 1) n) :
    lower (R := R) x ∈ shiftGrade (grade 𝒜 (K + 1)) (K + 1) n := by
  by_cases hn : K + 1 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [shiftGrade_add]
    exact lower_mem_grade 𝒜 hx
  · rw [shiftGrade_of_lt _ _ (by lia), Submodule.mem_bot]
    ext i
    have h := hx (i + 1)
    have := Nat.le_mul_of_pos_left (K + 1) i.succ_pos
    rwa [ite_eq_right (by lia : ¬ (i + 1) * (K + 1) ≤ n), Submodule.mem_bot] at h

/-- The map $\sum a_i x^{(i)} \mapsto \sum a_i x^{(i+1)}$ raises the degrees by that of `x`. -/
theorem raise_mem_grade_of_mem_shiftGrade {K n : ℕ} {x : EvenVariableAlgebra A}
    (hx : x ∈ shiftGrade (grade 𝒜 K) K n) : raise (R := R) x ∈ grade 𝒜 K n := by
  by_cases hn : K ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [shiftGrade_add] at hx
    exact raise_mem_grade 𝒜 hx
  · rw [shiftGrade_of_lt _ _ (by lia), Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _

section Differential

variable [GradedAlgebra 𝒜] (dA : A →ₗ[R] A) (z : A)

/-- The map $\sum a_i x^{(i)} \mapsto \sum a_i x^{(i-1)}$ commutes with the differential of
$A\langle x\rangle$. -/
theorem lower_evenPolynomialDifferential (x : EvenVariableAlgebra A) :
    lower (R := R) (evenPolynomialDifferential 𝒜 dA z x) =
      evenPolynomialDifferential 𝒜 dA z (lower (R := R) x) := by
  ext i
  simp [evenPolynomialDifferential_coeff]

/-- The boundary of $\sum a_i x^{(i+1)}$ is $\sum (\partial a)_i x^{(i+1)} \pm a_0 z$. -/
theorem evenPolynomialDifferential_raise (x : EvenVariableAlgebra A) :
    evenPolynomialDifferential 𝒜 dA z (raise (R := R) x) =
      raise (R := R) (evenPolynomialDifferential 𝒜 dA z x) +
        coeffEmbedding (signRingHom 𝒜 1 (x.coeff 0) * z) := by
  ext i
  cases i <;> simp [evenPolynomialDifferential_coeff, coeffEmbedding]

end Differential

/-! ### The maps of the sequence -/

variable [GradedAlgebra 𝒜] (dA : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 dA] (d : ℕ) (z : A)

/-- $H_n(A) \to H_n(A\langle x\rangle)$, induced by the inclusion. -/
noncomputable def homologyMap (n : ℕ) :
    gradeHomology 𝒜 dA n →ₗ[R]
      gradeHomology (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z) n :=
  gradeHomologyMap 𝒜 dA (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z)
    (coeffAlgHom (R := R)).toLinearMap n n
    (fun x hx _ ↦ show (coeffAlgHom (R := R)).toLinearMap x ∈ grade 𝒜 (d + 1) n from
      (coeffEmbedding_mem_grade_iff 𝒜 (d + 1) n x).mpr hx)
    (fun x _ hdx ↦
      show evenPolynomialDifferential 𝒜 dA z ((coeffAlgHom (R := R)).toLinearMap x) = 0 from
        (evenPolynomialDifferential_inclusion 𝒜 dA z x).trans (by rw [hdx, map_zero]))
    (fun y hy ↦ ⟨coeffEmbedding y, (coeffEmbedding_mem_grade_iff 𝒜 (d + 1) (n + 1) y).mpr hy,
      show evenPolynomialDifferential 𝒜 dA z (coeffEmbedding y) =
          (coeffAlgHom (R := R)).toLinearMap (dA y) from
        evenPolynomialDifferential_inclusion 𝒜 dA z y⟩)

/-- $H_{n+d+1}(A\langle x\rangle) \to H_n(A\langle x\rangle)$, induced by
$\sum a_i x^{(i)} \mapsto \sum a_i x^{(i-1)}$. -/
noncomputable def homologyShift (n : ℕ) :
    gradeHomology (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z) (n + (d + 1)) →ₗ[R]
      gradeHomology (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z) n :=
  gradeHomologyMap (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z) (grade 𝒜 (d + 1))
    (evenPolynomialDifferential 𝒜 dA z) (lower (R := R)) (n + (d + 1)) n
    (fun _ hx _ ↦ lower_mem_grade 𝒜 hx)
    (fun x _ hdx ↦ by
      rw [← lower_evenPolynomialDifferential, hdx, map_zero])
    (fun y hy ↦ ⟨lower (R := R) y, lower_mem_grade 𝒜
      (by rwa [show n + 1 + (d + 1) = n + (d + 1) + 1 by lia]), by
      rw [lower_evenPolynomialDifferential]⟩)

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- The map induced by the inclusion sends the class of a cycle `x` of `A` to the class of `x`
in $A\langle x\rangle$. -/
theorem homologyMap_mk (n : ℕ) (x : gradeCycles 𝒜 dA n)
    (y : gradeCycles (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z) n)
    (hy : ((y : grade 𝒜 (d + 1) n) : EvenVariableAlgebra A) = coeffEmbedding ((x : 𝒜 n) : A)) :
    homologyMap 𝒜 dA d z n (Submodule.Quotient.mk x) = Submodule.Quotient.mk y :=
  gradeHomologyMap_mk_eq _ _ _ _ _ _ _ _ _ _ x y hy

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- The map induced by the inclusion sends the class of a cycle `x` of `A` to the class of a
cycle `y` of $A\langle x\rangle$ if and only if `x - y` is a boundary of $A\langle x\rangle$. -/
theorem homologyMap_mk_eq_mk_iff (n : ℕ) (x : gradeCycles 𝒜 dA n)
    (y : gradeCycles (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z) n) :
    homologyMap 𝒜 dA d z n (Submodule.Quotient.mk x) = Submodule.Quotient.mk y ↔
      ∃ w ∈ grade 𝒜 (d + 1) (n + 1), evenPolynomialDifferential 𝒜 dA z w =
        coeffEmbedding ((x : 𝒜 n) : A) - ((y : grade 𝒜 (d + 1) n) : EvenVariableAlgebra A) := by
  rw [homologyMap, gradeHomologyMap_mk, gradeHomology_mk_eq_mk_iff,
    coe_gradeCyclesMapOfLinearMap]
  rfl

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- The map induced by the inclusion kills the class of a cycle `x` of `A` if and only if `x` is
a boundary of $A\langle x\rangle$. -/
theorem homologyMap_mk_eq_zero_iff (n : ℕ) (x : gradeCycles 𝒜 dA n) :
    homologyMap 𝒜 dA d z n (Submodule.Quotient.mk x) = 0 ↔
      ∃ w ∈ grade 𝒜 (d + 1) (n + 1), evenPolynomialDifferential 𝒜 dA z w =
        coeffEmbedding ((x : 𝒜 n) : A) := by
  rw [homologyMap, gradeHomologyMap_mk, gradeHomology_mk_eq_zero_iff,
    coe_gradeCyclesMapOfLinearMap]
  rfl

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- The map induced by $\sum a_i x^{(i)} \mapsto \sum a_i x^{(i-1)}$ sends the class of a cycle
`w` to the class of the image of `w`. -/
theorem homologyShift_mk (n : ℕ)
    (w : gradeCycles (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z) (n + (d + 1)))
    (y : gradeCycles (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z) n)
    (hy : ((y : grade 𝒜 (d + 1) n) : EvenVariableAlgebra A) = lower (R := R)
      ((w : grade 𝒜 (d + 1) (n + (d + 1))) : EvenVariableAlgebra A)) :
    homologyShift 𝒜 dA d z n (Submodule.Quotient.mk w) = Submodule.Quotient.mk y :=
  gradeHomologyMap_mk_eq _ _ _ _ _ _ _ _ _ _ w y hy

variable [IsStrictlyGradedComm 𝒜] (hz : z ∈ 𝒜 d) (hdz : dA z = 0) (hd : Odd d)

omit [IsStrictlyGradedComm 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- The differential of $A\langle x\rangle$ in coefficients, for a coefficient of known degree. -/
theorem coeff_differential (x : EvenVariableAlgebra A) (i : ℕ) {m : ℕ}
    (hm : x.coeff (i + 1) ∈ 𝒜 m) :
    ((evenPolynomialDifferential 𝒜 dA z) x).coeff i =
      dA (x.coeff i) + (-1 : R) ^ m • (x.coeff (i + 1) * z) := by
  rw [evenPolynomialDifferential_coeff, signRingHom_of_mem 𝒜 1 m hm, one_mul,
    smul_mul_assoc]

include hz hdz hd in
/-- $H_n(A\langle x\rangle) \to H_{d+n}(A)$, the connecting map of [Avr98, Remark 6.1.6]: the class
of a cycle $\sum a_i x^{(i)}$ goes to the class of $(-1)^n a_0 z$. -/
noncomputable def homologyConnecting (n : ℕ) :
    gradeHomology (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z) n →ₗ[R]
      gradeHomology 𝒜 dA (d + n) :=
  gradeHomologyMap (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z) 𝒜 dA
    ((-1 : R) ^ n • (LinearMap.mulRight R z).comp (coeffLinearMap R A 0)) n (d + n)
    (fun w hw _ ↦ by
      have hw0 : w.coeff 0 ∈ 𝒜 n := by simpa using hw 0
      exact Submodule.smul_mem _ _ (by simpa [add_comm] using SetLike.mul_mem_graded hw0 hz))
    (fun w hw hdw ↦ by
      have hw0 : w.coeff 0 ∈ 𝒜 n := by simpa using hw 0
      have h0 := congrArg (fun t : EvenVariableAlgebra A ↦ t.coeff 0) hdw
      simp only [evenPolynomialDifferential_coeff, coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply] at h0
      simp only [LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
        coeffLinearMap_apply, LinearMap.mulRight_apply, map_smul,
        IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (d := dA) hw0 hz, hdz, mul_zero,
        smul_zero, add_zero]
      rw [eq_neg_of_add_eq_zero_left h0, neg_mul, mul_assoc,
        IsStrictlyGradedComm.mul_self_eq_zero_of_odd hz hd, mul_zero, neg_zero, smul_zero])
    (fun y hy ↦ by
      have hy0 : y.coeff 0 ∈ 𝒜 (n + 1) := by simpa using hy 0
      refine ⟨(-1 : R) ^ n • (y.coeff 0 * z), Submodule.smul_mem _ _ (by
        have := SetLike.mul_mem_graded hy0 hz
        rwa [show n + 1 + d = d + n + 1 by lia] at this), ?_⟩
      simp only [LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
        coeffLinearMap_apply, LinearMap.mulRight_apply, map_smul,
        IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (d := dA) hy0 hz, hdz, mul_zero,
        smul_zero, add_zero, evenPolynomialDifferential_coeff, add_mul]
      rw [mul_assoc, IsStrictlyGradedComm.mul_self_eq_zero_of_odd hz hd, mul_zero, add_zero])

/-- The connecting map sends the class of a cycle $\sum a_i x^{(i)}$ of degree `n` to the class
of $(-1)^n a_0 z$. -/
theorem homologyConnecting_mk (n : ℕ)
    (w : gradeCycles (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z) n)
    (y : gradeCycles 𝒜 dA (d + n))
    (hy : ((y : 𝒜 (d + n)) : A) = (-1 : R) ^ n •
      (((w : grade 𝒜 (d + 1) n) : EvenVariableAlgebra A).coeff 0 * z)) :
    homologyConnecting 𝒜 dA d z hz hdz hd n (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk y :=
  gradeHomologyMap_mk_eq _ _ _ _ _ _ _ _ _ _ w y hy

/-! ### The short exact sequence -/

include hz hdz hd in
/-- **The exact sequence of chain maps** ([Avr98, Remark 6.1.6])
$0 \to A \to A\langle x\rangle \xrightarrow{\vartheta} A\langle x\rangle \to 0$,
$\vartheta(\sum a_i x^{(i)}) = \sum a_i x^{(i-1)}$, of degree $-d-1$: the pieces of the third term
are those of $A\langle x\rangle$ shifted by `d + 1`. -/
theorem isShortExactPair :
    IsShortExactPair 𝒜 dA (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z)
      (shiftGrade (grade 𝒜 (d + 1)) (d + 1)) (evenPolynomialDifferential 𝒜 dA z)
      (coeffAlgHom (R := R)).toLinearMap (lower (R := R)) := by
  have : Fact (Even (d + 1)) := ⟨hd.add_one⟩
  have := evenPolynomialDifferential_isDGA 𝒜 dA (d + 1) d.succ_pos z (by simpa using hz) hdz
  have hD := IsDifferentialGradedAlgebra.isGradeDifferential (grade 𝒜 (d + 1))
    (evenPolynomialDifferential 𝒜 dA z)
  refine ⟨IsDifferentialGradedAlgebra.isGradeDifferential 𝒜 dA, hD, hD.shiftGrade (d + 1),
    ⟨fun n x hx ↦ (coeffEmbedding_mem_grade_iff 𝒜 (d + 1) n x).mpr hx,
      fun _ x _ ↦ evenPolynomialDifferential_inclusion 𝒜 dA z x⟩,
    ⟨fun n y hy ↦ lower_mem_shiftGrade 𝒜 hy,
      fun _ y _ ↦ (lower_evenPolynomialDifferential 𝒜 dA z y).symm⟩,
    fun _ x _ h ↦ coeffEmbedding_injective (h.trans (map_zero _).symm),
    fun n y hy ↦ ⟨fun h ↦ ⟨y.coeff 0, by simpa using hy 0, ?_⟩, ?_⟩,
    fun n c hc ↦ ⟨raise (R := R) c, raise_mem_grade_of_mem_shiftGrade 𝒜 hc, lower_raise c⟩⟩
  · ext i
    cases i with
    | zero => simp [coeffAlgHom, coeffEmbedding]
    | succ i =>
      have := congrArg (fun t : EvenVariableAlgebra A ↦ t.coeff i) h
      simpa [coeffAlgHom, coeffEmbedding, coeff_lower] using this.symm
  · rintro ⟨x, -, rfl⟩
    exact lower_coeffEmbedding x

/-- The map $H(\vartheta)$ of the homology sequence is `homologyShift`. -/
theorem range_shiftGradeHomologyEquiv_comp_homologyMap {m n : ℕ} (hm : m = n + (d + 1)) :
    LinearMap.range ((shiftGradeHomologyEquiv (grade 𝒜 (d + 1))
        (evenPolynomialDifferential 𝒜 dA z) (d + 1) hm).toLinearMap ∘ₗ
        (isShortExactPair 𝒜 dA d z hz hdz hd).chainMap_right.homologyMap m) =
      LinearMap.range (homologyShift 𝒜 dA d z n) := by
  subst hm
  exact congrArg LinearMap.range (LinearMap.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun _ ↦ rfl)

/-- The connecting map of the homology sequence is `homologyConnecting`: a cycle
$\sum a_i x^{(i)}$ of degree `n` is lifted to $\sum a_i x^{(i+1)}$, with boundary $(-1)^n a_0 z$. -/
theorem connecting_eq_homologyConnecting (n : ℕ)
    (q : gradeHomology (shiftGrade (grade 𝒜 (d + 1)) (d + 1))
      (evenPolynomialDifferential 𝒜 dA z) (d + n + 1)) :
    (isShortExactPair 𝒜 dA d z hz hdz hd).connecting (d + n) q =
      homologyConnecting 𝒜 dA d z hz hdz hd n (shiftGradeHomologyEquiv (grade 𝒜 (d + 1))
        (evenPolynomialDifferential 𝒜 dA z) (d + 1) (by lia) q) := by
  refine Submodule.Quotient.induction_on _ q fun w ↦ ?_
  set w' : EvenVariableAlgebra A :=
    ((w : shiftGrade (grade 𝒜 (d + 1)) (d + 1) (d + n + 1)) : EvenVariableAlgebra A)
  have hw : w' ∈ grade 𝒜 (d + 1) n := (mem_shiftGrade_iff_of_eq_add (by lia)).mp
    (w : shiftGrade (grade 𝒜 (d + 1)) (d + 1) (d + n + 1)).2
  have hdw : evenPolynomialDifferential 𝒜 dA z w' = 0 := w.2
  have hw0 : w'.coeff 0 ∈ 𝒜 n := by simpa using hw 0
  rw [shiftGradeHomologyEquiv_mk _ w (gradeCycles.ofMem (grade 𝒜 (d + 1)) _ w' hw hdw) rfl,
    homologyConnecting, gradeHomologyMap_mk]
  refine (isShortExactPair 𝒜 dA d z hz hdz hd).connecting_mk w (raise (R := R) w')
    (raise_mem_grade_of_mem_shiftGrade 𝒜
      (w : shiftGrade (grade 𝒜 (d + 1)) (d + 1) (d + n + 1)).2) (lower_raise w') _ ?_
  rw [evenPolynomialDifferential_raise, hdw, map_zero, zero_add,
    signRingHom_of_mem 𝒜 1 n hw0, one_mul, smul_mul_assoc]
  rfl

/-! ### Exactness -/

include hz hdz hd in
/-- **Remark 6.1.6** ([Avr98]), exactness at $H_{n+d+1}(A\langle x\rangle)$: the image of the map
induced by the inclusion is the kernel of the map induced by
$\sum a_i x^{(i)} \mapsto \sum a_i x^{(i-1)}$.

Source statement: "When $d > 0$ is odd, there is an exact sequence of chain maps
$0 \to A \xrightarrow{\iota} A\langle x\rangle \xrightarrow{\vartheta} A\langle x\rangle \to 0$
where $\vartheta\bigl(\sum_i a_i x^{(i)}\bigr) = \sum_i a_i x^{(i-1)}$ of degree $-d-1$, and the
homology exact sequence is
$$\dots \to H_{n-d}(A\langle x\rangle) \xrightarrow{\eth_{n+1}} H_n(A)
  \xrightarrow{H_n(\iota)} H_n(A\langle x\rangle) \xrightarrow{H_n(\vartheta)}
  H_{n-d-1}(A\langle x\rangle) \to \dots$$"

This is the exactness at $H_m(A\langle x\rangle)$, between $H_m(\iota)$ and $H_m(\vartheta)$, for
$m = n + d + 1$; for $m \le d$ it is the surjectivity `homologyMap_surjective_of_le`. -/
@[paper Avr98 "6.1.6" "(exactness at H_n(A⟨x⟩))"]
theorem range_homologyMap_eq_ker_homologyShift (n : ℕ) :
    LinearMap.range (homologyMap 𝒜 dA d z (n + (d + 1))) =
      LinearMap.ker (homologyShift 𝒜 dA d z n) := by
  have h := isShortExactPair 𝒜 dA d z hz hdz hd
  refine (h.exact_homologyMap (n + (d + 1))).linearMap_ker_eq.symm.trans ?_
  ext q
  exact (LinearEquiv.map_eq_zero_iff (shiftGradeHomologyEquiv (grade 𝒜 (d + 1))
    (evenPolynomialDifferential 𝒜 dA z) (d + 1) rfl)).symm.trans
      (Submodule.Quotient.induction_on _ q fun _ ↦ Iff.rfl)

/-- **Remark 6.1.6** ([Avr98]), exactness at $H_n(A\langle x\rangle)$: the image of the map induced
by $\sum a_i x^{(i)} \mapsto \sum a_i x^{(i-1)}$ is the kernel of the connecting map.

Source statement: "When $d > 0$ is odd, there is an exact sequence of chain maps
$0 \to A \xrightarrow{\iota} A\langle x\rangle \xrightarrow{\vartheta} A\langle x\rangle \to 0$
where $\vartheta\bigl(\sum_i a_i x^{(i)}\bigr) = \sum_i a_i x^{(i-1)}$ of degree $-d-1$, and the
homology exact sequence is
$$\dots \to H_{n-d}(A\langle x\rangle) \xrightarrow{\eth_{n+1}} H_n(A)
  \xrightarrow{H_n(\iota)} H_n(A\langle x\rangle) \xrightarrow{H_n(\vartheta)}
  H_{n-d-1}(A\langle x\rangle) \to \dots$$"

This is the exactness at the term $H_{n-d-1}(A\langle x\rangle)$, between $H_n(\vartheta)$ and the
connecting map, with $n$ in place of $n - d - 1$. -/
@[paper Avr98 "6.1.6" "(exactness at H_{n-d-1}(A⟨x⟩))"]
theorem range_homologyShift_eq_ker_homologyConnecting (n : ℕ) :
    LinearMap.range (homologyShift 𝒜 dA d z n) =
      LinearMap.ker (homologyConnecting 𝒜 dA d z hz hdz hd n) := by
  have h := isShortExactPair 𝒜 dA d z hz hdz hd
  have hm : d + n + 1 = n + (d + 1) := by lia
  let e := shiftGradeHomologyEquiv (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z) (d + 1) hm
  rw [← range_shiftGradeHomologyEquiv_comp_homologyMap 𝒜 dA d z hz hdz hd hm, LinearMap.range_comp]
  ext b
  obtain ⟨q, rfl⟩ := e.surjective b
  rw [LinearMap.mem_ker, ← connecting_eq_homologyConnecting 𝒜 dA d z hz hdz hd n q,
    h.exact_homologyMap_connecting (d + n) q]
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  rfl

/-- **Remark 6.1.6** ([Avr98]), exactness at $H_{d+n}(A)$: the image of the connecting map is the
kernel of the map induced by the inclusion.

Source statement: "When $d > 0$ is odd, there is an exact sequence of chain maps
$0 \to A \xrightarrow{\iota} A\langle x\rangle \xrightarrow{\vartheta} A\langle x\rangle \to 0$
where $\vartheta\bigl(\sum_i a_i x^{(i)}\bigr) = \sum_i a_i x^{(i-1)}$ of degree $-d-1$, and the
homology exact sequence is
$$\dots \to H_{n-d}(A\langle x\rangle) \xrightarrow{\eth_{n+1}} H_n(A)
  \xrightarrow{H_n(\iota)} H_n(A\langle x\rangle) \xrightarrow{H_n(\vartheta)}
  H_{n-d-1}(A\langle x\rangle) \to \dots$$"

This is the exactness at $H_m(A)$ for $m = d + n$; for $m < d$ it is the injectivity
`homologyMap_injective_of_lt`. -/
@[paper Avr98 "6.1.6" "(exactness at H_n(A))"]
theorem range_homologyConnecting_eq_ker_homologyMap (n : ℕ) :
    LinearMap.range (homologyConnecting 𝒜 dA d z hz hdz hd n) =
      LinearMap.ker (homologyMap 𝒜 dA d z (d + n)) := by
  have h := isShortExactPair 𝒜 dA d z hz hdz hd
  change _ = LinearMap.ker (h.chainMap_left.homologyMap (d + n))
  rw [(h.exact_connecting_homologyMap (d + n)).linearMap_ker_eq,
    ← LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range (shiftGradeHomologyEquiv
      (grade 𝒜 (d + 1)) (evenPolynomialDifferential 𝒜 dA z) (d + 1)
      (by lia : d + n + 1 = n + (d + 1))))]
  exact congrArg LinearMap.range (LinearMap.ext fun q ↦
    (connecting_eq_homologyConnecting 𝒜 dA d z hz hdz hd n q).symm)

/-- On a class coming from `A`, the connecting map is multiplication by the class of `z`
([Avr98, Remark 6.1.6]). -/
theorem homologyConnecting_homologyMap (n : ℕ) (q : gradeHomology 𝒜 dA n) :
    homologyConnecting 𝒜 dA d z hz hdz hd n (homologyMap 𝒜 dA d z n q) =
      gradeHomologyMulLeft 𝒜 dA z hz hdz n q := by
  refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
  have hx : ((x : 𝒜 n) : A) ∈ 𝒜 n := (x : 𝒜 n).property
  have hsign : (-1 : R) ^ (d * n) = (-1 : R) ^ n := by rw [pow_mul, hd.neg_one_pow]
  rw [homologyConnecting, homologyMap, gradeHomologyMulLeft, gradeHomologyMap_mk,
    gradeHomologyMap_mk, gradeHomologyMap_mk]
  congr 1
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_gradeCyclesMapOfLinearMap, coe_gradeCyclesMapOfLinearMap, coe_gradeCyclesMapOfLinearMap,
    LinearMap.mulLeft_apply, IsStrictlyGradedComm.graded_comm (𝒜 := 𝒜) hz hx, hsign]
  simp [coeffAlgHom, coeffEmbedding]

include hz hdz hd in
/-- The map induced by the inclusion is injective in the degrees below `d`
([Avr98, Remark 6.1.6]). -/
theorem homologyMap_injective_of_lt {n : ℕ} (hn : n < d) :
    Function.Injective (homologyMap 𝒜 dA d z n) := by
  have h := isShortExactPair 𝒜 dA d z hz hdz hd
  have := subsingleton_gradeHomology_shiftGrade (grade 𝒜 (d + 1))
    (evenPolynomialDifferential 𝒜 dA z) (d + 1) (n := n + 1) (by lia)
  refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_
  obtain ⟨p, rfl⟩ := (h.exact_connecting_homologyMap n q).mp hq
  rw [Subsingleton.elim p 0, map_zero]

include hz hdz hd in
/-- The map induced by the inclusion is surjective in the degrees up to `d`
([Avr98, Remark 6.1.6]). -/
theorem homologyMap_surjective_of_le {n : ℕ} (hn : n ≤ d) :
    Function.Surjective (homologyMap 𝒜 dA d z n) := by
  have h := isShortExactPair 𝒜 dA d z hz hdz hd
  have := subsingleton_gradeHomology_shiftGrade (grade 𝒜 (d + 1))
    (evenPolynomialDifferential 𝒜 dA z) (d + 1) (n := n) (by lia)
  exact fun q ↦ (h.exact_homologyMap n q).mp (Subsingleton.elim _ _)

include hd in
/-- If the class $w$ of $z$ is regular on $H(A)$, that is, multiplication by $w$ is injective on
$H_n(A)$ for $n < d$ and every class of $H_{d+n}(A)$ killed by $w$ is $w$ times a class of
$H_n(A)$, then $H(A) \to H(A\langle x\rangle)$ is surjective (used for
[Avr98, Proposition 6.1.7]). -/
theorem homologyMap_surjective_of_ker_gradeHomologyMulLeft_le_range
    (hw₀ : ∀ n < d, Function.Injective (gradeHomologyMulLeft 𝒜 dA z hz hdz n))
    (hw : ∀ n : ℕ, LinearMap.ker (gradeHomologyMulLeft 𝒜 dA z hz hdz (d + n)) ≤
      LinearMap.range (gradeHomologyMulLeft 𝒜 dA z hz hdz n)) (n : ℕ) :
    Function.Surjective (homologyMap 𝒜 dA d z n) := by
  induction n using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hN : N ≤ d
    · exact homologyMap_surjective_of_le 𝒜 dA d z hz hdz hd hN
    · obtain ⟨m, rfl⟩ : ∃ m, N = m + (d + 1) := ⟨N - (d + 1), by lia⟩
      intro e
      obtain ⟨a, ha⟩ := ih m (by lia) (homologyShift 𝒜 dA d z m e)
      have hwa : gradeHomologyMulLeft 𝒜 dA z hz hdz m a = 0 := by
        rw [← homologyConnecting_homologyMap 𝒜 dA d z hz hdz hd, ha]
        exact LinearMap.mem_ker.mp ((range_homologyShift_eq_ker_homologyConnecting 𝒜 dA d z
          hz hdz hd m).le (LinearMap.mem_range_self _ e))
      have hιa : homologyMap 𝒜 dA d z m a = 0 := by
        by_cases hm : m < d
        · rw [hw₀ m hm (hwa.trans (map_zero _).symm), map_zero]
        · obtain ⟨j, rfl⟩ : ∃ j, m = d + j := ⟨m - d, by lia⟩
          obtain ⟨a', rfl⟩ := hw j (LinearMap.mem_ker.mpr hwa)
          rw [← homologyConnecting_homologyMap 𝒜 dA d z hz hdz hd j a']
          exact LinearMap.mem_ker.mp ((range_homologyConnecting_eq_ker_homologyMap 𝒜 dA d z
            hz hdz hd j).le (LinearMap.mem_range_self _ _))
      exact (range_homologyMap_eq_ker_homologyShift 𝒜 dA d z hz hdz hd m).ge
        (LinearMap.mem_ker.mpr (by rw [← ha, hιa]))

include hd in
/-- If the class $w$ of $z$ is regular on $H(A)$, then the kernel of
$H_{d+n}(A) \to H_{d+n}(A\langle x\rangle)$ is $w H_n(A)$ (used for
[Avr98, Proposition 6.1.7]). -/
theorem ker_homologyMap_eq_range_gradeHomologyMulLeft
    (hw₀ : ∀ n < d, Function.Injective (gradeHomologyMulLeft 𝒜 dA z hz hdz n))
    (hw : ∀ n : ℕ, LinearMap.ker (gradeHomologyMulLeft 𝒜 dA z hz hdz (d + n)) ≤
      LinearMap.range (gradeHomologyMulLeft 𝒜 dA z hz hdz n)) (n : ℕ) :
    LinearMap.ker (homologyMap 𝒜 dA d z (d + n)) =
      LinearMap.range (gradeHomologyMulLeft 𝒜 dA z hz hdz n) := by
  rw [← range_homologyConnecting_eq_ker_homologyMap 𝒜 dA d z hz hdz hd n]
  ext q
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨a, rfl⟩ := homologyMap_surjective_of_ker_gradeHomologyMulLeft_le_range 𝒜 dA d z
      hz hdz hd hw₀ hw n e
    exact ⟨a, (homologyConnecting_homologyMap 𝒜 dA d z hz hdz hd n a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, homologyConnecting_homologyMap 𝒜 dA d z hz hdz hd n a⟩

end EvenVariableAlgebra

end DividedPowers.TateResolution
