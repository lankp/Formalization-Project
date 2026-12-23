/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.GradeHomologySequence
import FourierMukai.Tags.Attribute
import StacksFrontier.RingTheory.DividedPowers.TateResolution.VariableDifferential

/-!
# The homology sequence of an exterior variable

Let $A$ be a strictly graded-commutative differential graded algebra, $z$ a cycle of degree $d$
with class $w$, and $A\langle x\rangle$ the algebra obtained by adjoining a variable $x$ of
degree $d + 1$ with $x^2 = 0$ and $\partial x = z$.  There is an exact sequence
$$\dots \to H_n(A) \xrightarrow{w} H_{d+n}(A) \to H_{d+n}(A\langle x\rangle) \to H_{n-1}(A)
  \xrightarrow{w} H_{d+n-1}(A) \to \dots$$
whose second map is induced by the inclusion and whose third map takes the coefficient of $x$.

## Main definitions

* `DividedPowers.TateResolution.gradeHomologyMulLeft`: multiplication by the class of a cycle.
* `DividedPowers.TateResolution.OddVariableExtension.homologyMap`: the map induced by the
  inclusion $A \to A\langle x\rangle$.
* `DividedPowers.TateResolution.OddVariableExtension.homologyCoeff`: the coefficient of $x$.

## Main results

In the namespace `DividedPowers.TateResolution.OddVariableExtension`:

* `range_gradeHomologyMulLeft_eq_ker_homologyMap`, `range_homologyMap_eq_ker_homologyCoeff`,
  `range_homologyCoeff_eq_ker_gradeHomologyMulLeft`: the sequence is exact.
* `homologyMap_injective_of_lt`, `homologyMap_surjective_of_le`: the map induced by the
  inclusion is injective in the degrees below `d` and surjective in the degrees up to `d`.
* `homologyMap_surjective_of_gradeHomologyMulLeft_injective`: if the class of $z$ is regular on
  $H(A)$, then $H(A) \to H(A\langle x\rangle)$ is surjective.

## Implementation notes

The differential of $A\langle x\rangle$ is any differential that restricts to that of $A$ and
sends $x$ to $z$; the differential of Stacks, Tag 09PM is one.  The sequence is the homology
sequence (`GradeHomologySequence`) of the short exact sequence of chain maps
$0 \to A \to A\langle x\rangle \to A \to 0$, `OddVariableExtension.isShortExactPair`, with the
third term shifted by $d + 1$ (`shiftGrade`).  AxiomMath has the case $d = 0$
(`StacksFrontier.RingTheory.DividedPowers.TateResolution.OddVariableHomologySequence`).

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 6.1.5 and Proposition 6.1.7.

## Tags

Tate resolution, exterior variable, homology exact sequence
-/

namespace DividedPowers.TateResolution

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A)
  [IsDifferentialGradedAlgebra 𝒜 dA]

/-- The square of a power of `-1` is `1`. -/
private theorem neg_one_pow_mul_self (k : ℕ) : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Left multiplication by a cycle `z` of degree `d` on homology, $H_n(A) \to H_{d+n}(A)$. -/
def gradeHomologyMulLeft (z : A) {d : ℕ} (hz : z ∈ 𝒜 d) (hdz : dA z = 0) (n : ℕ) :
    gradeHomology 𝒜 dA n →ₗ[R] gradeHomology 𝒜 dA (d + n) :=
  gradeHomologyMap 𝒜 dA 𝒜 dA (LinearMap.mulLeft R z) n (d + n)
    (fun x hx _ ↦ show LinearMap.mulLeft R z x ∈ 𝒜 (d + n) from SetLike.mul_mem_graded hz hx)
    (fun x hx hdx ↦ by
      simp [IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (d := dA) hz hx, hdz, hdx])
    (fun y hy ↦ ⟨(-1 : R) ^ d • (z * y),
      Submodule.smul_mem _ _ (by simpa [add_assoc] using SetLike.mul_mem_graded hz hy), by
      simp [IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (d := dA) hz hy, hdz, smul_smul,
        ← pow_add, ← two_mul, pow_mul]⟩)

/-- Multiplication by the class of `z` sends the class of a cycle `x` to the class of `z * x`. -/
theorem gradeHomologyMulLeft_mk (z : A) {d : ℕ} (hz : z ∈ 𝒜 d) (hdz : dA z = 0) (n : ℕ)
    (x : gradeCycles 𝒜 dA n) (y : gradeCycles 𝒜 dA (d + n))
    (hy : ((y : 𝒜 (d + n)) : A) = z * ((x : 𝒜 n) : A)) :
    gradeHomologyMulLeft 𝒜 dA z hz hdz n (Submodule.Quotient.mk x) = Submodule.Quotient.mk y :=
  gradeHomologyMap_mk_eq _ _ _ _ _ _ _ _ _ _ x y hy

/-- Multiplication by the class of `z` sends the class of a cycle `x` to the class of a cycle `y`
if and only if `z * x - y` is a boundary. -/
theorem gradeHomologyMulLeft_mk_eq_mk_iff (z : A) {d : ℕ} (hz : z ∈ 𝒜 d) (hdz : dA z = 0) (n : ℕ)
    (x : gradeCycles 𝒜 dA n) (y : gradeCycles 𝒜 dA (d + n)) :
    gradeHomologyMulLeft 𝒜 dA z hz hdz n (Submodule.Quotient.mk x) = Submodule.Quotient.mk y ↔
      ∃ w ∈ 𝒜 (d + n + 1), dA w = z * ((x : 𝒜 n) : A) - ((y : 𝒜 (d + n)) : A) := by
  rw [gradeHomologyMulLeft, gradeHomologyMap_mk, gradeHomology_mk_eq_mk_iff,
    coe_gradeCyclesMapOfLinearMap, LinearMap.mulLeft_apply]

/-- Multiplication by the class of `z` kills the class of a cycle `x` if and only if `z * x` is
a boundary. -/
theorem gradeHomologyMulLeft_mk_eq_zero_iff (z : A) {d : ℕ} (hz : z ∈ 𝒜 d) (hdz : dA z = 0)
    (n : ℕ) (x : gradeCycles 𝒜 dA n) :
    gradeHomologyMulLeft 𝒜 dA z hz hdz n (Submodule.Quotient.mk x) = 0 ↔
      ∃ w ∈ 𝒜 (d + n + 1), dA w = z * ((x : 𝒜 n) : A) := by
  rw [gradeHomologyMulLeft, gradeHomologyMap_mk, gradeHomology_mk_eq_zero_iff,
    coe_gradeCyclesMapOfLinearMap, LinearMap.mulLeft_apply]

/-- If the annihilator of the class of `z` in $H(A)$ is `0`, where cycles and boundaries need not be
homogeneous, then multiplication by the class of `z` is injective on every $H_n(A)$. -/
theorem gradeHomologyMulLeft_injective_of_forall_mem_range (z : A) {d : ℕ} (hz : z ∈ 𝒜 d)
    (hdz : dA z = 0)
    (h : ∀ a ∈ LinearMap.ker dA, z * a ∈ LinearMap.range dA → a ∈ LinearMap.range dA) (n : ℕ) :
    Function.Injective (gradeHomologyMulLeft 𝒜 dA z hz hdz n) := by
  rw [injective_iff_map_eq_zero]
  intro q
  refine Submodule.Quotient.induction_on _ q fun x hq ↦ ?_
  rw [gradeHomologyMulLeft_mk_eq_zero_iff] at hq
  obtain ⟨c, -, hdc⟩ := hq
  rw [gradeHomology_mk_eq_zero_iff]
  exact mem_homogeneousBoundaries_iff.1 (mem_homogeneousBoundaries_of_mem_range
    (gradeCycles.coe_mem x) (h _ (gradeCycles.differential_coe x) ⟨c, hdc⟩))

/-! ### The maps of the sequence -/

namespace OddVariableExtension

variable (d : ℕ)
  (dExt : OddVariableExtension 𝒜 (d + 1) →ₗ[R] OddVariableExtension 𝒜 (d + 1))
  [IsDifferentialGradedAlgebra (OddVariableExtension.grade 𝒜 (d + 1)) dExt]
  (hdExt : ∀ x : A, dExt (inclusion 𝒜 (d + 1) x) = inclusion 𝒜 (d + 1) (dA x))

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- An element of $A\langle x\rangle$ is `a + b x` for its two coefficients `a` and `b`. -/
theorem eq_inclusion_add_inclusion_mul_generator (K : ℕ) (y : OddVariableExtension 𝒜 K) :
    y = inclusion 𝒜 K (coefficients 𝒜 K y).1 +
      inclusion 𝒜 K (coefficients 𝒜 K y).2 * generator 𝒜 K :=
  (inclusion_fst_add_inclusion_snd_mul_generator 𝒜 K y).symm

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- The coefficients of `b x`. -/
theorem coefficients_inclusion_mul_generator (K : ℕ) (b : A) :
    coefficients 𝒜 K (inclusion 𝒜 K b * generator 𝒜 K) = (0, b) := by
  simp [coefficients_mul, coefficients_inclusion, coefficients_generator]

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- The boundary of the variable has no coefficient along the variable. -/
theorem coefficients_differential_generator_snd :
    (coefficients 𝒜 (d + 1) (dExt (generator 𝒜 (d + 1)))).2 = 0 := by
  have h := ((mem_grade_coefficients_iff 𝒜 (d + 1) d _).mp
    (IsDifferentialGradedAlgebra.d_mem (𝒜 := grade 𝒜 (d + 1)) (d := dExt)
      (generator_mem_grade 𝒜 (d + 1)))).2
  rwa [ite_eq_right (by lia : ¬ d + 1 ≤ d), Submodule.mem_bot] at h

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
include hdExt in
/-- The differential of $A\langle x\rangle$ in coefficients: for $y = a + b x$ of degree $m$
and $\partial x = z$, one has
$\partial y = (\partial a + (-1)^{m - (d + 1)} b z) + (\partial b) x$. -/
theorem coefficients_differential {m : ℕ} {y : OddVariableExtension 𝒜 (d + 1)}
    (hy : y ∈ grade 𝒜 (d + 1) m) :
    coefficients 𝒜 (d + 1) (dExt y) =
      (dA (coefficients 𝒜 (d + 1) y).1 + (-1 : R) ^ (m - (d + 1)) •
          ((coefficients 𝒜 (d + 1) y).2 *
            (coefficients 𝒜 (d + 1) (dExt (generator 𝒜 (d + 1)))).1),
        dA (coefficients 𝒜 (d + 1) y).2) := by
  have hb := ((mem_grade_coefficients_iff 𝒜 (d + 1) m y).mp hy).2
  have hT := coefficients_differential_generator_snd 𝒜 d dExt
  conv_lhs => rw [eq_inclusion_add_inclusion_mul_generator 𝒜 (d + 1) y]
  by_cases hK : d + 1 ≤ m
  · rw [ite_eq_left hK] at hb
    rw [map_add, IsDifferentialGradedAlgebra.leibniz (𝒜 := grade 𝒜 (d + 1)) (d := dExt)
      (inclusion_mem_grade 𝒜 (d + 1) (m - (d + 1)) hb) (generator_mem_grade 𝒜 (d + 1)),
      hdExt, hdExt]
    simp [coefficients_inclusion, coefficients_mul, hT]
  · rw [ite_eq_right hK, Submodule.mem_bot] at hb
    simp [hb, hdExt, coefficients_inclusion]

/-- $H_n(A) \to H_n(A\langle x\rangle)$, induced by the inclusion. -/
noncomputable def homologyMap (n : ℕ) :
    gradeHomology 𝒜 dA n →ₗ[R] gradeHomology (grade 𝒜 (d + 1)) dExt n :=
  gradeHomologyMap 𝒜 dA (grade 𝒜 (d + 1)) dExt (inclusionAlgHom 𝒜 (d + 1)).toLinearMap n n
    (fun x hx _ ↦ show (inclusionAlgHom 𝒜 (d + 1)).toLinearMap x ∈ grade 𝒜 (d + 1) n from
      inclusion_mem_grade 𝒜 (d + 1) n hx)
    (fun x _ hdx ↦ by simp [inclusionAlgHom_apply, hdExt, hdx])
    (fun y hy ↦ ⟨inclusion 𝒜 (d + 1) y, inclusion_mem_grade 𝒜 (d + 1) (n + 1) hy, by
      simp [inclusionAlgHom_apply, hdExt]⟩)

/-- $H_{n+d+1}(A\langle x\rangle) \to H_n(A)$, the coefficient of the variable. -/
noncomputable def homologyCoeff (n : ℕ) :
    gradeHomology (grade 𝒜 (d + 1)) dExt (n + (d + 1)) →ₗ[R] gradeHomology 𝒜 dA n :=
  gradeHomologyMap (grade 𝒜 (d + 1)) dExt 𝒜 dA
    ((LinearMap.snd R A A).comp (coefficients 𝒜 (d + 1)).toLinearMap) (n + (d + 1)) n
    (fun y hy _ ↦ by
      simpa using ((mem_grade_coefficients_iff 𝒜 (d + 1) (n + (d + 1)) y).mp hy).2)
    (fun y hy hdy ↦ by
      have h := congrArg Prod.snd (coefficients_differential 𝒜 dA d dExt hdExt hy)
      simpa [hdy] using h.symm)
    (fun y hy ↦ ⟨(coefficients 𝒜 (d + 1) y).2, by
      simpa [show n + (d + 1) + 1 - (d + 1) = n + 1 by lia, show d + 1 ≤ n + (d + 1) + 1 by lia]
        using ((mem_grade_coefficients_iff 𝒜 (d + 1) (n + (d + 1) + 1) y).mp hy).2, by
      simpa using (congrArg Prod.snd (coefficients_differential 𝒜 dA d dExt hdExt hy)).symm⟩)

omit [IsDifferentialGradedAlgebra 𝒜 dA] [IsDifferentialGradedAlgebra (grade 𝒜 (d + 1)) dExt] in
/-- The map induced by the inclusion sends the class of a cycle `x` of `A` to the class of `x`
in $A\langle x\rangle$. -/
theorem homologyMap_mk (n : ℕ) (x : gradeCycles 𝒜 dA n)
    (y : gradeCycles (grade 𝒜 (d + 1)) dExt n)
    (hy : ((y : grade 𝒜 (d + 1) n) : OddVariableExtension 𝒜 (d + 1)) =
      inclusion 𝒜 (d + 1) ((x : 𝒜 n) : A)) :
    homologyMap 𝒜 dA d dExt hdExt n (Submodule.Quotient.mk x) = Submodule.Quotient.mk y :=
  gradeHomologyMap_mk_eq _ _ _ _ _ _ _ _ _ _ x y hy

omit [IsDifferentialGradedAlgebra 𝒜 dA] [IsDifferentialGradedAlgebra (grade 𝒜 (d + 1)) dExt] in
/-- The map induced by the inclusion sends the class of a cycle `a` of `A` to the class of a cycle
`y` of $A\langle x\rangle$ if and only if `a - y` is a boundary of $A\langle x\rangle$. -/
theorem homologyMap_mk_eq_mk_iff (n : ℕ) (a : gradeCycles 𝒜 dA n)
    (y : gradeCycles (grade 𝒜 (d + 1)) dExt n) :
    homologyMap 𝒜 dA d dExt hdExt n (Submodule.Quotient.mk a) = Submodule.Quotient.mk y ↔
      ∃ w ∈ grade 𝒜 (d + 1) (n + 1), dExt w = inclusion 𝒜 (d + 1) ((a : 𝒜 n) : A) -
        ((y : grade 𝒜 (d + 1) n) : OddVariableExtension 𝒜 (d + 1)) := by
  rw [homologyMap, gradeHomologyMap_mk, gradeHomology_mk_eq_mk_iff,
    coe_gradeCyclesMapOfLinearMap, AlgHom.toLinearMap_apply, inclusionAlgHom_apply]

omit [IsDifferentialGradedAlgebra 𝒜 dA] [IsDifferentialGradedAlgebra (grade 𝒜 (d + 1)) dExt] in
/-- The map induced by the inclusion kills the class of a cycle `a` of `A` if and only if `a` is a
boundary of $A\langle x\rangle$. -/
theorem homologyMap_mk_eq_zero_iff (n : ℕ) (a : gradeCycles 𝒜 dA n) :
    homologyMap 𝒜 dA d dExt hdExt n (Submodule.Quotient.mk a) = 0 ↔
      ∃ w ∈ grade 𝒜 (d + 1) (n + 1), dExt w = inclusion 𝒜 (d + 1) ((a : 𝒜 n) : A) := by
  rw [homologyMap, gradeHomologyMap_mk, gradeHomology_mk_eq_zero_iff,
    coe_gradeCyclesMapOfLinearMap, AlgHom.toLinearMap_apply, inclusionAlgHom_apply]

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- The coefficient map sends the class of a cycle `a + b x` to the class of `b`. -/
theorem homologyCoeff_mk (n : ℕ) (y : gradeCycles (grade 𝒜 (d + 1)) dExt (n + (d + 1)))
    (b : gradeCycles 𝒜 dA n)
    (hb : ((b : 𝒜 n) : A) = (coefficients 𝒜 (d + 1)
      ((y : grade 𝒜 (d + 1) (n + (d + 1))) : OddVariableExtension 𝒜 (d + 1))).2) :
    homologyCoeff 𝒜 dA d dExt hdExt n (Submodule.Quotient.mk y) = Submodule.Quotient.mk b :=
  gradeHomologyMap_mk_eq _ _ _ _ _ _ _ _ _ _ y b hb

omit [IsDifferentialGradedAlgebra 𝒜 dA] in
/-- The coefficient in `A` of the boundary of the variable has degree `d`. -/
theorem coefficients_differential_generator_fst_mem :
    (coefficients 𝒜 (d + 1) (dExt (generator 𝒜 (d + 1)))).1 ∈ 𝒜 d :=
  ((mem_grade_coefficients_iff 𝒜 (d + 1) d _).mp
    (IsDifferentialGradedAlgebra.d_mem (𝒜 := grade 𝒜 (d + 1)) (d := dExt)
      (generator_mem_grade 𝒜 (d + 1)))).1

/-! ### The short exact sequence -/

include hdExt in
/-- **The exact sequence of chain maps** ([Avr98, Remark 6.1.5])
$0 \to A \to A\langle x\rangle \xrightarrow{\vartheta} A \to 0$, $\vartheta(a + b x) = b$, of degree
$-d-1$: the pieces of the third term are those of `A` shifted by `d + 1`. -/
theorem isShortExactPair :
    IsShortExactPair 𝒜 dA (grade 𝒜 (d + 1)) dExt (shiftGrade 𝒜 (d + 1)) dA
      (inclusionAlgHom 𝒜 (d + 1)).toLinearMap
      ((LinearMap.snd R A A).comp (coefficients 𝒜 (d + 1)).toLinearMap) where
  left := IsDifferentialGradedAlgebra.isGradeDifferential 𝒜 dA
  middle := IsDifferentialGradedAlgebra.isGradeDifferential (grade 𝒜 (d + 1)) dExt
  right := (IsDifferentialGradedAlgebra.isGradeDifferential 𝒜 dA).shiftGrade (d + 1)
  chainMap_left :=
    { map_mem := fun n _ hx ↦ inclusion_mem_grade 𝒜 (d + 1) n hx
      map_differential := fun _ x _ ↦ hdExt x }
  chainMap_right :=
    { map_mem := fun n y hy ↦ ((mem_grade_coefficients_iff 𝒜 (d + 1) n y).mp hy).2
      map_differential := fun _ _ hy ↦
        (congrArg Prod.snd (coefficients_differential 𝒜 dA d dExt hdExt hy)).symm }
  injective n x _ h := by
    simpa [inclusionAlgHom_apply, coefficients_inclusion] using
      congrArg (fun t ↦ (coefficients 𝒜 (d + 1) t).1) h
  exact n y hy := by
    refine ⟨fun h ↦ ⟨_, ((mem_grade_coefficients_iff 𝒜 (d + 1) n y).mp hy).1, ?_⟩, ?_⟩
    · have h' : (coefficients 𝒜 (d + 1) y).2 = 0 := h
      conv_rhs => rw [eq_inclusion_add_inclusion_mul_generator 𝒜 (d + 1) y]
      simp [inclusionAlgHom_apply, h']
    · rintro ⟨x, -, rfl⟩
      simp [inclusionAlgHom_apply, coefficients_inclusion]
  surjective n c hc := by
    refine ⟨inclusion 𝒜 (d + 1) c * generator 𝒜 (d + 1),
      (mem_grade_coefficients_iff 𝒜 (d + 1) n _).mpr ?_, ?_⟩
    · rw [coefficients_inclusion_mul_generator]
      exact ⟨zero_mem _, hc⟩
    · simp

/-- The map $H(\vartheta)$ of the homology sequence is `homologyCoeff`. -/
theorem range_shiftGradeHomologyEquiv_comp_homologyMap {m n : ℕ} (hm : m = n + (d + 1)) :
    LinearMap.range ((shiftGradeHomologyEquiv 𝒜 dA (d + 1) hm).toLinearMap ∘ₗ
        (isShortExactPair 𝒜 dA d dExt hdExt).chainMap_right.homologyMap m) =
      LinearMap.range (homologyCoeff 𝒜 dA d dExt hdExt n) := by
  subst hm
  exact congrArg LinearMap.range (LinearMap.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun _ ↦ rfl)

/-! ### Exactness -/

/-- **Remark 6.1.5** ([Avr98]), exactness at $H_{n+d+1}(A\langle x\rangle)$: the image of the map
induced by the inclusion is the kernel of the coefficient of the variable.

Source statement: "When $d \ge 0$ is even, there is an exact sequence of chain maps
$0 \to A \xrightarrow{\iota} A\langle x\rangle \xrightarrow{\vartheta} A \to 0$ where
$\vartheta(a + xb) = b$, has degree $-d-1$, and the homology exact sequence is
$$\dots \to H_{n-d}(A) \xrightarrow{w} H_n(A) \xrightarrow{H_n(\iota)} H_n(A\langle x\rangle)
  \xrightarrow{H_n(\vartheta)} H_{n-d-1}(A) \to \dots$$"

This is the exactness at $H_m(A\langle x\rangle)$ for $m = n + d + 1$; for $m \le d$ it is the
surjectivity `homologyMap_surjective_of_le`.  The parity of $d$ is not used, and the coefficient
of $x$ is written on the left, $a + b x$. -/
@[paper Avr98 "6.1.5" "(exactness at H_n(A⟨x⟩))"]
theorem range_homologyMap_eq_ker_homologyCoeff (n : ℕ) :
    LinearMap.range (homologyMap 𝒜 dA d dExt hdExt (n + (d + 1))) =
      LinearMap.ker (homologyCoeff 𝒜 dA d dExt hdExt n) := by
  have h := isShortExactPair 𝒜 dA d dExt hdExt
  refine (h.exact_homologyMap (n + (d + 1))).linearMap_ker_eq.symm.trans ?_
  ext q
  exact (LinearEquiv.map_eq_zero_iff (shiftGradeHomologyEquiv 𝒜 dA (d + 1) rfl)).symm.trans
    (Submodule.Quotient.induction_on _ q fun _ ↦ Iff.rfl)

/-- The map induced by the inclusion is injective in the degrees below `d`
([Avr98, Remark 6.1.5]). -/
theorem homologyMap_injective_of_lt {n : ℕ} (hn : n < d) :
    Function.Injective (homologyMap 𝒜 dA d dExt hdExt n) := by
  have h := isShortExactPair 𝒜 dA d dExt hdExt
  have := subsingleton_gradeHomology_shiftGrade 𝒜 dA (d + 1) (n := n + 1) (by lia)
  refine (injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_
  obtain ⟨p, rfl⟩ := (h.exact_connecting_homologyMap n q).mp hq
  rw [Subsingleton.elim p 0, map_zero]

/-- The map induced by the inclusion is surjective in the degrees up to `d`
([Avr98, Remark 6.1.5]). -/
theorem homologyMap_surjective_of_le {n : ℕ} (hn : n ≤ d) :
    Function.Surjective (homologyMap 𝒜 dA d dExt hdExt n) := by
  have h := isShortExactPair 𝒜 dA d dExt hdExt
  have := subsingleton_gradeHomology_shiftGrade 𝒜 dA (d + 1) (n := n) (by lia)
  exact fun q ↦ (h.exact_homologyMap n q).mp (Subsingleton.elim _ _)

variable (z : A) (hz : z ∈ 𝒜 d) (hdz : dA z = 0)
  (hT : dExt (generator 𝒜 (d + 1)) = inclusion 𝒜 (d + 1) z)

include hT in
omit [IsDifferentialGradedAlgebra 𝒜 dA] [IsDifferentialGradedAlgebra (grade 𝒜 (d + 1)) dExt] in
/-- The coefficient in `A` of the boundary of the variable. -/
theorem coefficients_differential_generator_fst :
    (coefficients 𝒜 (d + 1) (dExt (generator 𝒜 (d + 1)))).1 = z := by
  rw [hT, coefficients_inclusion]

include hT in
/-- The connecting map of the homology sequence is, up to sign, multiplication by the class of `z`
([Avr98, Remark 6.1.5]): on a cycle `b` of degree `n`, lifted to $b x$, it is the class of
$\partial(b x) = (-1)^n b z$. -/
theorem connecting_eq_smul_gradeHomologyMulLeft [IsStrictlyGradedComm 𝒜] (n : ℕ)
    (q : gradeHomology (shiftGrade 𝒜 (d + 1)) dA (d + n + 1)) :
    (isShortExactPair 𝒜 dA d dExt hdExt).connecting (d + n) q =
      ((-1 : R) ^ n * (-1 : R) ^ (d * n)) • gradeHomologyMulLeft 𝒜 dA z hz hdz n
        (shiftGradeHomologyEquiv 𝒜 dA (d + 1) (by lia) q) := by
  have hzT := coefficients_differential_generator_fst 𝒜 d dExt z hT
  refine Submodule.Quotient.induction_on _ q fun b ↦ ?_
  have hb : ((b : shiftGrade 𝒜 (d + 1) (d + n + 1)) : A) ∈ 𝒜 n :=
    (mem_shiftGrade_iff_of_eq_add (by lia)).mp (b : shiftGrade 𝒜 (d + 1) (d + n + 1)).2
  set b' : A := ((b : shiftGrade 𝒜 (d + 1) (d + n + 1)) : A)
  have hdb : dA b' = 0 := b.2
  have hy : inclusion 𝒜 (d + 1) b' * generator 𝒜 (d + 1) ∈ grade 𝒜 (d + 1) (d + n + 1) := by
    have := SetLike.mul_mem_graded (inclusion_mem_grade 𝒜 (d + 1) n hb)
      (generator_mem_grade 𝒜 (d + 1))
    rwa [show n + (d + 1) = d + n + 1 by lia] at this
  rw [shiftGradeHomologyEquiv_mk _ b (gradeCycles.ofMem 𝒜 dA b' hb hdb) rfl,
    gradeHomologyMulLeft, gradeHomologyMap_mk, ← Submodule.Quotient.mk_smul]
  refine (isShortExactPair 𝒜 dA d dExt hdExt).connecting_mk b _ hy
    (by simp [b']) _ ?_
  apply (coefficients 𝒜 (d + 1)).injective
  rw [coefficients_differential 𝒜 dA d dExt hdExt hy, hzT]
  simp only [Submodule.coe_smul, coe_gradeCyclesMapOfLinearMap, gradeCycles.coe_ofMem,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, inclusionAlgHom_apply,
    coefficients_inclusion, coefficients_inclusion_mul_generator, map_zero, zero_add, hdb,
    show d + n + 1 - (d + 1) = n by lia, Prod.mk.injEq, and_true]
  rw [IsStrictlyGradedComm.graded_comm (𝒜 := 𝒜) hz hb, smul_smul, mul_assoc,
    neg_one_pow_mul_self, mul_one]

include hT in
/-- **Remark 6.1.5** ([Avr98]), exactness at $H_{d+n}(A)$: the image of multiplication by the
class of `z` is the kernel of the map induced by the inclusion.

Source statement: "When $d \ge 0$ is even, there is an exact sequence of chain maps
$0 \to A \xrightarrow{\iota} A\langle x\rangle \xrightarrow{\vartheta} A \to 0$ where
$\vartheta(a + xb) = b$, has degree $-d-1$, and the homology exact sequence is
$$\dots \to H_{n-d}(A) \xrightarrow{w} H_n(A) \xrightarrow{H_n(\iota)} H_n(A\langle x\rangle)
  \xrightarrow{H_n(\vartheta)} H_{n-d-1}(A) \to \dots$$"

This is the exactness at $H_m(A)$ for $m = d + n$, after multiplication by $w$; for $m < d$ it is
the injectivity `homologyMap_injective_of_lt`. -/
@[paper Avr98 "6.1.5" "(exactness at H_n(A))"]
theorem range_gradeHomologyMulLeft_eq_ker_homologyMap [IsStrictlyGradedComm 𝒜] (n : ℕ) :
    LinearMap.range (gradeHomologyMulLeft 𝒜 dA z hz hdz n) =
      LinearMap.ker (homologyMap 𝒜 dA d dExt hdExt (d + n)) := by
  have h := isShortExactPair 𝒜 dA d dExt hdExt
  have hsq : ((-1 : R) ^ n * (-1 : R) ^ (d * n)) * ((-1 : R) ^ n * (-1 : R) ^ (d * n)) = 1 := by
    rw [mul_mul_mul_comm, neg_one_pow_mul_self, neg_one_pow_mul_self, one_mul]
  let e := shiftGradeHomologyEquiv 𝒜 dA (d + 1) (by lia : d + n + 1 = n + (d + 1))
  have key := connecting_eq_smul_gradeHomologyMulLeft 𝒜 dA d dExt hdExt z hz hdz hT n
  change _ = LinearMap.ker (h.chainMap_left.homologyMap (d + n))
  rw [(h.exact_connecting_homologyMap (d + n)).linearMap_ker_eq]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    refine ⟨((-1 : R) ^ n * (-1 : R) ^ (d * n)) • e.symm p, ?_⟩
    rw [map_smul, key, smul_smul, hsq, one_smul]
    exact congrArg _ (e.apply_symm_apply p)
  · rintro _ ⟨q, rfl⟩
    exact ⟨((-1 : R) ^ n * (-1 : R) ^ (d * n)) • e q, by rw [map_smul, key]⟩

include hT in
/-- **Remark 6.1.5** ([Avr98]), exactness at $H_n(A)$: the image of the coefficient of the variable
is the kernel of multiplication by the class of `z`.

Source statement: "When $d \ge 0$ is even, there is an exact sequence of chain maps
$0 \to A \xrightarrow{\iota} A\langle x\rangle \xrightarrow{\vartheta} A \to 0$ where
$\vartheta(a + xb) = b$, has degree $-d-1$, and the homology exact sequence is
$$\dots \to H_{n-d}(A) \xrightarrow{w} H_n(A) \xrightarrow{H_n(\iota)} H_n(A\langle x\rangle)
  \xrightarrow{H_n(\vartheta)} H_{n-d-1}(A) \to \dots$$"

This is the exactness at the term $H_{n-d-1}(A)$, before multiplication by $w$, with $n$ in place
of $n - d - 1$. -/
@[paper Avr98 "6.1.5" "(exactness at H_{n-d-1}(A))"]
theorem range_homologyCoeff_eq_ker_gradeHomologyMulLeft [IsStrictlyGradedComm 𝒜] (n : ℕ) :
    LinearMap.range (homologyCoeff 𝒜 dA d dExt hdExt n) =
      LinearMap.ker (gradeHomologyMulLeft 𝒜 dA z hz hdz n) := by
  have h := isShortExactPair 𝒜 dA d dExt hdExt
  have hm : d + n + 1 = n + (d + 1) := by lia
  let e := shiftGradeHomologyEquiv 𝒜 dA (d + 1) hm
  have hu : IsUnit ((-1 : R) ^ n * (-1 : R) ^ (d * n)) :=
    (isUnit_one.neg.pow n).mul (isUnit_one.neg.pow (d * n))
  rw [← range_shiftGradeHomologyEquiv_comp_homologyMap 𝒜 dA d dExt hdExt hm, LinearMap.range_comp]
  ext b
  obtain ⟨q, rfl⟩ := e.surjective b
  rw [LinearMap.mem_ker, ← hu.smul_eq_zero,
    ← connecting_eq_smul_gradeHomologyMulLeft 𝒜 dA d dExt hdExt z hz hdz hT n q,
    h.exact_homologyMap_connecting (d + n) q]
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  rfl

include hT in
/-- If multiplication by the class $w$ of `z` is injective on the homology of `A`, then
$H(A) \to H(A\langle x\rangle)$ is surjective.  Its kernel is $w H(A)$ by
`range_gradeHomologyMulLeft_eq_ker_homologyMap`, with `homologyMap_injective_of_lt` in the degrees
below $d$ (used for [Avr98, Proposition 6.1.7]). -/
theorem homologyMap_surjective_of_gradeHomologyMulLeft_injective [IsStrictlyGradedComm 𝒜]
    (hw : ∀ n : ℕ, Function.Injective (gradeHomologyMulLeft 𝒜 dA z hz hdz n)) (n : ℕ) :
    Function.Surjective (homologyMap 𝒜 dA d dExt hdExt n) := by
  by_cases hn : n ≤ d
  · exact homologyMap_surjective_of_le 𝒜 dA d dExt hdExt hn
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + (d + 1) := ⟨n - (d + 1), by lia⟩
    intro q
    have hq : homologyCoeff 𝒜 dA d dExt hdExt m q ∈
        LinearMap.ker (gradeHomologyMulLeft 𝒜 dA z hz hdz m) := by
      rw [← range_homologyCoeff_eq_ker_gradeHomologyMulLeft 𝒜 dA d dExt hdExt z hz hdz hT]
      exact LinearMap.mem_range_self _ q
    have hq0 : q ∈ LinearMap.ker (homologyCoeff 𝒜 dA d dExt hdExt m) :=
      LinearMap.mem_ker.mpr (hw m (by rw [LinearMap.mem_ker.mp hq, map_zero]))
    rwa [← range_homologyMap_eq_ker_homologyCoeff, LinearMap.mem_range] at hq0

include hdExt hT in
/-- A cycle of degree $m$ of `A` that is a boundary of $A\langle x\rangle$ is a boundary of `A` plus
`z` times a cycle of `A` ([Avr98, Remark 6.1.5]; `homologyMap_injective_of_lt` and
`range_gradeHomologyMulLeft_eq_ker_homologyMap`). -/
theorem mem_range_sup_of_differential_eq_inclusion [IsStrictlyGradedComm 𝒜] (hz : z ∈ 𝒜 d)
    (hdz : dA z = 0) {m : ℕ} {a : A} (ha : a ∈ 𝒜 m) (hda : dA a = 0)
    {w : OddVariableExtension 𝒜 (d + 1)} (hw : w ∈ grade 𝒜 (d + 1) (m + 1))
    (hdw : dExt w = inclusion 𝒜 (d + 1) a) :
    a ∈ LinearMap.range dA ⊔ (LinearMap.ker dA).map (LinearMap.mulLeft R z) := by
  have h0 : homologyMap 𝒜 dA d dExt hdExt m
      (Submodule.Quotient.mk (gradeCycles.ofMem 𝒜 dA a ha hda)) = 0 :=
    (homologyMap_mk_eq_zero_iff 𝒜 dA d dExt hdExt m _).2 ⟨w, hw, hdw⟩
  by_cases hm : m < d
  · obtain ⟨c, -, hdc⟩ := (gradeHomology_mk_eq_zero_iff 𝒜 dA _).1
      (homologyMap_injective_of_lt 𝒜 dA d dExt hdExt hm (h0.trans (map_zero _).symm))
    exact Submodule.mem_sup_left ⟨c, hdc⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = d + n := ⟨m - d, by lia⟩
    rw [← LinearMap.mem_ker,
      ← range_gradeHomologyMulLeft_eq_ker_homologyMap 𝒜 dA d dExt hdExt z hz hdz hT n] at h0
    obtain ⟨q, hq⟩ := h0
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨c, -, hdc⟩ := (gradeHomologyMulLeft_mk_eq_mk_iff 𝒜 dA z hz hdz n x _).1 hq
      refine Submodule.mem_sup.2 ⟨_, ⟨-c, rfl⟩, _, ⟨_, gradeCycles.differential_coe x, rfl⟩, ?_⟩
      rw [map_neg, hdc, gradeCycles.coe_ofMem, LinearMap.mulLeft_apply, neg_sub, sub_add_cancel]

end OddVariableExtension

end DividedPowers.TateResolution
