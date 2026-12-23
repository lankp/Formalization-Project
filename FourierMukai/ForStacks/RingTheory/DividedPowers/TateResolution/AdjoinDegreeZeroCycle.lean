/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.HomologyIso
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.OddVariableSequence
import StacksFrontier.RingTheory.DividedPowers.TateResolution.SetVariableDifferential
import StacksFrontier.RingTheory.DividedPowers.TateResolution.UniversalProperty

/-!
# Quasi-isomorphisms and an exterior variable killing a cycle of degree zero

Let $A$ be a differential graded algebra and $z$ an element of degree
$0$, hence a cycle, and let $A\langle y \mid \partial y = z\rangle$ be the algebra obtained by
adjoining an exterior variable of degree $1$.

* If $\theta : A \to B$ is a quasi-isomorphism, then so is
  $A\langle y \mid \partial y = z\rangle \to B\langle y \mid \partial y = \theta(z)\rangle$.
* If $z$ is a nonzerodivisor on $A$ and $\theta : A \to B$ is surjective with kernel $z A$, then
  $A\langle y \mid \partial y = z\rangle \to B$, $a + b y \mapsto \theta(a)$, is a
  quasi-isomorphism.

## Main definitions

* `DividedPowers.TateResolution.adjoinOneMap`: the map
  $A\langle y\rangle \to B\langle y\rangle$ induced by a map $A \to B$.
* `DividedPowers.TateResolution.adjoinOneToQuotient`: the map $A\langle y\rangle \to B$ that
  sends $y$ to $0$.

## Main results

* `DividedPowers.TateResolution.IsQuasiIso.adjoinOneMap`: the first statement.
* `DividedPowers.TateResolution.isQuasiIso_adjoinOneToQuotient`: the second statement.

## Implementation notes

The algebra $A\langle y\rangle$ is AxiomMath's `OddVariableExtension`, with its
`oddExtensionDifferential` (Stacks, Tag 09PM).

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Example 6.1.2, Remark 6.1.5 and Theorem 6.1.8.

## Tags

quasi-isomorphism, exterior variable, regular element, differential graded algebra
-/

namespace DividedPowers.TateResolution

open OddVariableExtension

variable {Q R A B : Type*} [CommRing Q] [CommRing R] [Ring A] [Algebra Q A] [Ring B] [Algebra R B]
  (𝒜 : ℕ → Submodule Q A) [GradedAlgebra 𝒜] (dA : A →ₗ[Q] A)
  [IsDifferentialGradedAlgebra 𝒜 dA]
  (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] (dB : B →ₗ[R] B)
  [IsDifferentialGradedAlgebra ℬ dB]

/-! ### The algebra with one more variable, in coefficients -/

section Coefficients

/-- For `z` of degree `0`, $A\langle y \mid \partial y = z\rangle$ is a differential graded algebra.
-/
theorem isDifferentialGradedAlgebra_adjoinOne [IsStrictlyGradedComm 𝒜] {z : A} (hz : z ∈ 𝒜 0) :
    IsDifferentialGradedAlgebra (grade 𝒜 1) (oddExtensionDifferential 𝒜 dA 1 z) :=
  oddExtensionDifferential_isDGA 𝒜 dA 1 one_pos odd_one z hz
    (IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := dA) hz)

/-- For `z` of degree `0`, the map $b \mapsto (-1)^{|b|} b z$ preserves the degrees. -/
theorem signRingHom_mul_mem_grade {z b : A} (hz : z ∈ 𝒜 0) {n : ℕ} (hb : b ∈ 𝒜 n) :
    signRingHom 𝒜 1 b * z ∈ 𝒜 n := by
  simpa using SetLike.mul_mem_graded (signRingHom_mem 𝒜 1 _ hb) hz

/-- For `z` of degree `0`, $\partial((-1)^{|b|} b z) = -(-1)^{|\partial b|} \partial(b) z$. -/
theorem differential_signRingHom_mul {z : A} (hz : z ∈ 𝒜 0) (b : A) :
    dA (signRingHom 𝒜 1 b * z) = -(signRingHom 𝒜 1 (dA b) * z) := by
  rw [differential_mul_signRingHom 𝒜, differential_signRingHom 𝒜,
    IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := dA) hz, mul_zero, add_zero, neg_mul]

/-- For `z` of degree `0`, $\partial(b z) = \partial(b) z$. -/
theorem differential_mul_of_mem_grade_zero {z : A} (hz : z ∈ 𝒜 0) (b : A) :
    dA (b * z) = dA b * z := by
  rw [differential_mul_signRingHom 𝒜,
    IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := dA) hz, mul_zero, add_zero]

/-- For `z` of degree `0` and a cycle `b` of the algebra shifted by one, $(-1)^{|b|} b z$ is a cycle
of the shifted algebra. -/
theorem signRingHom_mul_mem_shiftGrade {z b : A} (hz : z ∈ 𝒜 0) {n : ℕ}
    (hb : b ∈ shiftGrade 𝒜 1 n) (hdb : dA b = 0) :
    signRingHom 𝒜 1 b * z ∈ shiftGrade 𝒜 1 n ∧ dA (signRingHom 𝒜 1 b * z) = 0 := by
  cases n with
  | zero =>
    rw [shiftGrade_of_lt 𝒜 1 one_pos, Submodule.mem_bot] at hb
    simp [hb]
  | succ n =>
    rw [mem_shiftGrade_iff_of_eq_add rfl] at hb ⊢
    exact ⟨signRingHom_mul_mem_grade 𝒜 hz hb, by
      rw [differential_signRingHom_mul 𝒜 dA hz _, hdb, map_zero, zero_mul, neg_zero]⟩

/-- The piece of degree `n` of $A\langle y\rangle$: the elements $a + b y$ with `a` of degree `n`
and `b` of degree `n - 1`, zero for `n = 0`. -/
theorem mem_grade_one_iff {n : ℕ} {y : OddVariableExtension 𝒜 1} :
    y ∈ grade 𝒜 1 n ↔ (coefficients 𝒜 1 y).1 ∈ 𝒜 n ∧ (coefficients 𝒜 1 y).2 ∈ shiftGrade 𝒜 1 n :=
  mem_grade_coefficients_iff 𝒜 1 n y

end Coefficients

variable {𝒜 dA ℬ dB} {θ : A →+* B} {z : A}

/-! ### The functoriality of $A\langle y\rangle$ -/

/-- A ring map that preserves the degrees commutes with the sign $a \mapsto (-1)^{k|a|} a$. -/
theorem map_signRingHom (hθ : ∀ n, ∀ a ∈ 𝒜 n, θ a ∈ ℬ n) (k : ℕ) (a : A) :
    θ (signRingHom 𝒜 k a) = signRingHom ℬ k (θ a) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | @homogeneous n a =>
    rw [signRingHom_of_mem 𝒜 k n a.2, signRingHom_of_mem ℬ k n (hθ n a a.2)]
    obtain h | h := Nat.even_or_odd (k * n) <;> simp [h.neg_one_pow]

/-- The map $A\langle y\rangle \to B\langle y\rangle$, $a + b y \mapsto \theta(a) + \theta(b) y$,
induced by a map $\theta : A \to B$ that preserves the degrees. -/
def adjoinOneMap (hθ : ∀ n, ∀ a ∈ 𝒜 n, θ a ∈ ℬ n) :
    OddVariableExtension 𝒜 1 →+* OddVariableExtension ℬ 1 where
  toFun y := (coefficients ℬ 1).symm (θ (coefficients 𝒜 1 y).1, θ (coefficients 𝒜 1 y).2)
  map_one' := by
    rw [LinearEquiv.symm_apply_eq]
    exact Prod.ext (map_one θ) (map_zero θ)
  map_mul' x y := by
    rw [LinearEquiv.symm_apply_eq]
    simp only [coefficients_mul, LinearEquiv.apply_symm_apply, map_add, map_mul]
    exact Prod.ext rfl (congrArg (_ + ·) (congrArg (_ * ·) (map_signRingHom hθ 1 _)))
  map_zero' := by simp
  map_add' x y := by
    apply (coefficients ℬ 1).injective
    simp

/-- The coefficients of the image of $a + b y$ are $\theta(a)$ and $\theta(b)$. -/
@[simp]
theorem coefficients_adjoinOneMap (hθ : ∀ n, ∀ a ∈ 𝒜 n, θ a ∈ ℬ n)
    (y : OddVariableExtension 𝒜 1) :
    coefficients ℬ 1 (adjoinOneMap hθ y) =
      (θ (coefficients 𝒜 1 y).1, θ (coefficients 𝒜 1 y).2) :=
  LinearEquiv.apply_symm_apply _ _

/-- The map $A\langle y\rangle \to B\langle y\rangle$ extends $\theta$. -/
@[simp]
theorem adjoinOneMap_inclusion (hθ : ∀ n, ∀ a ∈ 𝒜 n, θ a ∈ ℬ n) (a : A) :
    adjoinOneMap hθ (inclusion 𝒜 1 a) = inclusion ℬ 1 (θ a) := by
  apply (coefficients ℬ 1).injective
  rw [coefficients_adjoinOneMap, coefficients_inclusion, coefficients_inclusion, map_zero]

/-- The map $A\langle y\rangle \to B\langle y\rangle$ sends the variable to the variable. -/
@[simp]
theorem adjoinOneMap_generator (hθ : ∀ n, ∀ a ∈ 𝒜 n, θ a ∈ ℬ n) :
    adjoinOneMap hθ (generator 𝒜 1) = generator ℬ 1 := by
  apply (coefficients ℬ 1).injective
  rw [coefficients_adjoinOneMap, coefficients_generator, coefficients_generator, map_zero, map_one]

omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA]
  [GradedAlgebra ℬ] [IsDifferentialGradedAlgebra ℬ dB] in
/-- A quasi-isomorphism is injective on the homology of the shifted algebras: a cycle of degree
`n - 1` of `A` whose image is a boundary is a boundary. -/
theorem IsQuasiIso.exists_differential_eq_of_mem_shiftGrade (h : IsQuasiIso 𝒜 dA ℬ dB θ) {n : ℕ}
    {b : A} (hb : b ∈ shiftGrade 𝒜 1 n) (hdb : dA b = 0) {c : B} (hc : c ∈ ℬ n)
    (hdc : dB c = θ b) : ∃ b' ∈ 𝒜 n, dA b' = b := by
  cases n with
  | zero =>
    rw [shiftGrade_of_lt 𝒜 1 one_pos, Submodule.mem_bot] at hb
    exact ⟨0, zero_mem _, by rw [hb, map_zero]⟩
  | succ n =>
    exact h.exists_differential_eq n b ((mem_shiftGrade_iff_of_eq_add rfl).mp hb) hdb c hc hdc

omit [GradedAlgebra 𝒜] [IsDifferentialGradedAlgebra 𝒜 dA]
  [GradedAlgebra ℬ] [IsDifferentialGradedAlgebra ℬ dB] in
/-- A quasi-isomorphism is surjective on the homology of the shifted algebras: every cycle of
degree `n - 1` of `B` is the image of one of `A` up to a boundary. -/
theorem IsQuasiIso.exists_map_add_differential_of_mem_shiftGrade (h : IsQuasiIso 𝒜 dA ℬ dB θ)
    {n : ℕ} {b : B} (hb : b ∈ shiftGrade ℬ 1 n) (hdb : dB b = 0) :
    ∃ a ∈ shiftGrade 𝒜 1 n, dA a = 0 ∧ ∃ w ∈ ℬ n, dB w = b - θ a := by
  cases n with
  | zero =>
    rw [shiftGrade_of_lt ℬ 1 one_pos, Submodule.mem_bot] at hb
    exact ⟨0, zero_mem _, map_zero _, 0, zero_mem _, by rw [hb, map_zero, map_zero, sub_zero]⟩
  | succ n =>
    obtain ⟨a, ha, hda, w, hw, hdw⟩ :=
      h.exists_map_add_differential n b ((mem_shiftGrade_iff_of_eq_add rfl).mp hb) hdb
    exact ⟨a, (mem_shiftGrade_iff_of_eq_add rfl).mpr ha, hda, w, hw, hdw⟩

/-- The map $A\langle y\rangle \to B\langle y\rangle$ is injective on homology if $A \to B$ is a
quasi-isomorphism. -/
theorem IsQuasiIso.exists_differential_eq_adjoinOneMap (h : IsQuasiIso 𝒜 dA ℬ dB θ)
    (hz : z ∈ 𝒜 0) {n : ℕ} {y : OddVariableExtension 𝒜 1} (hy : y ∈ grade 𝒜 1 n)
    (hdy : oddExtensionDifferential 𝒜 dA 1 z y = 0) {c : OddVariableExtension ℬ 1}
    (hc : c ∈ grade ℬ 1 (n + 1)) (hdc : oddExtensionDifferential ℬ dB 1 (θ z) c =
      DividedPowers.TateResolution.adjoinOneMap h.map_mem_grade y) :
    ∃ y' ∈ grade 𝒜 1 (n + 1), oddExtensionDifferential 𝒜 dA 1 z y' = y := by
  rw [mem_grade_one_iff] at hy hc
  replace hdy := congrArg (coefficients 𝒜 1) hdy
  replace hdc := congrArg (coefficients ℬ 1) hdc
  rw [oddExtensionDifferential_coefficients, map_zero, Prod.mk_eq_zero] at hdy
  rw [oddExtensionDifferential_coefficients, coefficients_adjoinOneMap, Prod.mk.injEq] at hdc
  set a := (coefficients 𝒜 1 y).1
  set b := (coefficients 𝒜 1 y).2
  set a' := (coefficients ℬ 1 c).1
  set b' := (coefficients ℬ 1 c).2
  have hb' : b' ∈ ℬ n := (mem_shiftGrade_iff_of_eq_add rfl).mp hc.2
  obtain ⟨b₁, hb₁, hdb₁⟩ := h.exists_differential_eq_of_mem_shiftGrade hy.2 hdy.2 hb' hdc.2
  obtain ⟨v, hv, hdv, w, hw, hdw⟩ := h.exists_map_add_differential n (b' - θ b₁)
    (sub_mem hb' (h.map_mem_grade n b₁ hb₁))
    (by rw [map_sub, hdc.2, ← h.map_differential, hdb₁, sub_self])
  have hb₂ : b₁ + v ∈ 𝒜 n := add_mem hb₁ hv
  have hdb₂ : dA (b₁ + v) = b := by rw [map_add, hdb₁, hdv, add_zero]
  have hbw : b' = θ (b₁ + v) + dB w := by rw [hdw, map_add]; abel
  have hsz := signRingHom_mul_mem_grade 𝒜 hz hb₂
  obtain ⟨a₁, ha₁, hda₁⟩ := h.exists_differential_eq n (a - signRingHom 𝒜 1 (b₁ + v) * z)
    (sub_mem hy.1 hsz) (by
      rw [map_sub, differential_signRingHom_mul 𝒜 dA hz _, hdb₂, sub_neg_eq_add, hdy.1])
    (a' - signRingHom ℬ 1 w * θ z)
    (sub_mem hc.1 (signRingHom_mul_mem_grade ℬ (h.map_mem_grade 0 z hz) hw)) (by
      rw [map_sub, differential_signRingHom_mul ℬ dB (h.map_mem_grade 0 z hz) _, map_sub,
        ← hdc.1, map_mul, map_signRingHom h.map_mem_grade, hbw, map_add (signRingHom ℬ 1), add_mul]
      abel)
  refine ⟨(coefficients 𝒜 1).symm (a₁, b₁ + v), (mem_grade_one_iff 𝒜).mpr ?_, ?_⟩
  · rw [LinearEquiv.apply_symm_apply]
    exact ⟨ha₁, (mem_shiftGrade_iff_of_eq_add rfl).mpr hb₂⟩
  · apply (coefficients 𝒜 1).injective
    rw [oddExtensionDifferential_coefficients, LinearEquiv.apply_symm_apply]
    exact Prod.ext (by simp [hda₁, a]) hdb₂

/-- The map $A\langle y\rangle \to B\langle y\rangle$ is surjective on homology if $A \to B$ is a
quasi-isomorphism. -/
theorem IsQuasiIso.exists_adjoinOneMap_add_differential (h : IsQuasiIso 𝒜 dA ℬ dB θ)
    (hz : z ∈ 𝒜 0) {n : ℕ} {c : OddVariableExtension ℬ 1} (hc : c ∈ grade ℬ 1 n)
    (hdc : oddExtensionDifferential ℬ dB 1 (θ z) c = 0) :
    ∃ y ∈ grade 𝒜 1 n, oddExtensionDifferential 𝒜 dA 1 z y = 0 ∧
      ∃ c' ∈ grade ℬ 1 (n + 1), oddExtensionDifferential ℬ dB 1 (θ z) c' =
        c - DividedPowers.TateResolution.adjoinOneMap h.map_mem_grade y := by
  rw [mem_grade_one_iff] at hc
  replace hdc := congrArg (coefficients ℬ 1) hdc
  rw [oddExtensionDifferential_coefficients, map_zero, Prod.mk_eq_zero] at hdc
  set a' := (coefficients ℬ 1 c).1
  set b' := (coefficients ℬ 1 c).2
  have hθz := h.map_mem_grade 0 z hz
  obtain ⟨b, hb, hdb, w, hw, hdw⟩ := h.exists_map_add_differential_of_mem_shiftGrade hc.2 hdc.2
  have hwz := signRingHom_mul_mem_grade ℬ hθz hw
  have hθb : θ (signRingHom 𝒜 1 b * z) = signRingHom ℬ 1 (θ b) * θ z := by
    rw [map_mul, map_signRingHom h.map_mem_grade]
  have hbz := signRingHom_mul_mem_shiftGrade 𝒜 dA hz hb hdb
  obtain ⟨a₀, ha₀, hda₀⟩ := h.exists_differential_eq_of_mem_shiftGrade hbz.1 hbz.2
    (c := signRingHom ℬ 1 w * θ z - a') (sub_mem hwz hc.1) (by
      rw [map_sub, differential_signRingHom_mul ℬ dB hθz _, hdw, hθb,
        eq_neg_of_add_eq_zero_left hdc.1, map_sub, sub_mul]
      abel)
  obtain ⟨a₂, ha₂, hda₂, w₂, hw₂, hdw₂⟩ := h.exists_map_add_differential n
    (a' + θ a₀ - signRingHom ℬ 1 w * θ z)
    (sub_mem (add_mem hc.1 (h.map_mem_grade n a₀ ha₀)) hwz) (by
      rw [map_sub, map_add, differential_signRingHom_mul ℬ dB hθz _, ← h.map_differential, hda₀,
        hθb, hdw, eq_neg_of_add_eq_zero_left hdc.1, map_sub, sub_mul]
      abel)
  refine ⟨(coefficients 𝒜 1).symm (a₂ - a₀, b), (mem_grade_one_iff 𝒜).mpr ?_, ?_,
    (coefficients ℬ 1).symm (w₂, w), (mem_grade_one_iff ℬ).mpr ?_, ?_⟩
  · rw [LinearEquiv.apply_symm_apply]
    exact ⟨sub_mem ha₂ ha₀, hb⟩
  · apply (coefficients 𝒜 1).injective
    rw [oddExtensionDifferential_coefficients, LinearEquiv.apply_symm_apply, map_zero]
    exact Prod.ext (by simp [hda₂, hda₀]) hdb
  · rw [LinearEquiv.apply_symm_apply]
    exact ⟨hw₂, (mem_shiftGrade_iff_of_eq_add rfl).mpr hw⟩
  · apply (coefficients ℬ 1).injective
    rw [oddExtensionDifferential_coefficients, LinearEquiv.apply_symm_apply, map_sub,
      coefficients_adjoinOneMap, LinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ hdw
    change dB w₂ + signRingHom ℬ 1 w * θ z = a' - θ (a₂ - a₀)
    rw [hdw₂, map_sub]
    abel

/-- If $\theta : A \to B$ is a quasi-isomorphism and `z` has degree `0`, then
$A\langle y \mid \partial y = z\rangle \to B\langle y \mid \partial y = \theta(z)\rangle$ is a
quasi-isomorphism ([Avr98, Theorem 6.1.8, proof]). -/
theorem IsQuasiIso.adjoinOneMap (h : IsQuasiIso 𝒜 dA ℬ dB θ) (hz : z ∈ 𝒜 0) :
    IsQuasiIso (grade 𝒜 1) (oddExtensionDifferential 𝒜 dA 1 z) (grade ℬ 1)
      (oddExtensionDifferential ℬ dB 1 (θ z)) (adjoinOneMap h.map_mem_grade) where
  map_mem_grade n y hy := by
    rw [mem_grade_one_iff] at hy ⊢
    rw [coefficients_adjoinOneMap]
    refine ⟨h.map_mem_grade n _ hy.1, ?_⟩
    cases n with
    | zero =>
      have := hy.2
      rw [shiftGrade_of_lt 𝒜 1 one_pos, Submodule.mem_bot] at this
      rw [this, map_zero]
      exact zero_mem _
    | succ n =>
      exact (mem_shiftGrade_iff_of_eq_add rfl).mpr
        (h.map_mem_grade n _ ((mem_shiftGrade_iff_of_eq_add rfl).mp hy.2))
  map_differential y := by
    apply (coefficients ℬ 1).injective
    simp only [coefficients_adjoinOneMap, oddExtensionDifferential_coefficients, map_add, map_mul,
      h.map_differential, map_signRingHom h.map_mem_grade]
  exists_differential_eq _ _ hy hdy _ hc hdc :=
    h.exists_differential_eq_adjoinOneMap hz hy hdy hc hdc
  exists_map_add_differential _ _ hc hdc := h.exists_adjoinOneMap_add_differential hz hc hdc

/-! ### A regular element of degree zero -/

/-- The map $A\langle y\rangle \to B$, $a + b y \mapsto \theta(a)$, that sends the variable to
`0`. -/
def adjoinOneToQuotient (𝒜 : ℕ → Submodule Q A) [GradedAlgebra 𝒜] (θ : A →+* B) :
    OddVariableExtension 𝒜 1 →+* B where
  toFun y := θ (coefficients 𝒜 1 y).1
  map_one' := map_one θ
  map_mul' x y := by rw [coefficients_mul, map_mul]
  map_zero' := by simp
  map_add' x y := by simp

/-- The map $A\langle y\rangle \to B$ sends $a + b y$ to $\theta(a)$. -/
@[simp]
theorem adjoinOneToQuotient_apply (y : OddVariableExtension 𝒜 1) :
    adjoinOneToQuotient 𝒜 θ y = θ (coefficients 𝒜 1 y).1 :=
  rfl

/-- The map $A\langle y\rangle \to B$ extends $\theta$. -/
theorem adjoinOneToQuotient_inclusion (a : A) :
    adjoinOneToQuotient 𝒜 θ (inclusion 𝒜 1 a) = θ a := by
  rw [adjoinOneToQuotient_apply, coefficients_inclusion]

/-- The map $A\langle y\rangle \to B$ sends the variable to `0`. -/
theorem adjoinOneToQuotient_generator : adjoinOneToQuotient 𝒜 θ (generator 𝒜 1) = 0 := by
  rw [adjoinOneToQuotient_apply, coefficients_generator, map_zero]

/-- Let `z` be an element of degree `0`, a nonzerodivisor on every $A_n$, and let `a` be an element
of degree `n` with $\partial a \in z A$.  Then there is `v` of degree `n - 1` such that
$a + v y$ is a cycle of $A\langle y \mid \partial y = z\rangle$. -/
theorem exists_mem_shiftGrade_differential_add_eq_zero (hz : z ∈ 𝒜 0)
    (hreg : ∀ n, ∀ a ∈ 𝒜 n, a * z = 0 → a = 0) {n : ℕ} {a : A} (ha : a ∈ 𝒜 n)
    (haz : ∀ m, dA a ∈ 𝒜 m → ∃ c ∈ 𝒜 m, c * z = dA a) :
    ∃ v ∈ shiftGrade 𝒜 1 n, dA v = 0 ∧ dA a + signRingHom 𝒜 1 v * z = 0 := by
  cases n with
  | zero => exact ⟨0, zero_mem _, map_zero _, by
      simp [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := dA) ha]⟩
  | succ n =>
    obtain ⟨u, hu, huz⟩ := haz n (IsDifferentialGradedAlgebra.d_mem ha)
    have hdu : dA u = 0 := by
      cases n with
      | zero => exact IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := dA) hu
      | succ n =>
        refine hreg n _ (IsDifferentialGradedAlgebra.d_mem hu) ?_
        rw [← differential_mul_of_mem_grade_zero 𝒜 dA hz _, huz,
          IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) (d := dA)]
    refine ⟨-signRingHom 𝒜 1 u, (mem_shiftGrade_iff_of_eq_add rfl).mpr
      (neg_mem (signRingHom_mem 𝒜 1 _ hu)), ?_, ?_⟩
    · rw [map_neg, differential_signRingHom 𝒜 dA u, hdu, map_zero, neg_zero, neg_zero]
    · rw [map_neg, signRingHom_signRingHom, neg_mul, huz, add_neg_cancel]

/-- Let `z` be an element of degree `0`, a nonzerodivisor on every $A_n$, let $a + b y$ be a cycle
of degree `n` of $A\langle y \mid \partial y = z\rangle$, and let $u z = a - \partial a'$.  Then
$(-1)^{n-1} \partial u = -b$. -/
theorem signRingHom_differential_eq_neg (hz : z ∈ 𝒜 0)
    (hreg : ∀ n, ∀ a ∈ 𝒜 n, a * z = 0 → a = 0) {n : ℕ} {a b a' u : A} (hb : b ∈ shiftGrade 𝒜 1 n)
    (hab : dA a + signRingHom 𝒜 1 b * z = 0) (hu : u ∈ 𝒜 n) (huz : u * z = a - dA a') :
    signRingHom 𝒜 1 (dA u) = -b := by
  have h := congrArg dA huz
  rw [differential_mul_of_mem_grade_zero 𝒜 dA hz _, map_sub,
    IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) (d := dA), sub_zero,
    eq_neg_of_add_eq_zero_left hab, ← neg_mul, ← sub_eq_zero, ← sub_mul] at h
  cases n with
  | zero =>
    have h2 := hb
    rw [shiftGrade_of_lt 𝒜 1 one_pos, Submodule.mem_bot] at h2
    rw [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := dA) hu, h2, map_zero, neg_zero]
  | succ n =>
    have h2 := (mem_shiftGrade_iff_of_eq_add rfl).mp hb
    rw [sub_eq_zero.mp (hreg n _ (sub_mem (IsDifferentialGradedAlgebra.d_mem hu)
      (neg_mem (signRingHom_mem 𝒜 1 _ h2))) h), map_neg, signRingHom_signRingHom]

omit [GradedAlgebra ℬ] [IsDifferentialGradedAlgebra ℬ dB] in
/-- Under the hypotheses of `isQuasiIso_adjoinOneToQuotient`, a cycle of $A\langle y\rangle$ whose
image in `B` is a boundary is a boundary. -/
theorem exists_differential_eq_of_adjoinOneToQuotient (hz : z ∈ 𝒜 0)
    (hreg : ∀ n, ∀ a ∈ 𝒜 n, a * z = 0 → a = 0)
    (hθd : ∀ a, θ (dA a) = dB (θ a)) (hsurj : ∀ n, ∀ b ∈ ℬ n, ∃ a ∈ 𝒜 n, θ a = b)
    (hker : ∀ n, ∀ a ∈ 𝒜 n, θ a = 0 ↔ ∃ c ∈ 𝒜 n, c * z = a)
    {n : ℕ} {y : OddVariableExtension 𝒜 1} (hy : y ∈ grade 𝒜 1 n)
    (hdy : oddExtensionDifferential 𝒜 dA 1 z y = 0) {c : B} (hc : c ∈ ℬ (n + 1))
    (hdc : dB c = adjoinOneToQuotient 𝒜 θ y) :
    ∃ y' ∈ grade 𝒜 1 (n + 1), oddExtensionDifferential 𝒜 dA 1 z y' = y := by
  rw [mem_grade_one_iff] at hy
  replace hdy := congrArg (coefficients 𝒜 1) hdy
  rw [oddExtensionDifferential_coefficients, map_zero, Prod.mk_eq_zero] at hdy
  obtain ⟨a', ha', rfl⟩ := hsurj (n + 1) c hc
  have hda' := IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := dA) ha'
  obtain ⟨u, hu, huz⟩ := (hker n _ (sub_mem hy.1 hda')).mp
    (by rw [map_sub, hθd, hdc, adjoinOneToQuotient_apply, sub_self])
  have hdu := signRingHom_differential_eq_neg hz hreg hy.2 hdy.1 hu huz
  refine ⟨(coefficients 𝒜 1).symm (a', signRingHom 𝒜 1 u), (mem_grade_one_iff 𝒜).mpr ?_, ?_⟩
  · rw [LinearEquiv.apply_symm_apply]
    exact ⟨ha', (mem_shiftGrade_iff_of_eq_add rfl).mpr (signRingHom_mem 𝒜 1 _ hu)⟩
  · apply (coefficients 𝒜 1).injective
    rw [oddExtensionDifferential_coefficients, LinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · change dA a' + signRingHom 𝒜 1 (signRingHom 𝒜 1 u) * z = _
      rw [signRingHom_signRingHom, huz, add_sub_cancel]
    · change dA (signRingHom 𝒜 1 u) = _
      rw [differential_signRingHom 𝒜 dA u, hdu, neg_neg]

omit [GradedAlgebra ℬ] [IsDifferentialGradedAlgebra ℬ dB] in
/-- **Killing a regular element of degree zero** ([Avr98, Example 6.1.2]).  Let `z` be an element of
degree `0` of $A$, a nonzerodivisor on every $A_n$, and let $\theta : A \to B$ be a map of
differential graded algebras, surjective in every degree, whose kernel in degree `n` is $z A_n$.
Then $A\langle y \mid \partial y = z\rangle \to B$, $a + b y \mapsto \theta(a)$, is a
quasi-isomorphism. -/
theorem isQuasiIso_adjoinOneToQuotient (hz : z ∈ 𝒜 0)
    (hreg : ∀ n, ∀ a ∈ 𝒜 n, a * z = 0 → a = 0) (hθ : ∀ n, ∀ a ∈ 𝒜 n, θ a ∈ ℬ n)
    (hθd : ∀ a, θ (dA a) = dB (θ a)) (hsurj : ∀ n, ∀ b ∈ ℬ n, ∃ a ∈ 𝒜 n, θ a = b)
    (hker : ∀ n, ∀ a ∈ 𝒜 n, θ a = 0 ↔ ∃ c ∈ 𝒜 n, c * z = a) :
    IsQuasiIso (grade 𝒜 1) (oddExtensionDifferential 𝒜 dA 1 z) ℬ dB
      (adjoinOneToQuotient 𝒜 θ) := by
  have hθz : θ z = 0 := (hker 0 z hz).mpr ⟨1, SetLike.one_mem_graded 𝒜, one_mul z⟩
  refine ⟨fun n y hy ↦ hθ n _ ((mem_grade_one_iff 𝒜).mp hy).1, fun y ↦ ?_, ?_, ?_⟩
  · rw [adjoinOneToQuotient_apply, oddExtensionDifferential_coefficients, map_add, map_mul, hθz,
      mul_zero, add_zero, hθd, adjoinOneToQuotient_apply]
  · exact fun n y hy hdy c hc hdc ↦
      exists_differential_eq_of_adjoinOneToQuotient hz hreg hθd hsurj hker hy hdy hc hdc
  · intro n b hb hdb
    obtain ⟨a, ha, rfl⟩ := hsurj n b hb
    obtain ⟨v, hv, hdv, hav⟩ := exists_mem_shiftGrade_differential_add_eq_zero hz hreg ha
      fun m hm ↦ (hker m _ hm).mp ((hθd a).trans hdb)
    refine ⟨(coefficients 𝒜 1).symm (a, v), (mem_grade_one_iff 𝒜).mpr ?_, ?_, 0, zero_mem _, ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      exact ⟨ha, hv⟩
    · apply (coefficients 𝒜 1).injective
      rw [oddExtensionDifferential_coefficients, LinearEquiv.apply_symm_apply, map_zero]
      exact Prod.ext hav hdv
    · rw [map_zero, adjoinOneToQuotient_apply, LinearEquiv.apply_symm_apply, sub_self]

end DividedPowers.TateResolution
