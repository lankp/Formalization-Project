/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/PolynomialDifferential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the correspondence of derivations
and homomorphisms in a module of its own.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.SignRule

/-!
# Derivations and the extension by a variable of degree one

Let $A$ be a graded algebra with divided powers, $\sigma$ its sign automorphism and
$A\langle T \rangle$ the extension by a variable of degree $1$. A graded derivation $d$ of $A$ that
is compatible with the divided powers is the same as a homomorphism
$A \to A\langle T \rangle$ of graded algebras with divided powers that is the identity modulo $T$,
namely $x \mapsto x + \sigma(d(x))T$.

## Main definitions

* `DividedPowers.TateResolution.derivationAlgHom`: the homomorphism
  $x \mapsto \varphi(x) + \varphi(\sigma(d(x)))T$ of a homomorphism $\varphi$ and a derivation $d$.
* `DividedPowers.TateResolution.OddVariableExtension.fstAlgHom`: the homomorphism
  $a + bT \mapsto a$.

## Main results

* `DividedPowers.TateResolution.derivationAlgHom_mem_grade`,
  `DividedPowers.TateResolution.derivationAlgHom_dpow`: it preserves degrees and divided powers.
* `DividedPowers.TateResolution.exists_derivation_of_algHom`: the derivation of a homomorphism.

## References

* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
* [Stacks Project, Tag 09PM](https://stacks.math.columbia.edu/tag/09PM)
-/

@[expose] public noncomputable section

namespace DividedPowers.TateResolution

universe u v w

namespace OddVariableExtension

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The homomorphism $a + bT \mapsto a$. -/
def fstAlgHom : OddVariableExtension 𝒜 1 →ₐ[R] A :=
  AlgHom.ofLinearMap (LinearMap.fst R A A ∘ₗ (coefficients 𝒜 1).toLinearMap) rfl fun _ _ ↦ rfl

/-- The homomorphism `fstAlgHom` is the first coefficient. -/
@[simp]
theorem fstAlgHom_apply (x : OddVariableExtension 𝒜 1) :
    fstAlgHom 𝒜 x = (coefficients 𝒜 1 x).1 := rfl

omit [GradedAlgebra 𝒜] in
/-- The element $a + bT$ has degree $m + 1$ if and only if $a$ has degree $m + 1$ and $b$ degree
$m$. -/
theorem mem_grade_succ_iff_coefficients (m : ℕ) (x : OddVariableExtension 𝒜 1) :
    x ∈ grade 𝒜 1 (m + 1) ↔
      (coefficients 𝒜 1 x).1 ∈ 𝒜 (m + 1) ∧ (coefficients 𝒜 1 x).2 ∈ 𝒜 m := by
  rw [mem_grade_coefficients_iff, ite_eq_left (Nat.le_add_left 1 m), Nat.add_sub_cancel]

omit [GradedAlgebra 𝒜] in
/-- The element $a + bT$ has degree $0$ if and only if $a$ has degree $0$ and $b = 0$. -/
theorem mem_grade_zero_iff_coefficients (x : OddVariableExtension 𝒜 1) :
    x ∈ grade 𝒜 1 0 ↔ (coefficients 𝒜 1 x).1 ∈ 𝒜 0 ∧ (coefficients 𝒜 1 x).2 = 0 := by
  rw [mem_grade_coefficients_iff, ite_eq_right one_pos.not_ge, Submodule.mem_bot]

/-- The homomorphism $a + bT \mapsto a$ preserves degrees. -/
theorem fstAlgHom_mem (m : ℕ) (x : OddVariableExtension 𝒜 1) (hx : x ∈ grade 𝒜 1 m) :
    fstAlgHom 𝒜 x ∈ 𝒜 m :=
  ((mem_grade_coefficients_iff 𝒜 1 m x).1 hx).1

/-- If $a + bT$ lies in the positive even part, then $b$ lies in the odd part. -/
theorem coefficients_snd_mem_oddPart {x : OddVariableExtension 𝒜 1}
    (hx : x ∈ positiveEvenPart (grade 𝒜 1)) : (coefficients 𝒜 1 x).2 ∈ oddPart 𝒜 := by
  induction hx using Submodule.iSup_induction' with
  | mem k x hx =>
    exact Submodule.mem_iSup_of_mem k ((mem_grade_succ_iff_coefficients 𝒜 (2 * k + 1) x).1 hx).2
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy

variable [IsStrictlyGradedComm 𝒜] (γ : DividedPowerStructure 𝒜)

/-- The formula $\gamma_n(a + bT) = \gamma_n(a) + \gamma_{n - 1}(a)bT$ for $n > 0$. -/
theorem coefficients_dpow {n : ℕ} (hn : n ≠ 0) {x : OddVariableExtension 𝒜 1}
    (hx : x ∈ positiveEvenPart (grade 𝒜 1)) :
    coefficients 𝒜 1 ((oddVariableDividedPowerStructure 𝒜 γ 1 one_pos odd_one).dpow n x) =
      (γ.dpow n (coefficients 𝒜 1 x).1,
        γ.dpow (n - 1) (coefficients 𝒜 1 x).1 * (coefficients 𝒜 1 x).2) := by
  have h := oddVariableDividedPowerStructure_dpow 𝒜 γ 1 one_pos odd_one n hn _ _
    (ringHom_mem_positiveEvenPart (grade 𝒜 1) 𝒜 (fstAlgHom 𝒜) (fstAlgHom_mem 𝒜) hx)
    (coefficients_snd_mem_oddPart 𝒜 hx)
  have hx' : inclusion 𝒜 1 (fstAlgHom 𝒜 x) + inclusion 𝒜 1 (coefficients 𝒜 1 x).2 *
      generator 𝒜 1 = x := inclusion_fst_add_inclusion_snd_mul_generator 𝒜 1 x
  rw [hx'] at h
  rw [h]
  simp

/-- The homomorphism $a + bT \mapsto a$ preserves divided powers. -/
theorem fstAlgHom_dpow (n : ℕ) (x : OddVariableExtension 𝒜 1)
    (hx : x ∈ positiveEvenPart (grade 𝒜 1)) :
    γ.dpow n (fstAlgHom 𝒜 x) =
      fstAlgHom 𝒜 ((oddVariableDividedPowerStructure 𝒜 γ 1 one_pos odd_one).dpow n x) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [DividedPowerStructure.dpow_zero _ hx, map_one, γ.dpow_zero
      (ringHom_mem_positiveEvenPart (grade 𝒜 1) 𝒜 (fstAlgHom 𝒜) (fstAlgHom_mem 𝒜) hx)]
  · rw [fstAlgHom_apply, fstAlgHom_apply, coefficients_dpow 𝒜 γ hn hx]

end OddVariableExtension

open OddVariableExtension

section Hom

variable {R : Type u} {A : Type v} {C : Type w} [CommRing R] [Ring A] [Algebra R A] [Ring C]
  [Algebra R C] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (𝒞 : ℕ → Submodule R C)
  [GradedAlgebra 𝒞] (φ : A →ₐ[R] C) (hφ : ∀ (m : ℕ) (a : A), a ∈ 𝒜 m → φ a ∈ 𝒞 m)
  (d : A →ₗ[R] A) [IsGradedDerivation 𝒜 d]

/-- The homomorphism $x \mapsto \varphi(x) + \varphi(\sigma(d(x)))T$ for a homomorphism
$\varphi \colon A \to C$ of graded algebras and a graded derivation $d$ of $A$. -/
def derivationAlgHom : A →ₐ[R] OddVariableExtension 𝒞 1 :=
  AlgHom.ofLinearMap ((coefficients 𝒞 1).symm.toLinearMap ∘ₗ φ.toLinearMap.prod
    (φ.toLinearMap ∘ₗ gradingSignLinearMap 𝒜 1 ∘ₗ d))
    ((coefficients 𝒞 1).injective (Prod.ext (map_one φ) (by
      change φ (signRingHom 𝒜 1 (d 1)) = 0
      rw [IsGradedDerivation.map_one_eq_zero 𝒜 d, map_zero, map_zero])))
    fun a b ↦ (coefficients 𝒞 1).injective (Prod.ext (map_mul φ a b) (by
      change φ (signRingHom 𝒜 1 (d (a * b))) = φ a * φ (signRingHom 𝒜 1 (d b)) +
        φ (signRingHom 𝒜 1 (d a)) * signRingHom 𝒞 1 (φ b)
      rw [differential_mul_sign 𝒜 d, ← algHom_signRingHom 𝒜 𝒞 φ hφ, map_add, map_mul, map_mul,
        signRingHom_involutive 𝒜 1 a, map_add, map_mul, map_mul, add_comm]))

/-- The coefficients of `derivationAlgHom`. -/
theorem coefficients_derivationAlgHom (a : A) :
    coefficients 𝒞 1 (derivationAlgHom 𝒜 𝒞 φ hφ d a) = (φ a, φ (signRingHom 𝒜 1 (d a))) := rfl

/-- The homomorphism `derivationAlgHom` preserves degrees. -/
theorem derivationAlgHom_mem_grade (m : ℕ) (a : A) (ha : a ∈ 𝒜 m) :
    derivationAlgHom 𝒜 𝒞 φ hφ d a ∈ grade 𝒞 1 m := by
  cases m with
  | zero =>
    refine (mem_grade_zero_iff_coefficients 𝒞 _).2 ⟨hφ 0 a ha, ?_⟩
    rw [coefficients_derivationAlgHom, IsGradedDerivation.d_grade_zero (𝒜 := 𝒜) ha, map_zero,
      map_zero]
  | succ m =>
    exact (mem_grade_succ_iff_coefficients 𝒞 m _).2 ⟨hφ _ a ha,
      hφ _ _ (signRingHom_mem 𝒜 1 m (IsGradedDerivation.d_mem ha))⟩

/-- If $\varphi$ preserves divided powers and $d$ is compatible with them, then `derivationAlgHom`
preserves divided powers. -/
theorem derivationAlgHom_dpow [IsStrictlyGradedComm 𝒜] [IsStrictlyGradedComm 𝒞]
    (γ : DividedPowerStructure 𝒜) (δ : DividedPowerStructure 𝒞) [IsCompatibleWithDifferential γ d]
    (hdp : ∀ (n : ℕ) (a : A), a ∈ positiveEvenPart 𝒜 → δ.dpow n (φ a) = φ (γ.dpow n a))
    (n : ℕ) (a : A) (ha : a ∈ positiveEvenPart 𝒜) :
    (oddVariableDividedPowerStructure 𝒞 δ 1 one_pos odd_one).dpow n
      (derivationAlgHom 𝒜 𝒞 φ hφ d a) = derivationAlgHom 𝒜 𝒞 φ hφ d (γ.dpow n a) := by
  have hpos := ringHom_mem_positiveEvenPart 𝒜 (grade 𝒞 1) (derivationAlgHom 𝒜 𝒞 φ hφ d)
    (derivationAlgHom_mem_grade 𝒜 𝒞 φ hφ d) ha
  rcases eq_or_ne n 0 with rfl | hn
  · rw [DividedPowerStructure.dpow_zero _ hpos, γ.dpow_zero ha, map_one]
  · refine (coefficients 𝒞 1).injective ((coefficients_dpow 𝒞 δ hn hpos).trans ?_)
    rw [coefficients_derivationAlgHom, coefficients_derivationAlgHom, hdp n a ha,
      hdp (n - 1) a ha, IsCompatibleWithDifferential.d_dpow (γ := γ) hn ha, map_mul,
      signRingHom_eq_self_evenPart 𝒜 (dpow_mem_evenPart 𝒜 γ _ ha), ← map_mul,
      evenPart_mul_comm 𝒜 (dpow_mem_evenPart 𝒜 γ _ ha)]

end Hom

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]

/-- Let $g \colon A \to A\langle T \rangle$ with $g(x) = x + b(x)T$ be a homomorphism of graded
algebras with divided powers. Then $d(x) = \sigma(b(x))$ is a graded derivation that is compatible
with the divided powers. -/
theorem exists_derivation_of_algHom (γ : DividedPowerStructure 𝒜)
    (g : A →ₐ[R] OddVariableExtension 𝒜 1) (hg : ∀ (m : ℕ) (a : A), a ∈ 𝒜 m → g a ∈ grade 𝒜 1 m)
    (hdp : ∀ (n : ℕ) (a : A), a ∈ positiveEvenPart 𝒜 →
      (oddVariableDividedPowerStructure 𝒜 γ 1 one_pos odd_one).dpow n (g a) = g (γ.dpow n a))
    (hfst : (fstAlgHom 𝒜).comp g = AlgHom.id R A) :
    ∃ d : A →ₗ[R] A, IsGradedDerivation 𝒜 d ∧ IsCompatibleWithDifferential γ d ∧
      ∀ a, d a = signRingHom 𝒜 1 (coefficients 𝒜 1 (g a)).2 := by
  have h (a : A) : (coefficients 𝒜 1 (g a)).1 = a := DFunLike.congr_fun hfst a
  refine ⟨gradingSignLinearMap 𝒜 1 ∘ₗ LinearMap.snd R A A ∘ₗ (coefficients 𝒜 1).toLinearMap ∘ₗ
    g.toLinearMap, ⟨fun {a} ha ↦ ?_, fun {m a} ha ↦ ?_, fun {i j a b} ha _ ↦ ?_⟩,
    ⟨fun {n a} hn ha ↦ ?_⟩, fun a ↦ rfl⟩
  · change signRingHom 𝒜 1 (coefficients 𝒜 1 (g a)).2 = 0
    rw [((mem_grade_zero_iff_coefficients 𝒜 _).1 (hg 0 a ha)).2, map_zero]
  · exact signRingHom_mem 𝒜 1 m ((mem_grade_succ_iff_coefficients 𝒜 m _).1 (hg _ a ha)).2
  · change signRingHom 𝒜 1 (coefficients 𝒜 1 (g (a * b))).2 =
      signRingHom 𝒜 1 (coefficients 𝒜 1 (g a)).2 * b +
        (-1 : R) ^ i • (a * signRingHom 𝒜 1 (coefficients 𝒜 1 (g b)).2)
    have hb : signRingHom 𝒜 1 (signRingEquiv 𝒜 1 b) = b := signRingHom_involutive 𝒜 1 b
    rw [map_mul, coefficients_mul, h, h, map_add, map_mul, map_mul, hb,
      signRingHom_one_of_mem 𝒜 ha, smul_mul_assoc, add_comm]
  · change signRingHom 𝒜 1 (coefficients 𝒜 1 (g (γ.dpow n a))).2 =
      signRingHom 𝒜 1 (coefficients 𝒜 1 (g a)).2 * γ.dpow (n - 1) a
    have he := dpow_mem_evenPart 𝒜 γ (n - 1) ha
    rw [← hdp n a ha, coefficients_dpow 𝒜 γ hn (ringHom_mem_positiveEvenPart 𝒜 _ g hg ha), h,
      map_mul, signRingHom_eq_self_evenPart 𝒜 he, evenPart_mul_comm 𝒜 he]

end DividedPowers.TateResolution
