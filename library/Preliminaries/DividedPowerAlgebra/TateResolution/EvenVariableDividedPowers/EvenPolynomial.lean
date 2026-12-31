/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/EvenVariableDividedPowers/EvenPolynomial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.Polynomial.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.Basic
import all Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.Basic

/-!
# The even part of the algebra with an even variable as a divided power polynomial algebra

Let $A$ be strictly graded-commutative with divided powers on its positive even part, and $A_+$
its even part. The even part of $A\langle T \rangle$, for $T$ of even degree $d > 0$, is
$A_+\langle T \rangle$, which is the divided power polynomial algebra over $A_+$ in one variable.
The positive even part corresponds to the ideal with the canonical divided powers.

## Main definitions

* `DividedPowers.TateResolution.evenPolynomialDPARingEquiv`: $B\langle T \rangle$ is the divided
  power polynomial algebra over $B$.

## Main results

* `DividedPowers.TateResolution.evenPolynomialDPAEquiv_monomial`: the isomorphism on $b T^{(n)}$.
* `DividedPowers.TateResolution.dividedPowerPolynomialIdeal_mem_iff_augmentation_mem`: an element
  is in the ideal of an ideal $I$ if and only if its constant term is in $I$.

## References

* [Stacks Project, Tag 07H5](https://stacks.math.columbia.edu/tag/07H5)
* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

section Structure

open scoped BigOperators

variable {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]

open EvenVariableAlgebra

/-- The elements of $B\langle T \rangle$ are the finitely supported families of coefficients. -/
def coefficientLinearEquiv (B : Type*) [CommRing B] :
    EvenVariableAlgebra B ≃ₗ[B] (ℕ →₀ B) where
  toFun := EvenVariableAlgebra.coeff
  invFun := EvenVariableAlgebra.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := EvenVariableAlgebra.coeff_add
  map_smul' := EvenVariableAlgebra.coeff_smul

/-- The basis of the $T^{(n)}$ of $B\langle T \rangle$. -/
noncomputable def evenPolynomialBasis (B : Type*) [CommRing B] :
    Module.Basis ℕ B (EvenVariableAlgebra B) :=
  (Finsupp.basisSingleOne : Module.Basis ℕ B (ℕ →₀ B)).map
    (coefficientLinearEquiv B).symm

/-- The basis of the $x^{[n]}$ of the divided power polynomial algebra in one variable $x$. -/
noncomputable def dividedPowerPolynomialBasis (B : Type*) [CommRing B] :
    Module.Basis ℕ B (DividedPowerAlgebra B (Unit →₀ B)) :=
  (_root_.DividedPowers.dividedPowerPolynomialMonomialBasis B Unit).reindex (Finsupp.uniqueEquiv ())

/-- The linear isomorphism between $B\langle T \rangle$ and the divided power polynomial algebra
with $T^{(n)} \mapsto x^{[n]}$. -/
noncomputable def evenPolynomialDPAEquiv (B : Type*) [CommRing B] :
    EvenVariableAlgebra B ≃ₗ[B] DividedPowerAlgebra B (Unit →₀ B) :=
  (evenPolynomialBasis B).equiv (dividedPowerPolynomialBasis B) (Equiv.refl ℕ)

/-- The $n$-th element of the basis is $T^{(n)}$. -/
theorem evenPolynomialBasis_apply (B : Type*) [CommRing B] (n : ℕ) :
    evenPolynomialBasis B n = EvenVariableAlgebra.monomial n (1 : B) := rfl

/-- The $n$-th element of the basis is $x^{[n]}$. -/
theorem dividedPowerPolynomialBasis_apply (B : Type*) [CommRing B] (n : ℕ) :
    dividedPowerPolynomialBasis B n =
      DividedPowerAlgebra.dp B n (Finsupp.single () (1 : B)) := by
  rw [dividedPowerPolynomialBasis, Module.Basis.reindex_apply,
    _root_.DividedPowers.dividedPowerPolynomialMonomialBasis_apply,
    _root_.DividedPowers.dividedPowerPolynomialMonomial]
  exact Finsupp.prod_single_index DividedPowerAlgebra.dp_zero

/-- The isomorphism sends $T^{(n)}$ to $x^{[n]}$. -/
theorem evenPolynomialDPAEquiv_basis (B : Type*) [CommRing B] (n : ℕ) :
    evenPolynomialDPAEquiv B (EvenVariableAlgebra.monomial n (1 : B)) =
      DividedPowerAlgebra.dp B n (Finsupp.single () (1 : B)) := by
  rw [← evenPolynomialBasis_apply, evenPolynomialDPAEquiv]
  rw [Module.Basis.equiv_apply]
  exact dividedPowerPolynomialBasis_apply B n

/-- The isomorphism sends $a T^{(n)}$ to $a x^{[n]}$. -/
theorem evenPolynomialDPAEquiv_monomial (B : Type*) [CommRing B]
    (n : ℕ) (a : B) :
    evenPolynomialDPAEquiv B (EvenVariableAlgebra.monomial n a) =
      algebraMap B (DividedPowerAlgebra B (Unit →₀ B)) a *
        DividedPowerAlgebra.dp B n (Finsupp.single () (1 : B)) := by
  have hmono : EvenVariableAlgebra.monomial n a =
      a • EvenVariableAlgebra.monomial n (1 : B) := by
    simp [EvenVariableAlgebra.smul_monomial]
  rw [hmono, map_smul, evenPolynomialDPAEquiv_basis]
  simp [Algebra.smul_def]

/-- The augmentation is the constant coefficient. -/
theorem augmentation_evenPolynomialDPAEquiv
    (B : Type*) [CommRing B] (x : EvenVariableAlgebra B) :
    DividedPowerAlgebra.augmentation B (Unit →₀ B)
      (evenPolynomialDPAEquiv B x) = x.coeff 0 := by
  induction x using EvenVariableAlgebra.induction_on with
  | zero => simp
  | add n a x ih =>
      rw [map_add, map_add, ih,
        evenPolynomialDPAEquiv_monomial,
        map_mul, DividedPowerAlgebra.augmentation_dp]
      simp [EvenVariableAlgebra.coeff_add, Finsupp.single_apply]

/-- An element is in $I B\langle x \rangle + B\langle x \rangle_+$ if and only if its augmentation
is in $I$. -/
theorem dividedPowerPolynomialIdeal_mem_iff_augmentation_mem
    (B : Type*) [CommRing B] (I : Ideal B)
    (y : DividedPowerAlgebra B (Unit →₀ B)) :
    y ∈ dividedPowerPolynomialIdeal I Unit ↔
      DividedPowerAlgebra.augmentation B (Unit →₀ B) y ∈ I := by
  let ε : DividedPowerAlgebra B (Unit →₀ B) →+* B :=
    (DividedPowerAlgebra.augmentation B (Unit →₀ B)).toRingHom
  have hε : ε.comp (algebraMap B _) = RingHom.id B :=
    RingHom.ext (DividedPowerAlgebra.augmentation B (Unit →₀ B)).commutes
  have hsurj : Function.Surjective ε := fun b ↦ ⟨algebraMap B _ b, RingHom.congr_fun hε b⟩
  have h := Ideal.comap_map_of_surjective ε hsurj (I.map (algebraMap B _))
  rw [Ideal.map_map, hε, Ideal.map_id] at h
  exact (SetLike.ext_iff.mp h y).symm

/-- Induction in two elements of $B\langle T \rangle$: a relation that is additive in each of them
and holds for monomials holds. -/
theorem evenVariable_induction_two {B : Type*} [Ring B]
    {P : EvenVariableAlgebra B → EvenVariableAlgebra B → Prop}
    (zero_left : ∀ y, P 0 y) (zero_right : ∀ x, P x 0)
    (add_left : ∀ x x' y, P x y → P x' y → P (x + x') y)
    (add_right : ∀ x y y', P x y → P x y' → P x (y + y'))
    (monomial : ∀ n a m b, P (EvenVariableAlgebra.monomial n a) (EvenVariableAlgebra.monomial m b))
    (x y : EvenVariableAlgebra B) : P x y := by
  induction x using EvenVariableAlgebra.induction_on with
  | zero => exact zero_left y
  | add n a x hx =>
      refine add_left _ _ _ ?_ hx
      clear hx
      induction y using EvenVariableAlgebra.induction_on with
      | zero => exact zero_right _
      | add m b y hy => exact add_right _ _ _ (monomial n a m b) hy

/-- The isomorphism is multiplicative on monomials. -/
theorem evenPolynomialDPAEquiv_map_monomial_mul (B : Type*) [CommRing B]
    (n m : ℕ) (a b : B) :
    evenPolynomialDPAEquiv B
        (EvenVariableAlgebra.monomial n a * EvenVariableAlgebra.monomial m b) =
    evenPolynomialDPAEquiv B (EvenVariableAlgebra.monomial n a) *
        evenPolynomialDPAEquiv B (EvenVariableAlgebra.monomial m b) := by
  rw [EvenVariableAlgebra.monomial_mul_monomial,
    evenPolynomialDPAEquiv_monomial, evenPolynomialDPAEquiv_monomial,
    evenPolynomialDPAEquiv_monomial]
  let D := DividedPowerAlgebra B (Unit →₀ B)
  let t := Finsupp.single () (1 : B)
  have hdp : DividedPowerAlgebra.dp B n t * DividedPowerAlgebra.dp B m t =
      (Nat.choose (n + m) n : D) * DividedPowerAlgebra.dp B (n + m) t := by
    simpa [D, t, Algebra.smul_def] using
      (DividedPowerAlgebra.dp_mul (R := B) (n := n) (p := m) (m := t))
  calc
    algebraMap B D (Nat.choose (n + m) n • (a * b)) *
        DividedPowerAlgebra.dp B (n + m) t =
        (algebraMap B D a * algebraMap B D b) *
          ((Nat.choose (n + m) n : D) *
            DividedPowerAlgebra.dp B (n + m) t) := by
      simp [D, Algebra.smul_def, map_mul, mul_comm, mul_left_comm, mul_assoc]
    _ = (algebraMap B D a * algebraMap B D b) *
          (DividedPowerAlgebra.dp B n t * DividedPowerAlgebra.dp B m t) := by
      rw [← hdp]
    _ = algebraMap B D a * DividedPowerAlgebra.dp B n t *
          (algebraMap B D b * DividedPowerAlgebra.dp B m t) := by ring

/-- The isomorphism is multiplicative. -/
theorem evenPolynomialDPAEquiv_map_mul (B : Type*) [CommRing B]
    (x y : EvenVariableAlgebra B) :
    evenPolynomialDPAEquiv B (x * y) = evenPolynomialDPAEquiv B x *
      evenPolynomialDPAEquiv B y := by
  induction x, y using evenVariable_induction_two with
  | zero_left y => simp
  | zero_right x => simp
  | add_left x x' y hx hx' => simp [add_mul, hx, hx']
  | add_right x y y' hy hy' => simp [mul_add, hy, hy']
  | monomial n a m b => exact evenPolynomialDPAEquiv_map_monomial_mul B n m a b

/-- The ring isomorphism between $B\langle T \rangle$ and the divided power polynomial algebra in
one variable. -/
noncomputable def evenPolynomialDPARingEquiv (B : Type*) [CommRing B] :
    EvenVariableAlgebra B ≃+* DividedPowerAlgebra B (Unit →₀ B) where
  toFun := evenPolynomialDPAEquiv B
  invFun := (evenPolynomialDPAEquiv B).symm
  left_inv := (evenPolynomialDPAEquiv B).left_inv
  right_inv := (evenPolynomialDPAEquiv B).right_inv
  map_mul' := evenPolynomialDPAEquiv_map_mul B
  map_add' := map_add (evenPolynomialDPAEquiv B)

/-- For a commutative ring $B$ the algebra $B\langle T \rangle$ is commutative. -/
theorem evenPolynomial_mul_comm (B : Type*) [CommRing B]
    (x y : EvenVariableAlgebra B) : x * y = y * x := by
  induction x, y using evenVariable_induction_two with
  | zero_left y => simp
  | zero_right x => simp
  | add_left x x' y hx hx' => rw [add_mul, mul_add, hx, hx']
  | add_right x y y' hy hy' => rw [add_mul, mul_add, hy, hy']
  | monomial n a m b =>
      rw [EvenVariableAlgebra.monomial_mul_monomial,
        EvenVariableAlgebra.monomial_mul_monomial, Nat.add_comm m n, Nat.choose_symm_add]
      simp [mul_comm]

/-- For a commutative ring $B$ the ring $B\langle T \rangle$ is commutative. -/
noncomputable instance evenPolynomialCommRing (B : Type*) [CommRing B] :
    CommRing (EvenVariableAlgebra B) :=
  { (inferInstance : Ring (EvenVariableAlgebra B)) with
    mul_comm := evenPolynomial_mul_comm B }

private abbrev coefficientDividedPowerRing
    (γ : DividedPowerStructure 𝒜) : DividedPowerRing :=
  .of (evenSubalgebra 𝒜) (positiveEvenIdeal 𝒜) (baseDividedPowers γ)

private noncomputable def canonicalEvenPolynomialDividedPowers
    (γ : DividedPowerStructure 𝒜) :
    DividedPowers
      (dividedPowerPolynomialIdeal
        (coefficientDividedPowerRing γ).ideal Unit) :=
  dividedPowerPolynomialDividedPowers
    (coefficientDividedPowerRing γ) Unit

omit [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] in
private theorem evenPart_coeff_mem
    (d : ℕ) [Fact (Even d)] (x : EvenVariableAlgebra A)
    (hx : x ∈ evenPart (EvenVariableAlgebra.grade 𝒜 d)) (i : ℕ) :
    x.coeff i ∈ evenPart 𝒜 := by
  change x ∈ (⨆ k : ℕ, EvenVariableAlgebra.grade 𝒜 d (2 * k)) at hx
  rw [Submodule.iSup_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      have hcoeff := (EvenVariableAlgebra.mem_grade_iff 𝒜 d (2 * k) x).mp hk i
      by_cases hle : i * d ≤ 2 * k
      · have hcoeff' : x.coeff i ∈ 𝒜 (2 * k - i * d) := by
          simpa [hle] using hcoeff
        have hd : Even d := Fact.out
        rcases hd with ⟨q, hq⟩
        have hid : i * d = 2 * (i * q) := by rw [hq]; ring
        have hdegree : 2 * k - i * d = 2 * (k - i * q) := by
          rw [hid]
          lia
        exact Submodule.mem_iSup_of_mem (k - i * q) (by rw [← hdegree]; exact hcoeff')
      · have hzero : x.coeff i = 0 := by
          have : x.coeff i ∈ (⊥ : Submodule R A) := by simpa [hle] using hcoeff
          simpa using this
        rw [hzero]
        exact (evenPart 𝒜).zero_mem
  | zero => exact (evenPart 𝒜).zero_mem
  | add x y hx hy ihx ihy =>
      rw [EvenVariableAlgebra.coeff_add]
      exact (evenPart 𝒜).add_mem ihx ihy
  | smul r x hx ih =>
      rw [EvenVariableAlgebra.coeff_smul]
      exact (evenPart 𝒜).smul_mem r ih

omit [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] in
private theorem positiveEvenPart_constant_coeff_mem
    (d : ℕ) (x : EvenVariableAlgebra A)
    (hx : x ∈ positiveEvenPart (EvenVariableAlgebra.grade 𝒜 d)) :
    x.coeff 0 ∈ positiveEvenPart 𝒜 := by
  change x ∈ (⨆ k : ℕ, EvenVariableAlgebra.grade 𝒜 d (2 * (k + 1))) at hx
  rw [Submodule.iSup_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      have hcoeff := (EvenVariableAlgebra.mem_grade_iff 𝒜 d (2 * (k + 1)) x).mp hk 0
      exact Submodule.mem_iSup_of_mem k (by simpa using hcoeff)
  | zero => exact (positiveEvenPart 𝒜).zero_mem
  | add x y hx hy ihx ihy =>
      rw [EvenVariableAlgebra.coeff_add]
      exact (positiveEvenPart 𝒜).add_mem ihx ihy
  | smul r x hx ih =>
      rw [EvenVariableAlgebra.coeff_smul]
      exact (positiveEvenPart 𝒜).smul_mem r ih

private noncomputable def evenPolynomialToExtensionFun
    (x : EvenVariableAlgebra (evenSubalgebra 𝒜)) : EvenVariableAlgebra A :=
  ⟨Finsupp.mapRange (fun b : evenSubalgebra 𝒜 ↦ (b : A)) (by simp) x.coeff⟩

private theorem evenPolynomialToExtensionFun_add
    (x y : EvenVariableAlgebra (evenSubalgebra 𝒜)) :
    evenPolynomialToExtensionFun (x + y) =
      evenPolynomialToExtensionFun x + evenPolynomialToExtensionFun y := by
  apply EvenVariableAlgebra.ext
  ext i
  simp [evenPolynomialToExtensionFun, Finsupp.mapRange_apply,
    EvenVariableAlgebra.coeff_add]

private theorem evenPolynomialToExtensionFun_zero :
    evenPolynomialToExtensionFun (0 : EvenVariableAlgebra (evenSubalgebra 𝒜)) = 0 := by
  apply EvenVariableAlgebra.ext
  simp [evenPolynomialToExtensionFun]

omit [IsStrictlyGradedComm 𝒜] in
private theorem evenPolynomialToExtension_monomial (n : ℕ) (a : evenSubalgebra 𝒜) :
    evenPolynomialToExtensionFun (EvenVariableAlgebra.monomial n a) =
      EvenVariableAlgebra.monomial n (a : A) := by
  apply EvenVariableAlgebra.ext
  ext i
  simp [evenPolynomialToExtensionFun, EvenVariableAlgebra.monomial,
    Finsupp.mapRange_single]

omit [IsStrictlyGradedComm 𝒜] in
private theorem evenPolynomialToExtension_map_monomial_mul
    (n m : ℕ) (a b : evenSubalgebra 𝒜) :
    evenPolynomialToExtensionFun
        (EvenVariableAlgebra.monomial n a * EvenVariableAlgebra.monomial m b) =
      evenPolynomialToExtensionFun (EvenVariableAlgebra.monomial n a) *
        evenPolynomialToExtensionFun (EvenVariableAlgebra.monomial m b) := by
  rw [EvenVariableAlgebra.monomial_mul_monomial,
    evenPolynomialToExtension_monomial, evenPolynomialToExtension_monomial,
    evenPolynomialToExtension_monomial]
  simp [EvenVariableAlgebra.monomial_mul_monomial, Subalgebra.coe_mul]

private theorem evenPolynomialToExtension_map_mul
    (x y : EvenVariableAlgebra (evenSubalgebra 𝒜)) :
    evenPolynomialToExtensionFun (x * y) =
      evenPolynomialToExtensionFun x * evenPolynomialToExtensionFun y := by
  induction x, y using evenVariable_induction_two with
  | zero_left y => simp [evenPolynomialToExtensionFun_zero]
  | zero_right x => simp [evenPolynomialToExtensionFun_zero]
  | add_left x x' y hx hx' => simp [add_mul, evenPolynomialToExtensionFun_add, hx, hx']
  | add_right x y y' hy hy' => simp [mul_add, evenPolynomialToExtensionFun_add, hy, hy']
  | monomial n a m b => exact evenPolynomialToExtension_map_monomial_mul n m a b

private noncomputable def evenPolynomialToExtension :
    EvenVariableAlgebra (evenSubalgebra 𝒜) →+* EvenVariableAlgebra A where
  toFun := evenPolynomialToExtensionFun
  map_zero' := by
    apply EvenVariableAlgebra.ext
    ext i
    simp [evenPolynomialToExtensionFun]
  map_add' := evenPolynomialToExtensionFun_add
  map_one' := evenPolynomialToExtension_monomial 0 1
  map_mul' := evenPolynomialToExtension_map_mul

private theorem monomial_mem_of_mem_iSup (n : ℕ) (M : ℕ → Submodule R A)
    (N : Submodule R (EvenVariableAlgebra A))
    (h : ∀ k, ∀ a ∈ M k, EvenVariableAlgebra.monomial n a ∈ N) {a : A} (ha : a ∈ ⨆ k, M k) :
    EvenVariableAlgebra.monomial n a ∈ N :=
  (iSup_le fun k a ha ↦ h k a ha : (⨆ k, M k) ≤ N.comap (EvenVariableAlgebra.monomialLinearMap n))
    ha

omit [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] in
private theorem evenPolynomial_monomial_mem_evenPart
    (d : ℕ) [Fact (Even d)] (n : ℕ) {a : A} (ha : a ∈ evenPart 𝒜) :
    EvenVariableAlgebra.monomial n a ∈
      evenPart (EvenVariableAlgebra.grade 𝒜 d) := by
  change a ∈ (⨆ k : ℕ, 𝒜 (2 * k)) at ha
  refine monomial_mem_of_mem_iSup n _ _ (fun k a hk ↦ ?_) ha
  obtain ⟨q, hq⟩ := Fact.out (p := Even d)
  have hdegree : 2 * k + n * d = 2 * (k + n * q) := by
    rw [hq]
    ring
  apply Submodule.mem_iSup_of_mem (k + n * q)
  simpa only [hdegree] using EvenVariableAlgebra.monomial_mem_grade 𝒜 d n (2 * k) hk

omit [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] in
private theorem evenPart_mem_of_coeff_even
    (d : ℕ) [Fact (Even d)] (x : EvenVariableAlgebra A)
    (hx : ∀ i, x.coeff i ∈ evenPart 𝒜) :
    x ∈ evenPart (EvenVariableAlgebra.grade 𝒜 d) := by
  rw [← EvenVariableAlgebra.sum_monomial x]
  apply Submodule.sum_mem
  intro i hi
  exact evenPolynomial_monomial_mem_evenPart d i (hx i)

omit [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] in
private theorem evenPolynomial_monomial_mem_positiveEvenPart
    (d : ℕ) [Fact (Even d)] (hd : 0 < d) (n : ℕ) {a : A}
    (haEven : a ∈ evenPart 𝒜)
    (hzeroBase : n = 0 → a ∈ positiveEvenPart 𝒜) :
    EvenVariableAlgebra.monomial n a ∈
      positiveEvenPart (EvenVariableAlgebra.grade 𝒜 d) := by
  by_cases hn : n = 0
  · subst n
    have hpos := hzeroBase rfl
    change a ∈ (⨆ k : ℕ, 𝒜 (2 * (k + 1))) at hpos
    refine monomial_mem_of_mem_iSup 0 _ _ (fun k a hk ↦ ?_) hpos
    apply Submodule.mem_iSup_of_mem k
    simpa using EvenVariableAlgebra.monomial_mem_grade 𝒜 d 0 (2 * (k + 1)) hk
  · change a ∈ (⨆ k : ℕ, 𝒜 (2 * k)) at haEven
    refine monomial_mem_of_mem_iSup n _ _ (fun k a hk ↦ ?_) haEven
    obtain ⟨q, hq⟩ := Fact.out (p := Even d)
    have hdegree : 2 * k + n * d = 2 * (k + n * q) := by
      rw [hq]
      ring
    have hpositive : 0 < n * q := Nat.mul_pos (by lia) (by lia)
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : k + n * q ≠ 0)
    apply Submodule.mem_iSup_of_mem r
    have heq : 2 * k + n * d = 2 * (r + 1) := by lia
    rw [← heq]
    exact EvenVariableAlgebra.monomial_mem_grade 𝒜 d n (2 * k) hk

omit [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] in
private theorem positiveEvenPart_mem_of_coeff_even
    (d : ℕ) [Fact (Even d)] (hd : 0 < d) (x : EvenVariableAlgebra A)
    (heven : ∀ i, x.coeff i ∈ evenPart 𝒜)
    (hzero : x.coeff 0 ∈ positiveEvenPart 𝒜) :
    x ∈ positiveEvenPart (EvenVariableAlgebra.grade 𝒜 d) := by
  rw [← EvenVariableAlgebra.sum_monomial x]
  apply Submodule.sum_mem
  intro i hi
  exact evenPolynomial_monomial_mem_positiveEvenPart d hd i (heven i)
    (fun hizero ↦ by simpa [hizero] using hzero)

omit [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] in
private theorem evenPart_positiveEvenPart_iff_constant
    (d : ℕ) [Fact (Even d)] (hd : 0 < d) (x : EvenVariableAlgebra A)
    (heven : ∀ i, x.coeff i ∈ evenPart 𝒜) :
    x ∈ positiveEvenPart (EvenVariableAlgebra.grade 𝒜 d) ↔
      x.coeff 0 ∈ positiveEvenPart 𝒜 := by
  constructor
  · exact positiveEvenPart_constant_coeff_mem d x
  · exact positiveEvenPart_mem_of_coeff_even d hd x heven

private noncomputable def evenPolynomialToEvenSubalgebra (d : ℕ)
    [Fact (Even d)] :
    EvenVariableAlgebra (evenSubalgebra 𝒜) →+*
      evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d) :=
  evenPolynomialToExtension.codRestrict
    (evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d)) (fun x ↦ by
      apply evenPart_mem_of_coeff_even d
      intro i
      exact (x.coeff i).property)

private theorem evenPolynomialToEvenSubalgebra_injective (d : ℕ)
    [Fact (Even d)] : Function.Injective (evenPolynomialToEvenSubalgebra (𝒜 := 𝒜) d) := by
  intro x y h
  apply EvenVariableAlgebra.ext
  ext i
  have hv : ((evenPolynomialToExtension x).coeff i) =
      ((evenPolynomialToExtension y).coeff i) := by
    have hval := congrArg Subtype.val h
    exact congrArg (fun z : EvenVariableAlgebra A ↦ z.coeff i) hval
  simpa [evenPolynomialToExtension, evenPolynomialToExtensionFun,
    Finsupp.mapRange_apply] using hv

private noncomputable def evenPolynomialPreimage
    (x : EvenVariableAlgebra A)
    (_hx : ∀ i, x.coeff i ∈ evenPart 𝒜) : EvenVariableAlgebra (evenSubalgebra 𝒜) := by
  classical
  refine ⟨Finsupp.mapRange (fun a : A ↦ if ha : a ∈ evenPart 𝒜 then ⟨a, ha⟩ else 0)
    ?_ x.coeff⟩
  exact Subtype.ext (by simp)

private theorem evenPolynomialPreimage_mapsTo
    (x : EvenVariableAlgebra A) (hx : ∀ i, x.coeff i ∈ evenPart 𝒜) :
    evenPolynomialToExtension (evenPolynomialPreimage x hx) = x := by
  apply EvenVariableAlgebra.ext
  ext i
  simp [evenPolynomialPreimage, evenPolynomialToExtension, evenPolynomialToExtensionFun,
    Finsupp.mapRange_apply, hx i]

private theorem evenPolynomialToEvenSubalgebra_surjective (d : ℕ)
    [Fact (Even d)] : Function.Surjective (evenPolynomialToEvenSubalgebra (𝒜 := 𝒜) d) := by
  intro x
  let y := evenPolynomialPreimage (x : EvenVariableAlgebra A)
    (fun i ↦ evenPart_coeff_mem d (x : EvenVariableAlgebra A) x.property i)
  refine ⟨y, ?_⟩
  apply Subtype.ext
  exact evenPolynomialPreimage_mapsTo (x : EvenVariableAlgebra A)
    (fun i ↦ evenPart_coeff_mem d (x : EvenVariableAlgebra A) x.property i)

private noncomputable def evenPolynomialToEvenSubalgebraEquiv (d : ℕ)
    [Fact (Even d)] : EvenVariableAlgebra (evenSubalgebra 𝒜) ≃+*
      evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d) :=
  RingEquiv.ofBijective (evenPolynomialToEvenSubalgebra (𝒜 := 𝒜) d)
    ⟨evenPolynomialToEvenSubalgebra_injective d,
      evenPolynomialToEvenSubalgebra_surjective d⟩

private theorem evenPolynomialToEvenSubalgebraEquiv_apply (d : ℕ)
    [Fact (Even d)] (x : EvenVariableAlgebra (evenSubalgebra 𝒜)) :
    evenPolynomialToEvenSubalgebraEquiv d x = evenPolynomialToEvenSubalgebra d x := rfl

private noncomputable def evenDPAToExtensionEquiv (d : ℕ)
    [Fact (Even d)] :
    DividedPowerAlgebra (evenSubalgebra 𝒜) (Unit →₀ evenSubalgebra 𝒜) ≃+*
      evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d) :=
  (evenPolynomialDPARingEquiv (evenSubalgebra 𝒜)).symm.trans
    (evenPolynomialToEvenSubalgebraEquiv d)

private theorem evenPolynomialToEvenSubalgebra_coeff (d : ℕ)
    [Fact (Even d)] (x : EvenVariableAlgebra (evenSubalgebra 𝒜)) (i : ℕ) :
    (((evenPolynomialToEvenSubalgebra d x :
      evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d)) :
      EvenVariableAlgebra A).coeff i) = (x.coeff i : A) := by
  simp [evenPolynomialToEvenSubalgebra, evenPolynomialToExtension,
    evenPolynomialToExtensionFun, Finsupp.mapRange_apply]

private theorem evenDPAToExtension_coeff_zero_augmentation (d : ℕ)
    [Fact (Even d)]
    (y : DividedPowerAlgebra (evenSubalgebra 𝒜) (Unit →₀ evenSubalgebra 𝒜)) :
    ((((evenDPAToExtensionEquiv (𝒜 := 𝒜) d) y :
      evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d)) :
      EvenVariableAlgebra A).coeff 0) =
        ((DividedPowerAlgebra.augmentation (evenSubalgebra 𝒜)
          (Unit →₀ evenSubalgebra 𝒜) y : evenSubalgebra 𝒜) : A) := by
  let p : EvenVariableAlgebra (evenSubalgebra 𝒜) :=
    (evenPolynomialDPARingEquiv (evenSubalgebra 𝒜)).symm y
  have hp : evenPolynomialDPAEquiv (evenSubalgebra 𝒜) p = y := by
    simp [p, evenPolynomialDPARingEquiv]
  have haug := augmentation_evenPolynomialDPAEquiv
    (evenSubalgebra 𝒜) p
  rw [hp] at haug
  change (((evenPolynomialToEvenSubalgebra d p :
    evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d)) :
    EvenVariableAlgebra A).coeff 0) = _
  rw [evenPolynomialToEvenSubalgebra_coeff]
  exact congrArg Subtype.val haug.symm

private theorem evenDPAToExtension_ideal_mem_iff (d : ℕ)
    [Fact (Even d)] (hd : 0 < d)
    (y : DividedPowerAlgebra (evenSubalgebra 𝒜) (Unit →₀ evenSubalgebra 𝒜)) :
    evenDPAToExtensionEquiv (𝒜 := 𝒜) d y ∈
        positiveEvenIdeal (EvenVariableAlgebra.grade 𝒜 d) ↔
      DividedPowerAlgebra.augmentation (evenSubalgebra 𝒜)
        (Unit →₀ evenSubalgebra 𝒜) y ∈ positiveEvenIdeal 𝒜 := by
  have heven (i : ℕ) :
      ((evenDPAToExtensionEquiv (𝒜 := 𝒜) d y :
        evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d)) :
        EvenVariableAlgebra A).coeff i ∈ evenPart 𝒜 := by
    exact evenPart_coeff_mem d _
      (evenDPAToExtensionEquiv (𝒜 := 𝒜) d y).property i
  change ((evenDPAToExtensionEquiv (𝒜 := 𝒜) d y :
      evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d)) :
      EvenVariableAlgebra A) ∈
        positiveEvenPart (EvenVariableAlgebra.grade 𝒜 d) ↔
    ((DividedPowerAlgebra.augmentation (evenSubalgebra 𝒜)
      (Unit →₀ evenSubalgebra 𝒜) y : evenSubalgebra 𝒜) : A) ∈ positiveEvenPart 𝒜
  rw [evenPart_positiveEvenPart_iff_constant d hd _ heven,
    evenDPAToExtension_coeff_zero_augmentation]

private theorem evenDPAPositiveIdeal_map_eq (d : ℕ)
    [Fact (Even d)] (hd : 0 < d) :
    (dividedPowerPolynomialIdeal (positiveEvenIdeal 𝒜) Unit).map
      (evenDPAToExtensionEquiv (𝒜 := 𝒜) d) =
        positiveEvenIdeal (EvenVariableAlgebra.grade 𝒜 d) := by
  ext x
  rw [Ideal.mem_map_iff_of_surjective
    (evenDPAToExtensionEquiv (𝒜 := 𝒜) d)
    (evenDPAToExtensionEquiv (𝒜 := 𝒜) d).surjective]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (evenDPAToExtension_ideal_mem_iff d hd y).2
      ((dividedPowerPolynomialIdeal_mem_iff_augmentation_mem
        (evenSubalgebra 𝒜) (positiveEvenIdeal 𝒜) y).1 hy)
  · intro hx
    refine ⟨(evenDPAToExtensionEquiv (𝒜 := 𝒜) d).symm x, ?_,
      (evenDPAToExtensionEquiv (𝒜 := 𝒜) d).apply_symm_apply x⟩
    apply (dividedPowerPolynomialIdeal_mem_iff_augmentation_mem
      (evenSubalgebra 𝒜) (positiveEvenIdeal 𝒜) _).2
    apply (evenDPAToExtension_ideal_mem_iff d hd _).1
    simpa using hx

end Structure

end DividedPowers.TateResolution
