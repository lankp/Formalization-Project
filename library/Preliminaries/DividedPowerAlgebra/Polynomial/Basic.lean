/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/Polynomial/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.RingTheory.DividedPowerAlgebra.Init
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import Preliminaries.DividedPowerAlgebra.AugmentationIdeal
public import Preliminaries.DividedPowerAlgebra.Extend.Existence

/-!
# Divided power polynomial algebras

For a divided power ring $(A, I, \gamma)$ and finitely many variables $x_i$, the divided power
polynomial algebra $A\langle x_i \rangle$ is `DividedPowerAlgebra A (ι →₀ A)`. It is free on the
divided power monomials, and the sum of $I A\langle x_i \rangle$ and the augmentation ideal has
canonical divided powers.

## Main definitions

* `DividedPowers.dividedPowerPolynomialMonomialBasis`: the basis of divided power monomials.
* `DividedPowers.dividedPowerPolynomialPositiveIdeal`: the augmentation ideal.
* `DividedPowers.dividedPowerPolynomialIdeal`: the sum of the extended ideal of the coefficients
  and the augmentation ideal.
* `DividedPowers.dividedPowerPolynomialDividedPowers`: the divided powers on this ideal.

## Main results

* `DividedPowers.positiveIdeal_eq_span_monomials`,
  `DividedPowers.positiveIdeal_eq_span_variableMonomials`: generators of the augmentation ideal.
* `DividedPowers.coefficient_flat`: the algebra is flat over $A$.
* `DividedPowers.dividedPowerPolynomialDividedPowers_dpow_variable`: the divided powers of a
  variable.
* `DividedPowers.dividedPowerPolynomialCoefficient_isDPMorphism`: the map from $A$ is a morphism
  of divided power rings.

## Implementation notes

The divided powers on the augmentation ideal exist over $\mathbf{Z}$, where the algebra is torsion
free. They extend along the flat map to a polynomial ring over $\mathbf{Z}$ and descend along a
surjection from it to $A$.

## References

* [Stacks Project, Tag 07H5](https://stacks.math.columbia.edu/tag/07H5)
-/

@[expose] public section

noncomputable section

namespace DividedPowers

universe u v w

/-- The divided power monomial `∏ i, xᵢ^[n i]`. -/
def dividedPowerPolynomialMonomial (A : Type u) [CommSemiring A] {ι : Type w}
    (n : ι →₀ ℕ) : DividedPowerAlgebra A (ι →₀ A) :=
  n.prod fun i m ↦ DividedPowerAlgebra.dp A m (Finsupp.single i 1)

/-- The divided power monomials span the divided power polynomial algebra as a module over the
coefficient ring. -/
theorem monomial_span_eq_top (A : Type u) [CommRing A] (ι : Type w) :
    Submodule.span A (Set.range (dividedPowerPolynomialMonomial A (ι := ι))) = ⊤ := by
  apply DividedPowerAlgebra.submodule_span_prod_dp_eq_top
  simpa only [show (fun i : ι ↦ Finsupp.single i (1 : A)) =
      (Finsupp.basisSingleOne : Module.Basis ι A (ι →₀ A)) from rfl] using
    (Finsupp.basisSingleOne : Module.Basis ι A (ι →₀ A)).span_eq

private theorem factorial_dvd_multinomial_nsmul_singleton
    (n m : ℕ) (hm : m ≠ 0) :
    n.factorial ∣ (n • ({m} : Multiset ℕ)).multinomial := by
  have hspec : m.factorial ^ n * (n • ({m} : Multiset ℕ)).multinomial =
      (n * m).factorial := by
    rw [Multiset.multinomial_nsmul_singleton]
    simpa [Finset.prod_const, Finset.sum_const_zero, nsmul_eq_mul] using
      (Nat.multinomial_spec (Finset.range n) (fun _ ↦ m))
  have hu : (n * m).factorial =
      m.factorial ^ n * (n.uniformBell m * n.factorial) := by
    rw [← Nat.uniformBell_mul_eq n hm]
    ring
  have heq : (n • ({m} : Multiset ℕ)).multinomial =
      n.uniformBell m * n.factorial :=
    Nat.eq_of_mul_eq_mul_left (by positivity) (hspec.trans hu)
  exact ⟨n.uniformBell m, by rw [heq, mul_comm]⟩

private noncomputable def rationalMonomialEvaluation (ι : Type w) :
    DividedPowerAlgebra ℚ (ι →₀ ℚ) →ₐ[ℚ] MvPolynomial ι ℚ := by
  classical
  exact DividedPowerAlgebra.lift
    (_root_.DividedPowers.RatAlgebra.dividedPowers (⊤ : Ideal (MvPolynomial ι ℚ)))
    (Finsupp.linearCombination ℚ (MvPolynomial.X : ι → MvPolynomial ι ℚ))
    (fun _ ↦ Submodule.mem_top)

private theorem rationalMonomialEvaluation_dp (ι : Type w) (i : ι) (n : ℕ) :
    rationalMonomialEvaluation ι (DividedPowerAlgebra.dp ℚ n (Finsupp.single i 1)) =
      Ring.inverse (n.factorial : MvPolynomial ι ℚ) *
        (MvPolynomial.X i : MvPolynomial ι ℚ) ^ n := by
  classical
  unfold rationalMonomialEvaluation
  rw [DividedPowerAlgebra.lift_apply_dp]
  simp only [Finsupp.linearCombination_single, one_smul]
  simp [_root_.DividedPowers.RatAlgebra.dpow_apply]

private theorem inverse_factorial_eq_C (ι : Type w) (m : ℕ) :
    Ring.inverse (m.factorial : MvPolynomial ι ℚ) =
      MvPolynomial.C ((m.factorial : ℚ)⁻¹) := by
  have hu : IsUnit (m.factorial : MvPolynomial ι ℚ) :=
    IsUnit.natCast_factorial_of_algebra ℚ m
  rw [← mul_one (Ring.inverse (m.factorial : MvPolynomial ι ℚ))]
  apply (Ring.inverse_mul_eq_iff_eq_mul _ 1 _ hu).2
  have hf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  change (1 : MvPolynomial ι ℚ) =
    MvPolynomial.C (m.factorial : ℚ) * MvPolynomial.C ((m.factorial : ℚ)⁻¹)
  rw [← map_mul, mul_inv_cancel₀ hf, map_one]

private theorem rationalMonomialEvaluation_monomial (ι : Type w) (n : ι →₀ ℕ) :
    rationalMonomialEvaluation ι (dividedPowerPolynomialMonomial ℚ n) =
      n.prod (fun i m ↦ Ring.inverse (m.factorial : MvPolynomial ι ℚ) *
        (MvPolynomial.X i : MvPolynomial ι ℚ) ^ m) := by
  simp only [dividedPowerPolynomialMonomial, map_finsuppProd]
  exact Finsupp.prod_congr (fun i _ ↦ rationalMonomialEvaluation_dp ι i (n i))

private theorem rationalMonomialEvaluation_monomial_eq_smul (ι : Type w) (n : ι →₀ ℕ) :
    rationalMonomialEvaluation ι (dividedPowerPolynomialMonomial ℚ n) =
      (n.prod fun _ m ↦ (m.factorial : ℚ)⁻¹) •
        MvPolynomial.monomial n (1 : ℚ) := by
  rw [rationalMonomialEvaluation_monomial]
  simp_rw [inverse_factorial_eq_C]
  rw [Finsupp.prod_mul, ← map_finsuppProd, ← MvPolynomial.monic_monomial_eq]
  simp [Algebra.smul_def]

private theorem rational_monomial_linearIndependent (ι : Type w) :
    LinearIndependent ℚ (dividedPowerPolynomialMonomial ℚ (ι := ι)) := by
  classical
  let q : (ι →₀ ℕ) → ℚ := fun n ↦ n.prod fun _ m ↦ (m.factorial : ℚ)⁻¹
  have hq (n : ι →₀ ℕ) : q n ≠ 0 :=
    Finsupp.prod_ne_zero_iff.mpr fun i _ ↦
      inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (n i))
  let w : (ι →₀ ℕ) → ℚˣ := fun n ↦ Units.mk0 (q n) (hq n)
  have hmono : LinearIndependent ℚ (fun n : ι →₀ ℕ ↦
      MvPolynomial.monomial n (1 : ℚ)) := by
    simpa only [MvPolynomial.coe_basisMonomials] using
      (MvPolynomial.basisMonomials ι ℚ).linearIndependent
  have hscaled := hmono.units_smul w
  have heq : (fun n : ι →₀ ℕ ↦
      rationalMonomialEvaluation ι (dividedPowerPolynomialMonomial ℚ n)) =
        w • (fun n : ι →₀ ℕ ↦ MvPolynomial.monomial n (1 : ℚ)) :=
    funext (rationalMonomialEvaluation_monomial_eq_smul ι)
  rw [← heq] at hscaled
  exact LinearIndependent.of_comp (rationalMonomialEvaluation ι).toLinearMap hscaled

private noncomputable def integralToCoefficientDividedPowerAlgebra
    (A : Type u) [CommRing A] (ι : Type w) :
    DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
      DividedPowerAlgebra A (ι →₀ A) :=
  DividedPowerAlgebra.map A
    (Finsupp.mapRange.linearMap (Algebra.linearMap ℤ A))

private theorem integralToCoefficientDividedPowerAlgebra_monomial
    (A : Type u) [CommRing A] (ι : Type w) (n : ι →₀ ℕ) :
    integralToCoefficientDividedPowerAlgebra A ι
        (dividedPowerPolynomialMonomial ℤ n) =
      dividedPowerPolynomialMonomial A n := by
  classical
  simp only [dividedPowerPolynomialMonomial, map_finsuppProd]
  apply Finsupp.prod_congr
  intro i hi
  simp [integralToCoefficientDividedPowerAlgebra,
    DividedPowerAlgebra.map_apply_dp]

private theorem integral_monomial_linearIndependent (ι : Type w) :
    LinearIndependent ℤ (dividedPowerPolynomialMonomial ℤ (ι := ι)) := by
  have hq : LinearIndependent ℤ (dividedPowerPolynomialMonomial ℚ (ι := ι)) :=
    (rational_monomial_linearIndependent ι).restrict_scalars' ℤ
  have hmap : LinearIndependent ℤ (fun n : ι →₀ ℕ ↦
      integralToCoefficientDividedPowerAlgebra ℚ ι (dividedPowerPolynomialMonomial ℤ n)) := by
    simpa only [integralToCoefficientDividedPowerAlgebra_monomial ℚ] using hq
  exact LinearIndependent.of_comp
    (integralToCoefficientDividedPowerAlgebra ℚ ι).toLinearMap hmap

private noncomputable def integralMonomialBasis (ι : Type w) :
    Module.Basis (ι →₀ ℕ) ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) :=
  Module.Basis.mk (integral_monomial_linearIndependent ι)
    (by rw [monomial_span_eq_top])

private theorem integralMonomialBasis_apply (ι : Type w) (n : ι →₀ ℕ) :
    integralMonomialBasis ι n = dividedPowerPolynomialMonomial ℤ n := by
  unfold integralMonomialBasis
  exact Module.Basis.mk_apply _ _ n

private noncomputable def scalarExtensionToCoefficientDividedPowerAlgebra
    (A : Type u) [CommRing A] (ι : Type w) :
    TensorProduct ℤ A (DividedPowerAlgebra ℤ (ι →₀ ℤ)) →ₐ[A]
      DividedPowerAlgebra A (ι →₀ A) :=
  (Algebra.TensorProduct.liftEquivRight ℤ A
    (DividedPowerAlgebra ℤ (ι →₀ ℤ))
    (DividedPowerAlgebra A (ι →₀ A)))
      (integralToCoefficientDividedPowerAlgebra A ι)

private theorem scalarExtensionToCoefficientDividedPowerAlgebra_tmul
    (A : Type u) [CommRing A] (ι : Type w) (a : A)
    (b : DividedPowerAlgebra ℤ (ι →₀ ℤ)) :
    scalarExtensionToCoefficientDividedPowerAlgebra A ι
        (TensorProduct.tmul ℤ a b) =
      algebraMap A (DividedPowerAlgebra A (ι →₀ A)) a *
        integralToCoefficientDividedPowerAlgebra A ι b := by
  simp [scalarExtensionToCoefficientDividedPowerAlgebra,
    Algebra.TensorProduct.liftEquivRight_apply, Algebra.TensorProduct.lift_tmul]

private theorem integral_dividedPowerAlgebra_hasUniqueDiv (ι : Type w) :
    HasUniqueDiv (DividedPowerAlgebra ℤ (ι →₀ ℤ)) := by
  let : Module.Free ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) :=
    Module.Free.of_basis (integralMonomialBasis ι)
  exact (Module.isTorsionFree_int_iff_hasUniqueDiv
    (M := DividedPowerAlgebra ℤ (ι →₀ ℤ))).mp inferInstance

private def coefficientPresentation (A : Type u) [CommRing A] :
    MvPolynomial A ℤ →+* A :=
  (MvPolynomial.aeval (fun a : A ↦ a)).toRingHom

private theorem coefficientPresentation_surjective (A : Type u) [CommRing A] :
    Function.Surjective (coefficientPresentation A) := by
  intro a
  refine ⟨MvPolynomial.X a, ?_⟩
  simp [coefficientPresentation]

attribute [local instance 2000] Algebra.toModule in
private theorem integralTensorCoefficientPresentation_surjective
    (A : Type u) [CommRing A] (ι : Type w) :
    Function.Surjective (Algebra.TensorProduct.map
      (AlgHom.id ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)))
      (MvPolynomial.aeval (fun a : A ↦ a) : MvPolynomial A ℤ →ₐ[ℤ] A)) := by
  apply Algebra.TensorProduct.map_surjective
  · exact Function.surjective_id
  · exact coefficientPresentation_surjective A

attribute [local instance 2000] Algebra.toModule in
private theorem integralTensorCoefficientPresentation_ker
    (A : Type u) [CommRing A] (ι : Type w) :
    RingHom.ker (Algebra.TensorProduct.map
      (AlgHom.id ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)))
      (MvPolynomial.aeval (fun a : A ↦ a) : MvPolynomial A ℤ →ₐ[ℤ] A)) =
    (RingHom.ker (coefficientPresentation A)).map
      (Algebra.TensorProduct.includeRight :
        MvPolynomial A ℤ →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) (MvPolynomial A ℤ)) :=
  Algebra.TensorProduct.lTensor_ker
    (MvPolynomial.aeval (fun a : A ↦ a) : MvPolynomial A ℤ →ₐ[ℤ] A)
    (coefficientPresentation_surjective A)

private theorem coefficientPresentationRing_flat (A : Type u) [CommRing A] :
    (algebraMap ℤ (MvPolynomial A ℤ)).Flat := by
  let : Module.Free ℤ (MvPolynomial A ℤ) :=
    Module.Free.of_basis (MvPolynomial.basisMonomials A ℤ)
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

private theorem integralAugmentation_surjective (ι : Type w) :
    Function.Surjective (DividedPowerAlgebra.augmentation ℤ (ι →₀ ℤ)) := by
  intro z
  refine ⟨algebraMap ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) z, ?_⟩
  exact (DividedPowerAlgebra.augmentation ℤ (ι →₀ ℤ)).commutes z

/-- The positive-degree ideal `A⟨xᵢ : i ∈ ι⟩₊`, defined as the augmentation ideal. -/
def dividedPowerPolynomialPositiveIdeal (A : Type u) [CommRing A] (ι : Type w) :
    Ideal (DividedPowerAlgebra A (ι →₀ A)) :=
  RingHom.ker (DividedPowerAlgebra.augmentation A (ι →₀ A)).toRingHom

/-- The ideal `I A⟨xᵢ : i ∈ ι⟩ + A⟨xᵢ : i ∈ ι⟩₊`. -/
@[stacks 07H6 "set indexed divided power polynomial algebra"]
def dividedPowerPolynomialIdeal {A : Type u} [CommRing A] (I : Ideal A)
    (ι : Type w) : Ideal (DividedPowerAlgebra A (ι →₀ A)) :=
  Ideal.map (algebraMap A (DividedPowerAlgebra A (ι →₀ A))) I +
    dividedPowerPolynomialPositiveIdeal A ι

/-- The variable `xᵢ` in the divided power polynomial algebra. -/
def dividedPowerPolynomialVariable (A : Type u) [CommSemiring A] {ι : Type w}
    (i : ι) : DividedPowerAlgebra A (ι →₀ A) :=
  DividedPowerAlgebra.dp A 1 (Finsupp.single i 1)

/-- The distinguished divided power monomial `xᵢ^[n]`. -/
def dividedPowerPolynomialVariableMonomial (A : Type u) [CommSemiring A]
    {ι : Type w} (i : ι) (n : ℕ) : DividedPowerAlgebra A (ι →₀ A) :=
  DividedPowerAlgebra.dp A n (Finsupp.single i 1)

/-- A variable lies in the augmentation ideal. -/
theorem variable_mem_positiveIdeal (A : Type u) [CommRing A]
    {ι : Type w} (i : ι) :
    dividedPowerPolynomialVariable A i ∈ dividedPowerPolynomialPositiveIdeal A ι := by
  classical
  change DividedPowerAlgebra.augmentation A (ι →₀ A)
    (DividedPowerAlgebra.dp A 1 (Finsupp.single i 1)) = 0
  rw [DividedPowerAlgebra.augmentation_dp, ite_eq_right one_ne_zero]

/-- A divided power `xᵢ^[n]` with `n ≠ 0` lies in the augmentation ideal. -/
theorem variableMonomial_mem_positiveIdeal (A : Type u) [CommRing A]
    {ι : Type w} (i : ι) {n : ℕ} (hn : n ≠ 0) :
    dividedPowerPolynomialVariableMonomial A i n ∈
      dividedPowerPolynomialPositiveIdeal A ι := by
  classical
  change DividedPowerAlgebra.augmentation A (ι →₀ A)
    (DividedPowerAlgebra.dp A n (Finsupp.single i 1)) = 0
  rw [DividedPowerAlgebra.augmentation_dp, ite_eq_right hn]

/-- The augmentation sends a divided power monomial to `1` if its exponent vector is zero and to
`0` otherwise. -/
theorem augmentation_monomial (A : Type u) [CommRing A]
    {ι : Type w} [DecidableEq ι] (n : ι →₀ ℕ) :
    DividedPowerAlgebra.augmentation A (ι →₀ A) (dividedPowerPolynomialMonomial A n) =
      if n = 0 then 1 else 0 := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [dividedPowerPolynomialMonomial]
  · rw [ite_eq_right hn]
    have hs : n.support.Nonempty := Finsupp.support_nonempty_iff.mpr hn
    obtain ⟨i, hi⟩ := hs
    simp only [dividedPowerPolynomialMonomial, map_finsuppProd]
    exact Finset.prod_eq_zero hi
      (variableMonomial_mem_positiveIdeal A i (Finsupp.mem_support_iff.mp hi))

private theorem sub_augmentation_mem_span_monomials (A : Type u) [CommRing A] (ι : Type w)
    (x : DividedPowerAlgebra A (ι →₀ A)) :
    x - algebraMap A _ (DividedPowerAlgebra.augmentation A (ι →₀ A) x) ∈
      Ideal.span {x | ∃ (n : ι →₀ ℕ), n ≠ 0 ∧ x = dividedPowerPolynomialMonomial A n} := by
  classical
  have hx : x ∈ Submodule.span A (Set.range (dividedPowerPolynomialMonomial A (ι := ι))) :=
    monomial_span_eq_top A ι ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    by_cases hn : n = 0
    · simp [hn, dividedPowerPolynomialMonomial]
    · rw [augmentation_monomial A n, ite_eq_right hn, map_zero, sub_zero]
      exact Ideal.subset_span ⟨n, hn, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    simpa only [map_add, sub_add_sub_comm] using Ideal.add_mem _ hx hy
  | smul a x _ hx =>
    simpa [Algebra.smul_def, map_mul, mul_sub] using Submodule.smul_of_tower_mem _ a hx

/-- The augmentation ideal is generated by the divided power monomials with nonzero exponent
vector. -/
theorem positiveIdeal_eq_span_monomials (A : Type u) [CommRing A]
    (ι : Type w) :
    dividedPowerPolynomialPositiveIdeal A ι =
      Ideal.span {x | ∃ (n : ι →₀ ℕ), n ≠ 0 ∧ x = dividedPowerPolynomialMonomial A n} := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr ?_)
  · have h := sub_augmentation_mem_span_monomials A ι x
    rwa [show DividedPowerAlgebra.augmentation A (ι →₀ A) x = 0 from hx, map_zero, sub_zero] at h
  · rintro x ⟨n, hn, rfl⟩
    exact (augmentation_monomial A n).trans (ite_eq_right hn)

/-- The augmentation ideal is generated by the one-variable divided powers `xᵢ^[m]` with
`m ≠ 0`. -/
theorem positiveIdeal_eq_span_variableMonomials (A : Type u) [CommRing A]
    (ι : Type w) :
    dividedPowerPolynomialPositiveIdeal A ι =
      Ideal.span {x | ∃ (i : ι) (m : ℕ), m ≠ 0 ∧
        x = dividedPowerPolynomialVariableMonomial A i m} := by
  classical
  rw [positiveIdeal_eq_span_monomials]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro x ⟨n, hn, rfl⟩
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
    have hni : n i ≠ 0 := Finsupp.mem_support_iff.mp hi
    change n.prod (fun i m ↦ DividedPowerAlgebra.dp A m (Finsupp.single i 1)) ∈ _
    rw [← n.mul_prod_erase' i
      (fun j m ↦ DividedPowerAlgebra.dp A m (Finsupp.single j 1))
      (fun j ↦ DividedPowerAlgebra.dp_zero (m := Finsupp.single j (1 : A)))]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, n i, hni, rfl⟩)
  · apply Ideal.span_le.mpr
    rintro x ⟨i, m, hm, rfl⟩
    have hx := variableMonomial_mem_positiveIdeal A i hm
    rw [positiveIdeal_eq_span_monomials] at hx
    exact hx

private noncomputable def integralPositiveDividedPowers (ι : Type w) :
    _root_.DividedPowers (dividedPowerPolynomialPositiveIdeal ℤ ι) := by
  let : HasUniqueDiv (DividedPowerAlgebra ℤ (ι →₀ ℤ)) :=
    integral_dividedPowerAlgebra_hasUniqueDiv ι
  apply Classical.choice
  rw [nonempty_dividedPowers_iff_exists_generators_pow_mem_factorial_mul]
  refine ⟨{x | ∃ (i : ι) (m : ℕ), m ≠ 0 ∧
      x = dividedPowerPolynomialVariableMonomial ℤ i m},
    (positiveIdeal_eq_span_variableMonomials ℤ ι).symm, ?_⟩
  rintro x ⟨i, m, hm, rfl⟩ n hn
  have hn0 : n ≠ 0 := by lia
  have hmem : dividedPowerPolynomialVariableMonomial ℤ i (n * m) ∈
      dividedPowerPolynomialPositiveIdeal ℤ ι :=
    variableMonomial_mem_positiveIdeal ℤ i (mul_ne_zero hn0 hm)
  have hdvd := factorial_dvd_multinomial_nsmul_singleton n m hm
  have hfac : ((n • ({m} : Multiset ℕ)).multinomial :
      DividedPowerAlgebra ℤ (ι →₀ ℤ)) ∈
      Ideal.span {(n.factorial : DividedPowerAlgebra ℤ (ι →₀ ℤ))} := by
    apply Ideal.mem_span_singleton.mpr
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(k : DividedPowerAlgebra ℤ (ι →₀ ℤ)), ?_⟩
    simpa only [Nat.cast_mul] using
      congrArg (fun a : ℕ ↦ (a : DividedPowerAlgebra ℤ (ι →₀ ℤ))) hk
  change (DividedPowerAlgebra.dp ℤ m (Finsupp.single i 1)) ^ n ∈ _
  rw [DividedPowerAlgebra.pow_dp]
  exact Ideal.mul_mem_mul hfac hmem

private theorem integralPositiveDividedPowers_dpow_variable
    (ι : Type w) (i : ι) (n : ℕ) :
    (integralPositiveDividedPowers ι).dpow n
        (dividedPowerPolynomialVariable ℤ i) =
      dividedPowerPolynomialVariableMonomial ℤ i n := by
  let : HasUniqueDiv (DividedPowerAlgebra ℤ (ι →₀ ℤ)) :=
    integral_dividedPowerAlgebra_hasUniqueDiv ι
  apply nsmul_right_injective (Nat.factorial_ne_zero n)
  have hfac := (integralPositiveDividedPowers ι).factorial_mul_dpow_eq_pow
    (n := n) (variable_mem_positiveIdeal ℤ i)
  have hdp := DividedPowerAlgebra.natFactorial_mul_dp_eq (R := ℤ) n
    (Finsupp.single i (1 : ℤ))
  simpa [dividedPowerPolynomialVariable, dividedPowerPolynomialVariableMonomial,
    nsmul_eq_mul] using hfac.trans hdp.symm

private noncomputable def integralPositiveDividedPowerRing (ι : Type w) :
    DividedPowerRing.{w} :=
  .of (DividedPowerAlgebra ℤ (ι →₀ ℤ))
    (dividedPowerPolynomialPositiveIdeal ℤ ι)
    (integralPositiveDividedPowers ι)

attribute [local instance 2000] Algebra.toModule in
private def integralTensorIncludeLeft
    (R : Type*) [CommRing R] [Algebra ℤ R] (ι : Type w) :
    @RingHom (integralPositiveDividedPowerRing ι)
      (TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R)
      CommRing.toCommSemiring.toNonAssocSemiring
      CommRing.toCommSemiring.toNonAssocSemiring := by
  let g := (Algebra.TensorProduct.includeLeft :
    DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
      TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R).toRingHom
  let : NonAssocSemiring
      (TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R) :=
    (inferInstance : CommRing
      (TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R)).toCommSemiring.toNonAssocSemiring
  exact
    { toFun := g
      map_one' := map_one g
      map_mul' := map_mul g
      map_zero' := map_zero g
      map_add' := map_add g }

attribute [local instance 2000] Algebra.toModule in
private theorem leftModule_eq_toModule (R : Type*) [CommRing R] [Algebra ℤ R] (ι : Type w) :
    (TensorProduct.leftModule : Module (DividedPowerAlgebra ℤ (ι →₀ ℤ))
      (TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R)) =
      (integralTensorIncludeLeft R ι).toAlgebra.toModule := by
  refine Module.ext' _ _ fun a x ↦ ?_
  change a • x = integralTensorIncludeLeft R ι a * x
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    change (a * x) ⊗ₜ[ℤ] y = (a ⊗ₜ[ℤ] (1 : R)) * (x ⊗ₜ[ℤ] y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x y hx hy => rw [smul_add, mul_add, hx, hy]

attribute [local instance 2000] Algebra.toModule in
private theorem integralTensorIncludeLeft_flat
    (R : Type*) [CommRing R] [Algebra ℤ R] [Module.Flat ℤ R]
    (ι : Type w) : (integralTensorIncludeLeft R ι).Flat := by
  have h : @Module.Flat (DividedPowerAlgebra ℤ (ι →₀ ℤ))
      (TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R) _ _ TensorProduct.leftModule :=
    Module.Flat.baseChange ℤ _ R
  rwa [leftModule_eq_toModule] at h

attribute [local instance 2000] Algebra.toModule in
private noncomputable def integralPositiveDividedPowersTensor
    (R : Type*) [CommRing R] [Algebra ℤ R] [Module.Flat ℤ R] (ι : Type w) :
    _root_.DividedPowers (Ideal.map
      (Algebra.TensorProduct.includeLeft :
        DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R).toRingHom
      (dividedPowerPolynomialPositiveIdeal ℤ ι)) := by
  change _root_.DividedPowers ((integralPositiveDividedPowerRing ι).ideal.map
    (integralTensorIncludeLeft R ι))
  exact DividedPowerRing.extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat
    (integralPositiveDividedPowerRing ι) (integralTensorIncludeLeft R ι)
    (Or.inr (Or.inr (integralTensorIncludeLeft_flat R ι)))

attribute [local instance 2000] Algebra.toModule in
private theorem integralPositiveDividedPowersTensor_isDPMorphism
    (R : Type*) [CommRing R] [Algebra ℤ R] [Module.Flat ℤ R] (ι : Type w) :
    _root_.DividedPowers.IsDPMorphism (integralPositiveDividedPowers ι)
      (integralPositiveDividedPowersTensor R ι)
      (Algebra.TensorProduct.includeLeft :
        DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R).toRingHom := by
    change _root_.DividedPowers.IsDPMorphism
      (integralPositiveDividedPowerRing ι).dividedPowers
      (DividedPowerRing.extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat
        (integralPositiveDividedPowerRing ι) (integralTensorIncludeLeft R ι)
        (Or.inr (Or.inr (integralTensorIncludeLeft_flat R ι))))
      (integralTensorIncludeLeft R ι)
    exact DividedPowerRing.isDPMorphism_extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat
      (integralPositiveDividedPowerRing ι) (integralTensorIncludeLeft R ι)
      (Or.inr (Or.inr (integralTensorIncludeLeft_flat R ι)))

attribute [local instance 2000] Algebra.toModule in
private theorem integralPositiveDividedPowersTensor_dpow_variable
    (R : Type*) [CommRing R] [Algebra ℤ R] [Module.Flat ℤ R]
    (ι : Type w) (i : ι) (n : ℕ) :
    (integralPositiveDividedPowersTensor R ι).dpow n
      ((Algebra.TensorProduct.includeLeft :
        DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R)
        (dividedPowerPolynomialVariable ℤ i)) =
      (Algebra.TensorProduct.includeLeft :
        DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R)
        (dividedPowerPolynomialVariableMonomial ℤ i n) := by
  change (integralPositiveDividedPowersTensor R ι).dpow n
    ((Algebra.TensorProduct.includeLeft :
      DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
        TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R).toRingHom
      (dividedPowerPolynomialVariable ℤ i)) =
    (Algebra.TensorProduct.includeLeft :
      DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
        TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R).toRingHom
      (dividedPowerPolynomialVariableMonomial ℤ i n)
  rw [(integralPositiveDividedPowersTensor_isDPMorphism R ι).dpow_comp
    (dividedPowerPolynomialVariable ℤ i) (variable_mem_positiveIdeal ℤ i),
    integralPositiveDividedPowers_dpow_variable]

attribute [local instance 2000] Algebra.toModule in
private theorem integralTensorAugmentationMap_ker
    (R : Type*) [CommRing R] [Algebra ℤ R] (ι : Type w) :
    RingHom.ker (Algebra.TensorProduct.map
      (DividedPowerAlgebra.augmentation ℤ (ι →₀ ℤ)) (AlgHom.id ℤ R)) =
    (dividedPowerPolynomialPositiveIdeal ℤ ι).map
      (Algebra.TensorProduct.includeLeft :
        DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R) :=
  Algebra.TensorProduct.rTensor_ker
    (DividedPowerAlgebra.augmentation ℤ (ι →₀ ℤ))
    (integralAugmentation_surjective ι)

attribute [local instance 2000] Algebra.toModule in
private def integralTensorAugmentation (R : Type*) [CommRing R] [Algebra ℤ R]
    (ι : Type w) :
    TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R →ₐ[ℤ] R :=
  (Algebra.TensorProduct.lid ℤ R).toAlgHom.comp
    (Algebra.TensorProduct.map
      (DividedPowerAlgebra.augmentation ℤ (ι →₀ ℤ)) (AlgHom.id ℤ R))

attribute [local instance 2000] Algebra.toModule in
private theorem integralTensorAugmentation_includeRight (R : Type*) [CommRing R]
    [Algebra ℤ R] (ι : Type w) (r : R) :
    integralTensorAugmentation R ι
      ((Algebra.TensorProduct.includeRight : R →ₐ[ℤ]
        TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R) r) = r := by
  simp [integralTensorAugmentation, Algebra.TensorProduct.map_tmul, Algebra.smul_def]

attribute [local instance 2000] Algebra.toModule in
private theorem integralTensorAugmentation_ker (R : Type*) [CommRing R]
    [Algebra ℤ R] (ι : Type w) :
    RingHom.ker (integralTensorAugmentation R ι) =
      (dividedPowerPolynomialPositiveIdeal ℤ ι).map
        (Algebra.TensorProduct.includeLeft :
          DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
            TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) R) := by
  change RingHom.ker
    ((Algebra.TensorProduct.lid ℤ R).toRingHom.comp
      (Algebra.TensorProduct.map
        (DividedPowerAlgebra.augmentation ℤ (ι →₀ ℤ)) (AlgHom.id ℤ R)).toRingHom) = _
  exact (RingHom.ker_comp_of_injective _
    (Algebra.TensorProduct.lid ℤ R).injective).trans
      (integralTensorAugmentationMap_ker R ι)

private theorem sub_map_mem_mul_ker_of_leftInverse {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} {g : S →+* R} (h : Function.LeftInverse g f) {I : Ideal R} {x : S}
    (hx : x ∈ I.map f) : x - f (g x) ∈ I.map f * RingHom.ker g := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, _, rfl⟩ := hx
    simp [h a]
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add, sub_add_sub_comm] using Ideal.add_mem _ hx hy
  | smul a x hx' hx =>
    have hgx : g x ∈ I := by
      have := Ideal.mem_map_of_mem g (show x ∈ I.map f from hx')
      rwa [Ideal.map_map, show g.comp f = RingHom.id R from RingHom.ext h, Ideal.map_id] at this
    have ha : a - f (g a) ∈ RingHom.ker g := by simp [RingHom.mem_ker, h (g a)]
    convert Ideal.add_mem _ (Ideal.mul_mem_left _ a hx)
      (Ideal.mul_mem_mul (Ideal.mem_map_of_mem f hgx) ha) using 1
    simp only [smul_eq_mul, map_mul]
    ring

private theorem map_inf_ker_eq_mul_of_leftInverse
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : S →+* R) (h : Function.LeftInverse g f)
    (I : Ideal R) : I.map f ⊓ RingHom.ker g = I.map f * RingHom.ker g := by
  refine le_antisymm (fun x hx ↦ ?_) Ideal.mul_le_inf
  simpa [show g x = 0 from hx.2] using sub_map_mem_mul_ker_of_leftInverse h hx.1

attribute [local instance 2000] Algebra.toModule in
private theorem integralTensorCoefficientIdeal_inf_positive_eq_mul
    (A : Type u) [CommRing A] (ι : Type w) :
    (RingHom.ker (coefficientPresentation A)).map
        (Algebra.TensorProduct.includeRight : MvPolynomial A ℤ →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) (MvPolynomial A ℤ)) ⊓
      (dividedPowerPolynomialPositiveIdeal ℤ ι).map
        (Algebra.TensorProduct.includeLeft :
          DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
            TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) (MvPolynomial A ℤ)) =
    (RingHom.ker (coefficientPresentation A)).map
        (Algebra.TensorProduct.includeRight : MvPolynomial A ℤ →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) (MvPolynomial A ℤ)) *
      (dividedPowerPolynomialPositiveIdeal ℤ ι).map
        (Algebra.TensorProduct.includeLeft :
          DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
            TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) (MvPolynomial A ℤ)) := by
  rw [← integralTensorAugmentation_ker]
  exact map_inf_ker_eq_mul_of_leftInverse _ _ (integralTensorAugmentation_includeRight _ ι) _

open scoped Pointwise in
private theorem isSubDPIdeal_inf_of_inf_eq_mul
    {R : Type*} [CommRing R] {I J : Ideal R} (γ : _root_.DividedPowers I)
    (h : J ⊓ I = J * I) : γ.IsSubDPIdeal (J ⊓ I) := by
  rw [h, mul_comm, ← Ideal.smul_eq_mul]
  exact (_root_.DividedPowers.SubDPIdeal.prod (hI := γ) J).toIsSubDPIdeal

attribute [local instance 2000] Algebra.toModule in
private theorem integralTensorCoefficientKernel_isSubDPIdeal
    (A : Type u) [CommRing A] (ι : Type w) :
    letI : Module.Flat ℤ (MvPolynomial A ℤ) :=
      RingHom.flat_algebraMap_iff.mp (coefficientPresentationRing_flat A)
    (integralPositiveDividedPowersTensor (MvPolynomial A ℤ) ι).IsSubDPIdeal
      (RingHom.ker (Algebra.TensorProduct.map
        (AlgHom.id ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)))
        (MvPolynomial.aeval (fun a : A ↦ a) : MvPolynomial A ℤ →ₐ[ℤ] A)) ⊓
        (dividedPowerPolynomialPositiveIdeal ℤ ι).map
          (Algebra.TensorProduct.includeLeft :
            DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
              TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ))
                (MvPolynomial A ℤ))) := by
  let : Module.Flat ℤ (MvPolynomial A ℤ) :=
    RingHom.flat_algebraMap_iff.mp (coefficientPresentationRing_flat A)
  rw [integralTensorCoefficientPresentation_ker]
  exact isSubDPIdeal_inf_of_inf_eq_mul
    (integralPositiveDividedPowersTensor (MvPolynomial A ℤ) ι)
    (integralTensorCoefficientIdeal_inf_positive_eq_mul A ι)

attribute [local instance 2000] Algebra.toModule in
private noncomputable def coefficientTensorPositiveDividedPowers
    (A : Type u) [CommRing A] (ι : Type w) :
    _root_.DividedPowers (((dividedPowerPolynomialPositiveIdeal ℤ ι).map
      (Algebra.TensorProduct.includeLeft :
        DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) (MvPolynomial A ℤ))).map
      (Algebra.TensorProduct.map
        (AlgHom.id ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)))
        (MvPolynomial.aeval (fun a : A ↦ a) : MvPolynomial A ℤ →ₐ[ℤ] A))) := by
  let : Module.Flat ℤ (MvPolynomial A ℤ) :=
    RingHom.flat_algebraMap_iff.mp (coefficientPresentationRing_flat A)
  exact _root_.DividedPowers.Quotient.OfSurjective.dividedPowers
    (integralPositiveDividedPowersTensor (MvPolynomial A ℤ) ι)
    (integralTensorCoefficientPresentation_surjective A ι)
    rfl
    (integralTensorCoefficientKernel_isSubDPIdeal A ι)

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private noncomputable def coefficientTensorLinearMap (A : Type u) [CommRing A] (ι : Type w) :
    (ι →₀ A) →ₗ[A] TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A :=
  Finsupp.linearCombination A fun i ↦
    (Algebra.TensorProduct.includeLeft :
      DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
        TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A)
      (dividedPowerPolynomialVariable ℤ i)

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem coefficientTensorLinearMap_mem (A : Type u) [CommRing A] (ι : Type w)
    (m : ι →₀ A) : coefficientTensorLinearMap A ι m ∈
      ((dividedPowerPolynomialPositiveIdeal ℤ ι).map
        (Algebra.TensorProduct.includeLeft :
          DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
            TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ))
              (MvPolynomial A ℤ))).map
        (Algebra.TensorProduct.map
          (AlgHom.id ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)))
          (MvPolynomial.aeval (fun a : A ↦ a) : MvPolynomial A ℤ →ₐ[ℤ] A)) := by
  rw [coefficientTensorLinearMap, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_of_tower_mem _ _ ?_
  have h := Ideal.mem_map_of_mem
    (Algebra.TensorProduct.map
      (AlgHom.id ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)))
      (MvPolynomial.aeval (fun a : A ↦ a) : MvPolynomial A ℤ →ₐ[ℤ] A))
    (Ideal.mem_map_of_mem
      (Algebra.TensorProduct.includeLeft :
        DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ))
            (MvPolynomial A ℤ)) (variable_mem_positiveIdeal ℤ i))
  simpa [Algebra.TensorProduct.map_tmul] using h

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private noncomputable def coefficientTensorDividedPowerAlgebraLift
    (A : Type u) [CommRing A] (ι : Type w) :
    DividedPowerAlgebra A (ι →₀ A) →ₐ[A]
      TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A :=
  DividedPowerAlgebra.lift (coefficientTensorPositiveDividedPowers A ι)
    (coefficientTensorLinearMap A ι) (coefficientTensorLinearMap_mem A ι)

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem coefficientTensorDividedPowerAlgebraLift_variableMonomial
    (A : Type u) [CommRing A] (ι : Type w) (i : ι) (n : ℕ) :
    coefficientTensorDividedPowerAlgebraLift A ι
      (dividedPowerPolynomialVariableMonomial A i n) =
    (coefficientTensorPositiveDividedPowers A ι).dpow n
      ((Algebra.TensorProduct.includeLeft :
        DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A)
        (dividedPowerPolynomialVariable ℤ i)) := by
  classical
  simp [coefficientTensorDividedPowerAlgebraLift, coefficientTensorLinearMap,
    dividedPowerPolynomialVariableMonomial, Finsupp.linearCombination_apply]

attribute [local instance 2000] Algebra.toModule in
private theorem coefficientTensorPositiveDividedPowers_dpow_variable
    (A : Type u) [CommRing A] (ι : Type w) (i : ι) (n : ℕ) :
    (coefficientTensorPositiveDividedPowers A ι).dpow n
      ((Algebra.TensorProduct.includeLeft :
        DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A)
        (dividedPowerPolynomialVariable ℤ i)) =
    (Algebra.TensorProduct.includeLeft :
      DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
        TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A)
      (dividedPowerPolynomialVariableMonomial ℤ i n) := by
  let : Module.Flat ℤ (MvPolynomial A ℤ) :=
    RingHom.flat_algebraMap_iff.mp (coefficientPresentationRing_flat A)
  let f := Algebra.TensorProduct.map
    (AlgHom.id ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)))
    (MvPolynomial.aeval (fun a : A ↦ a) : MvPolynomial A ℤ →ₐ[ℤ] A)
  let v := (Algebra.TensorProduct.includeLeft :
    DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
      TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) (MvPolynomial A ℤ))
  have hv : v (dividedPowerPolynomialVariable ℤ i) ∈
      (dividedPowerPolynomialPositiveIdeal ℤ ι).map v :=
    Ideal.mem_map_of_mem v (variable_mem_positiveIdeal ℤ i)
  have hm : _root_.DividedPowers.IsDPMorphism
      (integralPositiveDividedPowersTensor (MvPolynomial A ℤ) ι)
      (coefficientTensorPositiveDividedPowers A ι) f :=
    _root_.DividedPowers.Quotient.OfSurjective.isDPMorphism _
      (integralTensorCoefficientPresentation_surjective A ι)
      rfl (integralTensorCoefficientKernel_isSubDPIdeal A ι)
  have hd := hm.dpow_comp (v (dividedPowerPolynomialVariable ℤ i)) hv (n := n)
  rw [integralPositiveDividedPowersTensor_dpow_variable] at hd
  simpa [f, v, Algebra.TensorProduct.map_tmul] using hd

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem coefficientTensorDividedPowerAlgebraLift_variableMonomial_eq
    (A : Type u) [CommRing A] (ι : Type w) (i : ι) (n : ℕ) :
    coefficientTensorDividedPowerAlgebraLift A ι
      (dividedPowerPolynomialVariableMonomial A i n) =
    (Algebra.TensorProduct.includeLeft :
      DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
        TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A)
      (dividedPowerPolynomialVariableMonomial ℤ i n) := by
  rw [coefficientTensorDividedPowerAlgebraLift_variableMonomial,
    coefficientTensorPositiveDividedPowers_dpow_variable]

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem coefficientTensorDividedPowerAlgebraLift_monomial
    (A : Type u) [CommRing A] (ι : Type w) (n : ι →₀ ℕ) :
    coefficientTensorDividedPowerAlgebraLift A ι
      (dividedPowerPolynomialMonomial A n) =
    (Algebra.TensorProduct.includeLeft :
      DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
        TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A)
      (dividedPowerPolynomialMonomial ℤ n) := by
  classical
  simp only [dividedPowerPolynomialMonomial, map_finsuppProd]
  exact Finsupp.prod_congr fun i _ ↦
    coefficientTensorDividedPowerAlgebraLift_variableMonomial_eq A ι i (n i)

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private noncomputable def coefficientTensorToDividedPowerAlgebra
    (A : Type u) [CommRing A] (ι : Type w) :
    TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A →ₐ[A]
      DividedPowerAlgebra A (ι →₀ A) :=
  (scalarExtensionToCoefficientDividedPowerAlgebra A ι).comp
    (Algebra.TensorProduct.commRight ℤ A
      (DividedPowerAlgebra ℤ (ι →₀ ℤ))).symm.toAlgHom

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem coefficientTensorToDividedPowerAlgebra_monomial
    (A : Type u) [CommRing A] (ι : Type w) (n : ι →₀ ℕ) :
    coefficientTensorToDividedPowerAlgebra A ι
      ((Algebra.TensorProduct.includeLeft :
        DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A)
        (dividedPowerPolynomialMonomial ℤ n)) =
      dividedPowerPolynomialMonomial A n := by
  simp [coefficientTensorToDividedPowerAlgebra,
    scalarExtensionToCoefficientDividedPowerAlgebra_tmul,
    integralToCoefficientDividedPowerAlgebra_monomial]

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private noncomputable def coefficientTensorBasis (A : Type u) [CommRing A]
    (ι : Type w) : Module.Basis (ι →₀ ℕ) A
      (TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A) :=
  ((integralMonomialBasis ι).baseChange A).map
    (Algebra.TensorProduct.commRight ℤ A
      (DividedPowerAlgebra ℤ (ι →₀ ℤ))).toLinearEquiv

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem coefficientTensorBasis_apply (A : Type u) [CommRing A]
    (ι : Type w) (n : ι →₀ ℕ) :
    coefficientTensorBasis A ι n =
      (Algebra.TensorProduct.includeLeft :
        DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A)
        (dividedPowerPolynomialMonomial ℤ n) := by
  simp [coefficientTensorBasis, Module.Basis.baseChange_apply,
    integralMonomialBasis_apply]

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem coefficientTensorToDividedPowerAlgebra_comp_lift
    (A : Type u) [CommRing A] (ι : Type w)
    (x : DividedPowerAlgebra A (ι →₀ A)) :
    coefficientTensorToDividedPowerAlgebra A ι
      (coefficientTensorDividedPowerAlgebraLift A ι x) = x := by
  let F := (coefficientTensorToDividedPowerAlgebra A ι).comp
    (coefficientTensorDividedPowerAlgebraLift A ι)
  have h : F.toLinearMap = LinearMap.id := by
    refine LinearMap.ext_on_range (monomial_span_eq_top A ι) fun n ↦ ?_
    change F (dividedPowerPolynomialMonomial A n) = dividedPowerPolynomialMonomial A n
    dsimp [F]
    rw [coefficientTensorDividedPowerAlgebraLift_monomial]
    exact coefficientTensorToDividedPowerAlgebra_monomial A ι n
  exact LinearMap.congr_fun h x

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem coefficientTensorDividedPowerAlgebraLift_comp
    (A : Type u) [CommRing A] (ι : Type w)
    (y : TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A) :
    coefficientTensorDividedPowerAlgebraLift A ι
      (coefficientTensorToDividedPowerAlgebra A ι y) = y := by
  let F := (coefficientTensorDividedPowerAlgebraLift A ι).comp
    (coefficientTensorToDividedPowerAlgebra A ι)
  have h : F.toLinearMap = LinearMap.id := by
    refine LinearMap.ext_on_range (coefficientTensorBasis A ι).span_eq fun n ↦ ?_
    change F (coefficientTensorBasis A ι n) = coefficientTensorBasis A ι n
    dsimp [F]
    rw [coefficientTensorBasis_apply,
      coefficientTensorToDividedPowerAlgebra_monomial,
      coefficientTensorDividedPowerAlgebraLift_monomial]
  exact LinearMap.congr_fun h y

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private noncomputable def coefficientTensorDividedPowerAlgebraEquiv
    (A : Type u) [CommRing A] (ι : Type w) :
    TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A ≃ₐ[A]
      DividedPowerAlgebra A (ι →₀ A) :=
  AlgEquiv.ofAlgHom
    (coefficientTensorToDividedPowerAlgebra A ι)
    (coefficientTensorDividedPowerAlgebraLift A ι)
    (AlgHom.ext (coefficientTensorToDividedPowerAlgebra_comp_lift A ι))
    (AlgHom.ext (coefficientTensorDividedPowerAlgebraLift_comp A ι))

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The divided power monomials are linearly independent over the coefficient ring. -/
theorem monomial_linearIndependent (A : Type u) [CommRing A]
    (ι : Type w) :
    LinearIndependent A (dividedPowerPolynomialMonomial A (ι := ι)) := by
  have h : LinearIndependent A (fun n : ι →₀ ℕ ↦
      coefficientTensorDividedPowerAlgebraLift A ι
        (dividedPowerPolynomialMonomial A n)) := by
    simpa only [coefficientTensorDividedPowerAlgebraLift_monomial,
      ← coefficientTensorBasis_apply] using
      (coefficientTensorBasis A ι).linearIndependent
  exact LinearIndependent.of_comp
    (coefficientTensorDividedPowerAlgebraLift A ι).toLinearMap h

/-- The divided power monomials form the basis used in the direct-sum definition of the divided
power polynomial algebra. -/
noncomputable def dividedPowerPolynomialMonomialBasis (A : Type u) [CommRing A]
    (ι : Type w) : Module.Basis (ι →₀ ℕ) A (DividedPowerAlgebra A (ι →₀ A)) :=
  Module.Basis.mk (v := dividedPowerPolynomialMonomial A (ι := ι))
    (by exact monomial_linearIndependent A ι) (by rw [monomial_span_eq_top])

/-- The basis vector indexed by an exponent vector is the corresponding divided power
monomial. -/
theorem dividedPowerPolynomialMonomialBasis_apply (A : Type u) [CommRing A]
    {ι : Type w} (n : ι →₀ ℕ) :
    dividedPowerPolynomialMonomialBasis A ι n = dividedPowerPolynomialMonomial A n := by
  unfold dividedPowerPolynomialMonomialBasis
  exact Module.Basis.mk_apply _ _ n

private theorem coefficientIdeal_inf_positiveIdeal_eq_mul (A : DividedPowerRing.{u})
    (ι : Type w) :
    Ideal.map (algebraMap A (DividedPowerAlgebra A (ι →₀ A))) A.ideal ⊓
        dividedPowerPolynomialPositiveIdeal A ι =
      Ideal.map (algebraMap A (DividedPowerAlgebra A (ι →₀ A))) A.ideal *
        dividedPowerPolynomialPositiveIdeal A ι := by
  apply map_inf_ker_eq_mul_of_leftInverse
  intro a
  simp [DividedPowerAlgebra.augmentation]

/-- The coefficient map `A → A⟨xᵢ : i ∈ ι⟩` is flat, the algebra being free on the divided power
monomials. -/
theorem coefficient_flat (A : Type u) [CommRing A] (ι : Type w) :
    (algebraMap A (DividedPowerAlgebra A (ι →₀ A))).Flat := by
  let : Module.Free A (DividedPowerAlgebra A (ι →₀ A)) :=
    Module.Free.of_basis (dividedPowerPolynomialMonomialBasis A ι)
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

private noncomputable def coefficientDividedPowers (A : DividedPowerRing.{u})
    (ι : Type w) :
    _root_.DividedPowers (Ideal.map (algebraMap A
      (DividedPowerAlgebra A (ι →₀ A))) A.ideal) :=
  DividedPowerRing.extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat
    A (algebraMap A (DividedPowerAlgebra A (ι →₀ A)))
    (Or.inr (Or.inr (coefficient_flat A ι)))

private theorem coefficientDividedPowers_isDPMorphism (A : DividedPowerRing.{u})
    (ι : Type w) :
    _root_.DividedPowers.IsDPMorphism A.dividedPowers (coefficientDividedPowers A ι)
      (algebraMap A (DividedPowerAlgebra A (ι →₀ A))) :=
  DividedPowerRing.isDPMorphism_extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat
    A (algebraMap A (DividedPowerAlgebra A (ι →₀ A)))
    (Or.inr (Or.inr (coefficient_flat A ι)))

private theorem polynomialDividedPowers_of_positive (A : DividedPowerRing.{u})
    (ι : Type w) (δplus : _root_.DividedPowers (dividedPowerPolynomialPositiveIdeal A ι))
    (hplus : ∀ (i : ι) (n : ℕ),
      δplus.dpow n (dividedPowerPolynomialVariable A i) =
        dividedPowerPolynomialVariableMonomial A i n) :
    ∃ δ : _root_.DividedPowers (dividedPowerPolynomialIdeal A.ideal ι),
      (∀ (i : ι) (n : ℕ), δ.dpow n (dividedPowerPolynomialVariable A i) =
        dividedPowerPolynomialVariableMonomial A i n) ∧
      _root_.DividedPowers.IsDPMorphism A.dividedPowers δ
        (algebraMap A (DividedPowerAlgebra A (ι →₀ A))) := by
  let γcoeff := coefficientDividedPowers A ι
  have hmatch (n : ℕ) {x : DividedPowerAlgebra A (ι →₀ A)}
      (hx : x ∈ Ideal.map (algebraMap A (DividedPowerAlgebra A (ι →₀ A))) A.ideal ⊓
        dividedPowerPolynomialPositiveIdeal A ι) :
      γcoeff.dpow n x = δplus.dpow n x := by
    rw [coefficientIdeal_inf_positiveIdeal_eq_mul] at hx
    exact _root_.DividedPowers.coincide_on_smul γcoeff δplus hx
  obtain ⟨δ, hδ, _⟩ :=
    existsUnique_on_ideal_add γcoeff δplus hmatch
  refine ⟨δ, ?_, ?_⟩
  · intro i n
    rw [hδ.2 n (variable_mem_positiveIdeal A i), hplus i n]
  · have hc := coefficientDividedPowers_isDPMorphism A ι
    refine ⟨hc.ideal_comp.trans le_sup_left, fun {n} a ha ↦ ?_⟩
    rw [hδ.1 n (Ideal.mem_map_of_mem _ ha)]
    exact hc.dpow_comp a ha

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem coefficientTensorToDividedPowerAlgebra_variableMonomial
    (A : Type u) [CommRing A] (ι : Type w) (i : ι) (n : ℕ) :
    coefficientTensorDividedPowerAlgebraEquiv A ι
      ((Algebra.TensorProduct.includeLeft :
        DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
          TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A)
        (dividedPowerPolynomialVariableMonomial ℤ i n)) =
      dividedPowerPolynomialVariableMonomial A i n := by
  rw [← coefficientTensorDividedPowerAlgebraLift_variableMonomial_eq]
  exact coefficientTensorToDividedPowerAlgebra_comp_lift A ι _

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem coefficientTensorPositiveIdeal_equiv
    (A : Type u) [CommRing A] (ι : Type w) :
    Ideal.map (coefficientTensorDividedPowerAlgebraEquiv A ι).toRingEquiv
      (((dividedPowerPolynomialPositiveIdeal ℤ ι).map
        (Algebra.TensorProduct.includeLeft :
          DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
            TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) (MvPolynomial A ℤ))).map
        (Algebra.TensorProduct.map
          (AlgHom.id ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)))
          (MvPolynomial.aeval (fun a : A ↦ a) : MvPolynomial A ℤ →ₐ[ℤ] A))) =
      dividedPowerPolynomialPositiveIdeal A ι := by
  classical
  rw [positiveIdeal_eq_span_variableMonomials ℤ ι,
    Ideal.map_span, Ideal.map_span, Ideal.map_span,
    positiveIdeal_eq_span_variableMonomials A ι]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨z, ⟨t, ⟨i, n, hn, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨i, n, hn, ?_⟩
    simpa [Algebra.TensorProduct.map_tmul] using
      (coefficientTensorToDividedPowerAlgebra_variableMonomial A ι i n)
  · rintro ⟨i, n, hn, rfl⟩
    refine ⟨_, ⟨_, ⟨dividedPowerPolynomialVariableMonomial ℤ i n,
      ⟨i, n, hn, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    simpa [Algebra.TensorProduct.map_tmul] using
      (coefficientTensorToDividedPowerAlgebra_variableMonomial A ι i n)

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private noncomputable def coefficientPositiveDividedPowers
    (A : Type u) [CommRing A] (ι : Type w) :
    _root_.DividedPowers (dividedPowerPolynomialPositiveIdeal A ι) :=
  _root_.DividedPowers.ofRingEquiv (coefficientTensorPositiveIdeal_equiv A ι)
    (coefficientTensorPositiveDividedPowers A ι)

attribute [local instance 2000] Algebra.toModule in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem coefficientPositiveDividedPowers_dpow_variable
    (A : Type u) [CommRing A] (ι : Type w) (i : ι) (n : ℕ) :
    (coefficientPositiveDividedPowers A ι).dpow n
      (dividedPowerPolynomialVariable A i) =
      dividedPowerPolynomialVariableMonomial A i n := by
  have hvar := coefficientTensorToDividedPowerAlgebra_variableMonomial A ι i 1
  have hdp := coefficientTensorPositiveDividedPowers_dpow_variable A ι i n
  rw [show dividedPowerPolynomialVariable A i =
      dividedPowerPolynomialVariableMonomial A i 1 from rfl]
  rw [← hvar, show dividedPowerPolynomialVariableMonomial ℤ i 1 =
    dividedPowerPolynomialVariable ℤ i from rfl]
  unfold coefficientPositiveDividedPowers
  rw [_root_.DividedPowers.ofRingEquiv_dpow]
  change (coefficientTensorDividedPowerAlgebraEquiv A ι)
    ((coefficientTensorPositiveDividedPowers A ι).dpow n
      ((coefficientTensorDividedPowerAlgebraEquiv A ι).symm
        ((coefficientTensorDividedPowerAlgebraEquiv A ι)
          ((Algebra.TensorProduct.includeLeft :
            DividedPowerAlgebra ℤ (ι →₀ ℤ) →ₐ[ℤ]
              TensorProduct ℤ (DividedPowerAlgebra ℤ (ι →₀ ℤ)) A)
            (dividedPowerPolynomialVariable ℤ i))))) = _
  rw [AlgEquiv.symm_apply_apply, hdp]
  exact coefficientTensorToDividedPowerAlgebra_variableMonomial A ι i n

/-- Existence of a divided power structure on the divided power ideal of a finite-variable
divided power polynomial algebra which sends `xᵢ` to `xᵢ^[n]` and makes the coefficient map a
divided power morphism. -/
theorem dividedPowerPolynomialDividedPowers_exists
    (A : DividedPowerRing.{u}) (ι : Type w) [Finite ι] :
    ∃ δ : _root_.DividedPowers (dividedPowerPolynomialIdeal A.ideal ι),
      (∀ (i : ι) (n : ℕ), δ.dpow n (dividedPowerPolynomialVariable A i) =
        dividedPowerPolynomialVariableMonomial A i n) ∧
      _root_.DividedPowers.IsDPMorphism A.dividedPowers δ
        (algebraMap A (DividedPowerAlgebra A (ι →₀ A))) :=
  polynomialDividedPowers_of_positive A ι
    (coefficientPositiveDividedPowers A ι)
    (coefficientPositiveDividedPowers_dpow_variable A ι)

/-- The canonical divided power structure on the divided power ideal of a finite-variable
divided power polynomial algebra. -/
@[stacks 07H5 "divided power structure"]
noncomputable def dividedPowerPolynomialDividedPowers (A : DividedPowerRing.{u})
    (ι : Type w) [Finite ι] : _root_.DividedPowers (dividedPowerPolynomialIdeal A.ideal ι) :=
  (dividedPowerPolynomialDividedPowers_exists A ι).choose

/-- The canonical divided powers send `xᵢ` to the distinguished monomial `xᵢ^[n]`. -/
@[stacks 07H5 "value on variables"]
theorem dividedPowerPolynomialDividedPowers_dpow_variable
    (A : DividedPowerRing.{u}) (ι : Type w) [Finite ι] (i : ι) (n : ℕ) :
    (dividedPowerPolynomialDividedPowers A ι).dpow n
        (dividedPowerPolynomialVariable A i) =
      dividedPowerPolynomialVariableMonomial A i n :=
  (dividedPowerPolynomialDividedPowers_exists A ι).choose_spec.1 i n

/-- The coefficient map into the divided power polynomial algebra is a morphism of divided
power rings. -/
@[stacks 07H5 "coefficient morphism"]
theorem dividedPowerPolynomialCoefficient_isDPMorphism
    (A : DividedPowerRing.{u}) (ι : Type w) [Finite ι] :
    _root_.DividedPowers.IsDPMorphism A.dividedPowers
      (dividedPowerPolynomialDividedPowers A ι)
      (algebraMap A (DividedPowerAlgebra A (ι →₀ A))) :=
  (dividedPowerPolynomialDividedPowers_exists A ι).choose_spec.2

end DividedPowers

end
