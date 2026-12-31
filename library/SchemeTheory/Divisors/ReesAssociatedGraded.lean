/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesAssociatedGraded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Blowup.ProjBaseChangeGlobal
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.Filtration
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Blowup.ReesGrading
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGradedGrading
public import SchemeTheory.Divisors.ProjRegrading

/-!
# The Rees algebra modulo the ideal

For an ideal `I` of a ring `A`, the graded ring `(A ⧸ I) ⊗[A] A[It]` is the associated graded ring
`⨁ I ^ n / I ^ (n + 1)`. Its `Proj` is the exceptional divisor of the blowup of `Spec A` in `I`.

## Main definitions

* `DCAG.Blowup.tensorEquivGr`: the isomorphism of rings.
* `DCAG.Blowup.tensorGradedHomGr`, `DCAG.Blowup.grGradedHomTensor`: the two homomorphisms of graded
  rings.

## References

* [Stacks Project, Tag 0AGQ](https://stacks.math.columbia.edu/tag/0AGQ)
* [Stacks Project, Tag 0GA6](https://stacks.math.columbia.edu/tag/0GA6)
* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
* [Stacks Project, Tag 07VD](https://stacks.math.columbia.edu/tag/07VD)
-/

@[expose] public noncomputable section

open Polynomial DirectSum TensorProduct AssociatedGraded HomogeneousIdeal

universe u

namespace DCAG.Blowup

variable {A : Type u} [CommRing A] (I : Ideal A)

/-! ### The monomials of the Rees algebra attached to the filtration -/

/-- The element `x t ^ n` of the Rees algebra, for `x` in the `n`-th term of the `I`-adic
filtration. -/
def reesMonomialPow (n : ℕ) : (power (M := A) I n) →ₗ[A] reesAlgebra I :=
  (reesGrading I n).subtype ∘ₗ (reesMonomial I n ∘ₗ
    (LinearEquiv.ofEq _ _ (ring_power_eq I n)).toLinearMap)

/-- The polynomial of `reesMonomialPow I n x` is `x t ^ n`. -/
@[simp]
theorem coe_reesMonomialPow (n : ℕ) (x : power (M := A) I n) :
    ((reesMonomialPow I n x : reesAlgebra I) : A[X]) = monomial n (x : A) := by
  simp [reesMonomialPow]

/-- The element `x t ^ n` has degree `n`. -/
theorem reesMonomialPow_mem (n : ℕ) (x : power (M := A) I n) :
    reesMonomialPow I n x ∈ reesGrading I n :=
  (reesMonomial I n ((LinearEquiv.ofEq _ _ (ring_power_eq I n)) x)).2

/-- An element of degree `n` of the Rees algebra is `x t ^ n`, for its `n`-th coefficient `x`. -/
theorem eq_reesMonomialPow_of_mem {n : ℕ} {f : reesAlgebra I} (hf : f ∈ reesGrading I n) :
    f = reesMonomialPow I n ⟨(f : A[X]).coeff n, by simpa using f.2 n⟩ :=
  Subtype.ext (coe_eq_monomial I hf)

/-- The element `1 t ^ 0` is the unit. -/
theorem reesMonomialPow_zero_one (h : (1 : A) ∈ power (M := A) I 0) :
    reesMonomialPow I 0 ⟨1, h⟩ = 1 :=
  Subtype.ext (by simp)

/-- The class of `a` tensor `f` is `1 ⊗ a f`. -/
theorem quotientMk_tmul (a : A) (f : reesAlgebra I) :
    (Ideal.Quotient.mk I) a ⊗ₜ[A] f = (1 : A ⧸ I) ⊗ₜ[A] (a • f) := by
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
    Ideal.Quotient.algebraMap_eq]

/-! ### The comparison homomorphism out of the associated graded ring -/

/-- An element of `I ^ n` that lies in `I ^ (n + 1)` lies in `I • I ^ n`. -/
theorem mem_smul_top_of_coe_mem (n : ℕ) {x : power (M := A) I n}
    (hx : (x : A) ∈ power (M := A) I (n + 1)) :
    x ∈ I • (⊤ : Submodule A (power (M := A) I n)) := by
  have hmap : (I • (⊤ : Submodule A (power (M := A) I n))).map
      (Submodule.subtype (power (M := A) I n)) = power (M := A) I (n + 1) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, ring_power_eq,
      ring_power_eq, Ideal.smul_eq_mul, ← pow_succ']
  obtain ⟨y, hy, hyx⟩ : (x : A) ∈ (I • (⊤ : Submodule A (power (M := A) I n))).map
      (Submodule.subtype (power (M := A) I n)) := by rw [hmap]; exact hx
  exact Subtype.ext hyx ▸ hy

/-- The map from `I ^ n / I ^ (n + 1)` to `(A ⧸ I) ⊗[A] A[It]` that sends the class of `x` to `1 ⊗ x
t ^ n`. -/
def pieceToTensor (n : ℕ) :
    piece (M := A) I n →ₗ[A] (A ⧸ I) ⊗[A] reesAlgebra I :=
  Submodule.liftQ _ ((TensorProduct.mk A (A ⧸ I) (reesAlgebra I) 1) ∘ₗ reesMonomialPow I n)
    (fun x hx ↦ by
      refine Submodule.smul_induction_on (mem_smul_top_of_coe_mem I n hx) ?_ ?_
      · intro a ha y _
        simp only [LinearMap.mem_ker, map_smul, LinearMap.coe_comp, Function.comp_apply,
          TensorProduct.mk_apply]
        rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
          (Ideal.Quotient.eq_zero_iff_mem).2 ha, TensorProduct.zero_tmul]
      · intro y z hy hz
        rw [LinearMap.mem_ker] at hy hz ⊢
        rw [map_add, hy, hz, add_zero])

/-- The value of `pieceToTensor` on the class of `x`. -/
@[simp]
theorem pieceToTensor_mk (n : ℕ) (x : power (M := A) I n) :
    pieceToTensor I n (mk I n x) = 1 ⊗ₜ[A] reesMonomialPow I n x :=
  rfl

/-- The homomorphism from the associated graded ring to `(A ⧸ I) ⊗[A] A[It]`. -/
def grToTensor : gradedRing I →+* (A ⧸ I) ⊗[A] reesAlgebra I :=
  DirectSum.toSemiring (fun n ↦ (pieceToTensor I n).toAddMonoidHom)
    (by
      change pieceToTensor I 0 (mk I 0 ⟨1, by simp [power]⟩) = 1
      rw [pieceToTensor_mk, reesMonomialPow_zero_one, Algebra.TensorProduct.one_def])
    (by
      intro i j a b
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b =>
          change (1 : A ⧸ I) ⊗ₜ[A] _ = ((1 : A ⧸ I) ⊗ₜ[A] _) * ((1 : A ⧸ I) ⊗ₜ[A] _)
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          congr 1
          exact Subtype.ext (by simp [monomial_mul_monomial]))

/-- The value of `grToTensor` on the class of `x` in degree `n`. -/
@[simp]
theorem grToTensor_of (n : ℕ) (x : power (M := A) I n) :
    grToTensor I (DirectSum.of (fun k ↦ piece (M := A) I k) n (mk I n x)) =
      1 ⊗ₜ[A] reesMonomialPow I n x :=
  DirectSum.toSemiring_of _ _ _ n _

/-! ### The inverse, as an additive map -/

/-- The associated graded ring is annihilated by `I`. -/
theorem smul_gradedRing_eq_zero {a : A} (ha : a ∈ I) (z : gradedRing I) : a • z = 0 := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of n x =>
    rw [← DirectSum.of_smul, smul_eq_zero_of_mem I n ha x, map_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

/-- The linear map from the Rees algebra to the associated graded ring that sends `x t ^ n` to the
class of `x`. -/
def reesToGr : reesAlgebra I →ₗ[A] gradedRing I :=
  (DirectSum.toModule A ℕ (gradedRing I) fun n ↦
      (DirectSum.lof A ℕ (fun k ↦ piece (M := A) I k) n) ∘ₗ
        (Submodule.mkQ _) ∘ₗ
          ((LinearEquiv.ofEq _ _ (ring_power_eq I n)).symm.toLinearMap ∘ₗ
            (reesGradingEquivPow I n).symm.toLinearMap)) ∘ₗ
    (DirectSum.decomposeLinearEquiv (reesGrading I)).toLinearMap

/-- The value of `reesToGr` on an element of degree `n`. -/
theorem reesToGr_apply_of_mem {n : ℕ} {f : reesAlgebra I} (hf : f ∈ reesGrading I n) :
    reesToGr I f =
      DirectSum.of (fun k ↦ piece (M := A) I k) n
        (mk I n ⟨(f : A[X]).coeff n, by simpa using f.2 n⟩) := by
  have h : f = ((⟨f, hf⟩ : reesGrading I n) : reesAlgebra I) := rfl
  rw [reesToGr, LinearMap.comp_apply, LinearEquiv.coe_coe, h,
    DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of, Submodule.mkQ_apply]
  refine congrArg (DirectSum.of (fun k ↦ piece (M := A) I k) n) ?_
  exact congrArg (mk I n) (Subtype.ext (by simp))

/-- The linear map from `(A ⧸ I) ⊗[A] A[It]` to the associated graded ring induced by `reesToGr`. -/
def tensorToGr : (A ⧸ I) ⊗[A] reesAlgebra I →ₗ[A] gradedRing I :=
  TensorProduct.lift (Submodule.liftQ I
    (LinearMap.toSpanSingleton A (reesAlgebra I →ₗ[A] gradedRing I) (reesToGr I))
    (fun a ha ↦ LinearMap.mem_ker.2 (LinearMap.ext fun f ↦ by
      simpa using smul_gradedRing_eq_zero I ha (reesToGr I f))))

/-- `tensorToGr` sends `1 ⊗ f` to `reesToGr I f`. -/
@[simp]
theorem tensorToGr_one_tmul (f : reesAlgebra I) :
    tensorToGr I (1 ⊗ₜ[A] f) = reesToGr I f := by
  rw [tensorToGr, TensorProduct.lift.tmul,
    show (1 : A ⧸ I) = Submodule.Quotient.mk (1 : A) from rfl, Submodule.liftQ_apply]
  simp

/-! ### The two maps are mutually inverse -/

/-- `tensorToGr` is a left inverse of `grToTensor`. -/
theorem tensorToGr_grToTensor (z : gradedRing I) : tensorToGr I (grToTensor I z) = z := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of n x =>
    induction x using Quotient.inductionOn with
    | _ x =>
      rw [show (Quotient.mk _ x : piece (M := A) I n) = mk I n x from rfl, grToTensor_of,
        tensorToGr_one_tmul, reesToGr_apply_of_mem I (reesMonomialPow_mem I n x)]
      refine congrArg (DirectSum.of (fun k ↦ piece (M := A) I k) n) ?_
      exact congrArg (mk I n) (Subtype.ext (by simp))
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `grToTensor` sends `reesToGr I f` to `1 ⊗ f`. -/
theorem grToTensor_reesToGr (f : reesAlgebra I) :
    grToTensor I (reesToGr I f) = 1 ⊗ₜ[A] f := by
  classical
  rw [← DirectSum.sum_support_decompose (reesGrading I) f]
  rw [map_sum, map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  set g : reesAlgebra I := ((DirectSum.decompose (reesGrading I) f n : reesGrading I n) :
    reesAlgebra I) with hg
  have hgmem : g ∈ reesGrading I n := (DirectSum.decompose (reesGrading I) f n).2
  rw [reesToGr_apply_of_mem I hgmem, grToTensor_of]
  exact congrArg _ (eq_reesMonomialPow_of_mem I hgmem).symm

/-- `grToTensor` is bijective. -/
theorem grToTensor_bijective : Function.Bijective (grToTensor I) := by
  refine ⟨Function.LeftInverse.injective (tensorToGr_grToTensor I), fun w ↦ ?_⟩
  induction w using TensorProduct.inductionOn with
  | tmul c f =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨reesToGr I (a • f), by rw [grToTensor_reesToGr, ← quotientMk_tmul]⟩
  | add x y hx hy =>
    obtain ⟨zx, hzx⟩ := hx
    obtain ⟨zy, hzy⟩ := hy
    exact ⟨zx + zy, by rw [map_add, hzx, hzy]⟩

/-- The ring `(A ⧸ I) ⊗[A] A[It]` is the associated graded ring of `I`. -/
def tensorEquivGr : ((A ⧸ I) ⊗[A] reesAlgebra I) ≃+* gradedRing I :=
  (RingEquiv.ofBijective _ (grToTensor_bijective I)).symm

/-- The inverse of `tensorEquivGr` is `grToTensor`. -/
@[simp]
theorem tensorEquivGr_symm_apply (z : gradedRing I) :
    (tensorEquivGr I).symm z = grToTensor I z :=
  rfl

/-- `tensorEquivGr` sends `1 ⊗ f` to `reesToGr I f`. -/
@[simp]
theorem tensorEquivGr_one_tmul (f : reesAlgebra I) :
    tensorEquivGr I (1 ⊗ₜ[A] f) = reesToGr I f :=
  (tensorEquivGr I).symm.injective (by
    rw [RingEquiv.symm_apply_apply, tensorEquivGr_symm_apply, grToTensor_reesToGr])

/-! ### The comparison as homomorphisms of graded rings -/

/-- Every element of degree `n` of `(A ⧸ I) ⊗[A] A[It]` is `1 ⊗ f` for an `f` of degree `n`. -/
theorem exists_one_tmul_of_mem_baseChange {n : ℕ} {w : (A ⧸ I) ⊗[A] reesAlgebra I}
    (hw : w ∈ (reesGrading I n).baseChange (A ⧸ I)) :
    ∃ f : reesAlgebra I, f ∈ reesGrading I n ∧ w = 1 ⊗ₜ[A] f := by
  obtain ⟨x, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hw
  clear hw
  induction x using TensorProduct.inductionOn with
  | tmul c g =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨a • (g : reesAlgebra I), Submodule.smul_mem _ _ g.2, by
      rw [Submodule.coe_toBaseChange_tmul, quotientMk_tmul]⟩
  | add x y hx hy =>
    obtain ⟨f, hf, hfx⟩ := hx
    obtain ⟨g, hg, hgy⟩ := hy
    refine ⟨f + g, add_mem hf hg, ?_⟩
    rw [map_add, Submodule.coe_add, hfx, hgy, TensorProduct.tmul_add]

/-- `tensorEquivGr` as a homomorphism of graded rings. -/
def tensorGradedHomGr :
    (fun n ↦ (reesGrading I n).baseChange (A ⧸ I)) →+*ᵍ grading I where
  __ := (tensorEquivGr I).toRingHom
  map_mem {n} {w} hw := by
    obtain ⟨f, hf, rfl⟩ := exists_one_tmul_of_mem_baseChange I hw
    rw [show (tensorEquivGr I).toRingHom (1 ⊗ₜ[A] f) = tensorEquivGr I (1 ⊗ₜ[A] f) from rfl,
      tensorEquivGr_one_tmul, reesToGr_apply_of_mem I hf]
    exact of_mem_grading I _

/-- `grToTensor` as a homomorphism of graded rings. -/
def grGradedHomTensor :
    grading I →+*ᵍ fun n ↦ (reesGrading I n).baseChange (A ⧸ I) where
  __ := (tensorEquivGr I).symm.toRingHom
  map_mem {n} {z} hz := by
    obtain ⟨x, rfl⟩ := hz
    induction x using Quotient.inductionOn with
    | _ x =>
      rw [show (tensorEquivGr I).symm.toRingHom _ = grToTensor I _ from rfl,
        show (Quotient.mk _ x : piece (M := A) I n) = mk I n x from rfl, grToTensor_of]
      exact Submodule.tmul_mem_baseChange_of_mem _ (reesMonomialPow_mem I n x)

/-- `grGradedHomTensor` is a left inverse of `tensorGradedHomGr`. -/
theorem grGradedHomTensor_comp :
    (grGradedHomTensor I).comp (tensorGradedHomGr I) =
      GradedRingHom.id fun n ↦ (reesGrading I n).baseChange (A ⧸ I) :=
  GradedRingHom.ext fun w ↦ (tensorEquivGr I).symm_apply_apply w

/-- `grGradedHomTensor` is a right inverse of `tensorGradedHomGr`. -/
theorem tensorGradedHomGr_comp :
    (tensorGradedHomGr I).comp (grGradedHomTensor I) = GradedRingHom.id (grading I) :=
  GradedRingHom.ext fun z ↦ (tensorEquivGr I).apply_symm_apply z

/-- The irrelevant ideal of the associated graded ring is generated by the image of the irrelevant
ideal under `tensorGradedHomGr`. -/
theorem irrelevant_le_map_tensorGradedHomGr :
    irrelevant (grading I) ≤
      (irrelevant fun n ↦ (reesGrading I n).baseChange (A ⧸ I)).map (tensorGradedHomGr I) :=
  DCAG.GradedRegrading.irrelevant_le_map_of_comp_eq_id (tensorGradedHomGr_comp I)

/-- The irrelevant ideal of `(A ⧸ I) ⊗[A] A[It]` is generated by the image of the irrelevant ideal
under `grGradedHomTensor`. -/
theorem irrelevant_le_map_grGradedHomTensor :
    (irrelevant fun n ↦ (reesGrading I n).baseChange (A ⧸ I)) ≤
      (irrelevant (grading I)).map (grGradedHomTensor I) :=
  DCAG.GradedRegrading.irrelevant_le_map_of_comp_eq_id (grGradedHomTensor_comp I)

end DCAG.Blowup

end
