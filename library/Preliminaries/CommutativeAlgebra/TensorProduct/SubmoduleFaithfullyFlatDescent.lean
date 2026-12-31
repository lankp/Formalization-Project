/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/TensorProduct/SubmoduleFaithfullyFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.CommutativeAlgebra.TensorProduct.SubmoduleBaseChange

/-!
# Faithfully flat descent of membership in a submodule

## Main results

* `Module.faithfullyFlat_pi_of_ringHom_pi`: a product of `R`-algebras is a faithfully flat module if
  its structure map is faithfully flat.
* `Submodule.mem_of_one_tmul_mem_baseChange`: let `A` be faithfully flat over `R`. If `1 ⊗ x` lies
  in the base change of `P` to `A`, then `x ∈ P`.
* `Submodule.mem_of_forall_one_tmul_mem_baseChange`: the same for a finite family of algebras with
  faithfully flat product.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

/-- A product of `R`-algebras is a faithfully flat module if its structure map is faithfully
flat. -/
theorem Module.faithfullyFlat_pi_of_ringHom_pi {R : Type u} [CommRing R] {ι : Type v}
    {A : ι → Type w} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (h : (RingHom.pi (fun i ↦ algebraMap R (A i))).FaithfullyFlat) :
    Module.FaithfullyFlat R (∀ i, A i) :=
  RingHom.faithfullyFlat_algebraMap_iff.1 h

namespace ArtinReesBaseChange

/-- The inclusion of a factor into a product of `R`-algebras, as an `R`-linear map. -/
def piSingleLinearMap (R : Type u) [CommRing R] {ι : Type v} [DecidableEq ι] (A : ι → Type w)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (i : ι) : A i →ₗ[R] (∀ j, A j) where
  toFun := Pi.single i
  map_add' a b := Pi.single_add i a b
  map_smul' r a := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same, Pi.smul_apply, RingHom.id_apply]
    · simp only [Pi.single_eq_of_ne hj, Pi.smul_apply, RingHom.id_apply, smul_zero]

/-- `piSingleLinearMap R A i` sends `a : A i` to `Pi.single i a`. -/
@[simp]
theorem piSingleLinearMap_apply (R : Type u) [CommRing R] {ι : Type v} [DecidableEq ι]
    (A : ι → Type w) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (i : ι) (a : A i) :
    piSingleLinearMap R A i a = Pi.single i a := rfl

end ArtinReesBaseChange

namespace Submodule

variable {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Let `τ : A → A'` be an `R`-linear map of `R`-algebras. Then `τ ⊗ M` maps the base change of `P`
to `A` into that to `A'`. -/
theorem rTensor_mem_baseChange {A A' : Type*} [CommRing A] [CommRing A'] [Algebra R A]
    [Algebra R A'] (P : Submodule R M) (τ : A →ₗ[R] A') {z : A ⊗[R] M}
    (hz : z ∈ P.baseChange A) : LinearMap.rTensor M τ z ∈ P.baseChange A' := by
  rw [← ArtinReesBaseChange.range_subtype_baseChange] at hz
  obtain ⟨y, rfl⟩ := hz
  induction y using TensorProduct.inductionOn with
  | tmul a p =>
      rw [LinearMap.baseChange_tmul, LinearMap.rTensor_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem _ p.2
  | add y y' hy hy' =>
      rw [map_add, map_add]
      exact add_mem hy hy'

/-- The base change of `P` lies in the kernel of the base change of `M → M ⧸ P`. -/
theorem baseChange_le_ker_baseChange_mkQ (A : Type*) [CommRing A] [Algebra R A]
    (P : Submodule R M) :
    P.baseChange A ≤ LinearMap.ker (LinearMap.baseChange A P.mkQ) := by
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  intro z hz
  simp only [Submodule.map_coe, Set.mem_image, SetLike.mem_coe] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  have hp0 : P.mkQ p = 0 := (Submodule.Quotient.mk_eq_zero P).2 hp
  simp only [SetLike.mem_coe, LinearMap.mem_ker, TensorProduct.mk_apply,
    LinearMap.baseChange_tmul, hp0, TensorProduct.tmul_zero]

/-- The image of `x` in `M ⧸ P` dies in `A ⊗ (M ⧸ P)` as soon as `1 ⊗ x` lies in the base change
of `P`. -/
theorem one_tmul_mkQ_eq_zero_of_one_tmul_mem_baseChange {A : Type*} [CommRing A] [Algebra R A]
    (P : Submodule R M) {x : M} (hx : (1 : A) ⊗ₜ[R] x ∈ P.baseChange A) :
    (1 : A) ⊗ₜ[R] (P.mkQ x) = 0 := by
  have h := baseChange_le_ker_baseChange_mkQ A P hx
  rwa [LinearMap.mem_ker, LinearMap.baseChange_tmul] at h

/-- If `1 ⊗ x` lies in the base change of `P` to a faithfully flat `R`-algebra `A`, then `x` lies in
`P`. -/
theorem mem_of_one_tmul_mem_baseChange {A : Type*} [CommRing A] [Algebra R A]
    [Module.FaithfullyFlat R A] (P : Submodule R M) {x : M}
    (hx : (1 : A) ⊗ₜ[R] x ∈ P.baseChange A) : x ∈ P :=
  (Submodule.Quotient.mk_eq_zero P).1
    ((Module.FaithfullyFlat.one_tmul_eq_zero_iff R (M ⧸ P) (P.mkQ x)).1
      (one_tmul_mkQ_eq_zero_of_one_tmul_mem_baseChange P hx))

/-- Let `(A i)` be a finite family of `R`-algebras with faithfully flat product. If `1 ⊗ x` lies in
the base change of `P` to every `A i`, then `x ∈ P`. -/
theorem mem_of_forall_one_tmul_mem_baseChange {ι : Type v} [Finite ι] {A : ι → Type w}
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (hff : (RingHom.pi (fun i ↦ algebraMap R (A i))).FaithfullyFlat)
    (P : Submodule R M) {x : M}
    (h : ∀ i, (1 : A i) ⊗ₜ[R] x ∈ P.baseChange (A i)) : x ∈ P := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : Module.FaithfullyFlat R (∀ i, A i) := Module.faithfullyFlat_pi_of_ringHom_pi hff
  refine mem_of_one_tmul_mem_baseChange (A := ∀ i, A i) P ?_
  have h1 : ∑ i : ι, Pi.single i (1 : A i) = (1 : ∀ i, A i) :=
    Finset.univ_sum_single (1 : ∀ i, A i)
  rw [← h1, TensorProduct.sum_tmul]
  refine sum_mem fun i _ ↦ ?_
  have hi := rTensor_mem_baseChange P (ArtinReesBaseChange.piSingleLinearMap R A i) (h i)
  rwa [LinearMap.rTensor_tmul, ArtinReesBaseChange.piSingleLinearMap_apply] at hi

end Submodule
