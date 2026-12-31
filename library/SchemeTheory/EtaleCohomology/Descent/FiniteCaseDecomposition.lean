/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/FiniteCaseDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseAlgebra

/-!
# Algebras over a finite product of rings

## Main results

* `DCAG.EtaleCohomology.exists_pi_algEquiv_of_algebra_pi`: an algebra over a finite product of rings
  is a product of algebras over the factors.

## References

* [Stacks Project, Tag 04DQ](https://stacks.math.columbia.edu/tag/04DQ)
-/

@[expose] public section

universe u

namespace DCAG.EtaleCohomology

open TensorProduct

section PiCover

/-- If the spectra of finitely many `B`-algebras `C k` cover `Spec B`, then so does the spectrum of
their product. -/
theorem surjective_comap_algebraMap_pi {B : Type u} [CommRing B] {K : Type u} (C : K → Type u)
    [∀ k, CommRing (C k)] [∀ k, Algebra B (C k)]
    (hcov : ∀ q : PrimeSpectrum B, ∃ k, q ∈ Set.range (PrimeSpectrum.comap (algebraMap B (C k)))) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap B (∀ k, C k))) := by
  intro q
  obtain ⟨k, r, hr⟩ := hcov q
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun k ↦ C k) k) r, ?_⟩
  rwa [← PrimeSpectrum.comap_comp_apply]

end PiCover

section PiSplit

variable {B : Type u} [CommRing B] {K : Type u}

/-- Modulo `1 - e`, `y · e = y`. -/
theorem quotientMk_mul_eq_quotientMk (T : Type*) [CommRing T] (e y : T) :
    Ideal.Quotient.mk (Ideal.span {1 - e}) (y * e) =
      Ideal.Quotient.mk (Ideal.span {1 - e}) y := by
  rw [Ideal.Quotient.eq, show y * e - y = (-y) * (1 - e) by ring]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

variable (C : K → Type u) [∀ k, CommRing (C k)]

/-- Let `T` be an algebra over `∏ C j` and `e k` the image of the `k`-th idempotent. Then `T / (1 -
e k)` is an algebra over `C k`. -/
noncomputable def piFactorAlgebraMap [DecidableEq K] (T : Type u) [CommRing T]
    [Algebra (∀ j, C j) T] (k : K) :
    C k →+* T ⧸ Ideal.span {1 - algebraMap (∀ j, C j) T (Pi.single k 1)} where
  toFun c := Ideal.Quotient.mk _ (algebraMap (∀ j, C j) T (Pi.single k c))
  map_one' := by
    have h : Ideal.Quotient.mk
        (Ideal.span {1 - algebraMap (∀ j, C j) T (Pi.single k (1 : C k))})
        (1 * algebraMap (∀ j, C j) T (Pi.single k (1 : C k))) = 1 := by
      rw [quotientMk_mul_eq_quotientMk, map_one]
    rwa [one_mul] at h
  map_mul' c₁ c₂ := by rw [Pi.single_mul, map_mul, map_mul]
  map_zero' := by rw [Pi.single_zero, map_zero, map_zero]
  map_add' c₁ c₂ := by rw [Pi.single_add, map_add, map_add]

variable [∀ k, Algebra B (C k)]

/-- `piFactorAlgebraMap` is a homomorphism of `B`-algebras. -/
theorem piFactorAlgebraMap_algebraMap [DecidableEq K] (T : Type u) [CommRing T] [Algebra B T]
    [Algebra (∀ j, C j) T] [IsScalarTower B (∀ j, C j) T] (k : K) (b : B) :
    piFactorAlgebraMap C T k (algebraMap B (C k) b) =
      Ideal.Quotient.mk _ (algebraMap B T b) := by
  have key : (fun j ↦ algebraMap B (C j) b) * Pi.single k (1 : C k)
      = Pi.single k (algebraMap B (C k) b) := by
    funext j
    by_cases h : k = j
    · subst h
      simp
    · simp [Pi.single_eq_of_ne' h]
  change Ideal.Quotient.mk _ (algebraMap (∀ j, C j) T (Pi.single k (algebraMap B (C k) b))) = _
  rw [← key, map_mul, quotientMk_mul_eq_quotientMk]
  exact congrArg _ (IsScalarTower.algebraMap_apply B (∀ j, C j) T b).symm

/-- An algebra over a finite product `∏ C k` is a product of algebras over the `C k`. -/
theorem exists_pi_algEquiv_of_algebra_pi [Finite K] (T : Type u) [CommRing T] [Algebra B T]
    [Algebra (∀ k, C k) T] [IsScalarTower B (∀ k, C k) T] :
    ∃ (G : K → Type u) (_ : ∀ k, CommRing (G k)) (_ : ∀ k, Algebra B (G k))
      (_ : ∀ k, Algebra (C k) (G k)) (_ : ∀ k, IsScalarTower B (C k) (G k)),
      Nonempty (T ≃ₐ[B] (∀ k, G k)) := by
  classical
  cases nonempty_fintype K
  have he : CompleteOrthogonalIdempotents
      (fun k ↦ algebraMap (∀ j, C j) T (Pi.single k 1)) :=
    (CompleteOrthogonalIdempotents.single C).map (algebraMap (∀ j, C j) T)
  let inst : ∀ k, Algebra (C k)
      (T ⧸ Ideal.span {1 - algebraMap (∀ j, C j) T (Pi.single k 1)}) :=
    fun k ↦ (piFactorAlgebraMap C T k).toAlgebra
  exact ⟨fun k ↦ T ⧸ Ideal.span {1 - algebraMap (∀ j, C j) T (Pi.single k 1)},
    fun k ↦ inferInstance, fun k ↦ inferInstance, inst,
    fun k ↦ .of_algebraMap_eq fun b ↦ (piFactorAlgebraMap_algebraMap C T k b).symm,
    ⟨completeOrthogonalIdempotentsAlgEquivPi (A := B) he⟩⟩

end PiSplit

section Product

/-- A product of products of algebras is a product over pairs of indices. -/
def piProdAlgEquiv (R : Type*) [CommSemiring R] {L K : Type*} (G : L → K → Type*)
    [∀ l k, Semiring (G l k)] [∀ l k, Algebra R (G l k)] :
    ((l : L) → (k : K) → G l k) ≃ₐ[R] ((lk : L × K) → G lk.1 lk.2) where
  toFun x lk := x lk.1 lk.2
  invFun y l k := y (l, k)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end Product

section Shrink

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The ring `(A' ⊗_A B)[1/a]` is a `B`-algebra. -/
@[instance_reducible]
noncomputable def awayTensorRightAlgebra (A A' B : Type u) [CommRing A] [CommRing A'] [CommRing B]
    [Algebra A A'] [Algebra A B] (a : A') :
    Algebra B (Localization.Away (algebraMap A' (A' ⊗[A] B) a)) :=
  ((algebraMap (A' ⊗[A] B) (Localization.Away (algebraMap A' (A' ⊗[A] B) a))).comp
    (algebraMap B (A' ⊗[A] B))).toAlgebra

attribute [local instance] awayTensorRightAlgebra

/-- The isomorphism `B ⊗_A A'[1/a] ≅ (A' ⊗_A B)[1/a]` of `B`-algebras. -/
noncomputable def tensorLocalizationAwayEquivLeft (A A' B : Type u) [CommRing A] [CommRing A']
    [CommRing B] [Algebra A A'] [Algebra A B] (a : A') :
    (B ⊗[A] Localization.Away a) ≃ₐ[B] Localization.Away (algebraMap A' (A' ⊗[A] B) a) :=
  AlgEquiv.ofRingEquiv
    (f := (Algebra.TensorProduct.commRight A B (Localization.Away a)).toRingEquiv.trans
      (tensorLocalizationAwayEquiv A A' B a).toRingEquiv)
    fun x ↦ by
      change tensorLocalizationAwayEquiv A A' B a
        (Algebra.TensorProduct.commRight A B (Localization.Away a) (x ⊗ₜ[A] 1)) = _
      rw [Algebra.TensorProduct.commRight_tmul]
      exact tensorLocalizationAwayEquiv_one_tmul ..

end Shrink

end DCAG.EtaleCohomology
