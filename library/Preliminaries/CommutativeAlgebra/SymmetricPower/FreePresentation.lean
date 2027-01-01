/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/SymmetricPower/FreePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Preliminaries.CommutativeAlgebra.MvPolynomial.HomogeneousBasis
public import Preliminaries.CommutativeAlgebra.SymmetricPower.Presentation

/-!
# Symmetric powers of free modules

## Main definitions

* `SymPow.symmetricPowerEquivHomogeneousSubmodule`: a basis of `M` identifies `Symⁿ(M)` with the
  homogeneous polynomials of degree `n`.
* `SymPow.gradedMvPolynomialHom`, `SymPow.gradedMvPolynomialInv`: the same for the graded rings.
* `SymPow.basisSymmetricPower`: the basis of monomials.

## Main results

* `SymPow.free_symmetricPower`, `SymPow.finite_symmetricPower`: the symmetric powers of a free
  (finite) module are free (finite).

## References

* [Stacks Project, Tag 00DO](https://stacks.math.columbia.edu/tag/00DO)
* [Stacks Project, Tag 00DN](https://stacks.math.columbia.edu/tag/00DN)
* [Stacks Project, Tag 0FCY](https://stacks.math.columbia.edu/tag/0FCY)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open scoped TensorProduct

namespace SymPow

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A basis of `M` identifies the part of degree one of `Sym(M)` with the linear polynomials. -/
theorem map_range_ι {κ : Type*} (b : Module.Basis κ R M) :
    Submodule.map (SymmetricAlgebra.equivMvPolynomial b).toAlgHom.toLinearMap
        (LinearMap.range (SymmetricAlgebra.ι R M)) =
      MvPolynomial.homogeneousSubmodule κ R 1 := by
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, ← LinearMap.range_comp,
    LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  congr 1
  exact congrArg Set.range (funext fun i ↦ SymmetricAlgebra.equivMvPolynomial_ι_apply b i)

/-- A basis of `M` identifies `Symⁿ(M)` with the homogeneous polynomials of degree `n`. -/
theorem map_symmetricPower {κ : Type*} (b : Module.Basis κ R M) (n : ℕ) :
    Submodule.map (SymmetricAlgebra.equivMvPolynomial b).toAlgHom.toLinearMap
        (symmetricPower n R M) =
      MvPolynomial.homogeneousSubmodule κ R n := by
  rw [show symmetricPower n R M = LinearMap.range (SymmetricAlgebra.ι R M) ^ n from rfl,
    Submodule.map_pow, map_range_ι b, MvPolynomial.homogeneousSubmodule_one_pow]

/-- The isomorphism of `Symⁿ(M)` with the homogeneous polynomials of degree `n` given by a basis of
`M`. -/
noncomputable def symmetricPowerEquivHomogeneousSubmodule {κ : Type*}
    (b : Module.Basis κ R M) (n : ℕ) :
    symmetricPower n R M ≃ₗ[R] MvPolynomial.homogeneousSubmodule κ R n :=
  (Submodule.equivMapOfInjective _
      (SymmetricAlgebra.equivMvPolynomial b).injective (symmetricPower n R M)).trans
    (LinearEquiv.ofEq _ _ (map_symmetricPower b n))

/-! ### The polynomial ring on a basis, as a graded ring -/

section Graded

variable {κ : Type*} (b : Module.Basis κ R M)

/-- The homomorphism of graded rings from `Sym_R(M)` to the polynomial ring given by a basis of
`M`. -/
noncomputable def gradedMvPolynomialHom :
    (fun n : ℕ ↦ symmetricPower n R M) →+*ᵍ MvPolynomial.homogeneousSubmodule κ R where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial b).toRingEquiv.toRingHom
  map_mem {i _} hx := by
    rw [← map_symmetricPower b i]
    exact Submodule.mem_map_of_mem hx

/-- `SymPow.gradedMvPolynomialHom` is `SymmetricAlgebra.equivMvPolynomial` on elements. -/
@[simp]
theorem gradedMvPolynomialHom_apply (x : SymmetricAlgebra R M) :
    gradedMvPolynomialHom b x = SymmetricAlgebra.equivMvPolynomial b x :=
  rfl

/-- The inverse of `SymPow.gradedMvPolynomialHom`. -/
noncomputable def gradedMvPolynomialInv :
    MvPolynomial.homogeneousSubmodule κ R →+*ᵍ (fun n : ℕ ↦ symmetricPower n R M) where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial b).symm.toRingEquiv.toRingHom
  map_mem {i _} hx := by
    rw [← map_symmetricPower b i] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy

/-- `SymPow.gradedMvPolynomialInv` is the inverse of `SymmetricAlgebra.equivMvPolynomial` on
elements. -/
@[simp]
theorem gradedMvPolynomialInv_apply (x : MvPolynomial κ R) :
    gradedMvPolynomialInv b x = (SymmetricAlgebra.equivMvPolynomial b).symm x :=
  rfl

/-- `SymPow.gradedMvPolynomialInv` is a right inverse of `SymPow.gradedMvPolynomialHom`. -/
theorem gradedMvPolynomialHom_comp_inv :
    (gradedMvPolynomialHom b).comp (gradedMvPolynomialInv b) =
      GradedRingHom.id (MvPolynomial.homogeneousSubmodule κ R) :=
  GradedRingHom.ext fun x ↦ (SymmetricAlgebra.equivMvPolynomial b).apply_symm_apply x

/-- `SymPow.gradedMvPolynomialInv` is a left inverse of `SymPow.gradedMvPolynomialHom`. -/
theorem gradedMvPolynomialInv_comp_hom :
    (gradedMvPolynomialInv b).comp (gradedMvPolynomialHom b) =
      GradedRingHom.id (fun n : ℕ ↦ symmetricPower n R M) :=
  GradedRingHom.ext fun x ↦ (SymmetricAlgebra.equivMvPolynomial b).symm_apply_apply x

end Graded

/-- The monomial basis of the symmetric power of a module with a basis. -/
noncomputable def basisSymmetricPower {κ : Type*} (b : Module.Basis κ R M) (n : ℕ) :
    Module.Basis {d : κ →₀ ℕ | d.degree = n} R (symmetricPower n R M) :=
  (MvPolynomial.basisHomogeneousSubmodule κ R n).map
    (symmetricPowerEquivHomogeneousSubmodule b n).symm

/-- The symmetric powers of a free module are free. -/
@[stacks 00DN "symmetric powers"]
instance free_symmetricPower [Module.Free R M] (n : ℕ) :
    Module.Free R (symmetricPower n R M) :=
  Module.Free.of_basis (basisSymmetricPower (Module.Free.chooseBasis R M) n)

/-- The symmetric powers of a finite module are finite. See also [EGA, 0 19.5.8],
[EGA, II 1.7.7]. -/
instance finite_symmetricPower [Module.Finite R M] (n : ℕ) :
    Module.Finite R (symmetricPower n R M) := by
  refine Module.Finite.of_fg (Submodule.FG.pow ?_ n)
  rw [LinearMap.range_eq_map]
  exact (Module.finite_def.mp ‹_›).map _

end SymPow
