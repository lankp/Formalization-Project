/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.TensorProduct.Pi
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumberMinimal

/-!
# Betti numbers as lengths of Tor

The Betti numbers $\beta_n^R(M)$ of a module `M` over a local ring `R` with residue field `k` are
defined with $\operatorname{Ext}_R^n(M,k)$.  If `M` has a minimal resolution by finite free modules,
they are also the lengths of $\operatorname{Tor}^R_n(k,M)$.

## Main definitions

* `IsLocalRing.torResidueFieldIso`: the isomorphism
  $\operatorname{Tor}^R_n(k,M)\cong H_n(k\otimes_RP_\bullet)=k\otimes_RP_n$ for a minimal resolution
  $P_\bullet$ of `M`.

## Main results

* `IsLocalRing.length_tor_residueField_eq_bettiNumber_of_range_le_smul_top`: the statement above.

## Tags

Betti number, Tor, minimal free resolution
-/

@[expose] public section

universe u

open CategoryTheory Limits TensorProduct

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type u} [AddCommGroup M] [Module R M]
  (P : ProjectiveResolution (ModuleCat.of R M))

/-- The complex $k\otimes_RP_\bullet$ of a minimal complex has zero differential. -/
theorem map_tensoringLeft_residueField_d_eq_zero
    (hP : ∀ n, LinearMap.range (P.complex.d (n + 1) n).hom ≤
      maximalIdeal R • (⊤ : Submodule R (P.complex.X n))) (i j : ℕ) :
    ((((MonoidalCategory.tensoringLeft (ModuleCat.{u} R)).obj
      (ModuleCat.of R (ResidueField R))).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        P.complex).d i j = 0 := by
  by_cases hij : j + 1 = i
  · subst hij
    refine ModuleCat.hom_ext (TensorProduct.ext' fun c x ↦ ?_)
    change c ⊗ₜ[R] (P.complex.d (j + 1) j).hom x = 0
    refine Submodule.smul_induction_on (hP j ⟨x, rfl⟩) (fun a ha y _ ↦ ?_) fun y z hy hz ↦ ?_
    · rw [← TensorProduct.smul_tmul, Algebra.smul_def,
        show algebraMap R (ResidueField R) a = 0 from (residue_eq_zero_iff a).2 ha, zero_mul,
        TensorProduct.zero_tmul]
    · rw [TensorProduct.tmul_add, hy, hz, add_zero]
  · exact HomologicalComplex.shape _ _ _ hij

/-- **Tor against the residue field from a minimal resolution**: for a projective resolution
$P_\bullet$ of `M` with $dP_{n+1}\subseteq\mathfrak mP_n$, the isomorphisms
$\operatorname{Tor}^R_n(k,M)\cong H_n(k\otimes_RP_\bullet)=k\otimes_RP_n$. -/
noncomputable def torResidueFieldIso
    (hP : ∀ n, LinearMap.range (P.complex.d (n + 1) n).hom ≤
      maximalIdeal R • (⊤ : Submodule R (P.complex.X n))) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).obj (ModuleCat.of R (ResidueField R))).obj (ModuleCat.of R M) ≅
      ModuleCat.of R (ResidueField R ⊗[R] P.complex.X n) :=
  P.isoLeftDerivedObj _ n ≪≫
    (ShortComplex.HomologyData.ofZeros _ (map_tensoringLeft_residueField_d_eq_zero P hP _ _)
      (map_tensoringLeft_residueField_d_eq_zero P hP _ _)).left.homologyIso

/-- The length of $k\otimes_RF$ is the rank of `F`, for a finite free module `F` over a local ring
with residue field `k`. -/
theorem length_residueField_tensorProduct (F : Type*) [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] :
    Module.length R (ResidueField R ⊗[R] F) = Module.finrank R F := by
  let e : ResidueField R ⊗[R] F ≃ₗ[R] (Fin (Module.finrank R F) → ResidueField R) :=
    (TensorProduct.congr (LinearEquiv.refl R _) (Module.finBasis R F).equivFun).trans
      (TensorProduct.piScalarRight R R (ResidueField R) _)
  rw [e.length_eq, Module.length_pi, DCAG.OrderOfVanishing.length_residueField, mul_one]
  simp

/-- **Tor and Ext against the residue field.**  Let $P_\bullet$ be a resolution of `M` by finite
free modules over a local ring `R` with $dP_{n+1}\subseteq\mathfrak mP_n$.  Then
$\operatorname{Tor}^R_n(k,M)$ has length $\beta_n^R(M)$, the length of
$\operatorname{Ext}_R^n(M,k)$: both are the rank of $P_n$. -/
theorem length_tor_residueField_eq_bettiNumber_of_range_le_smul_top
    (hP : ∀ n, LinearMap.range (P.complex.d (n + 1) n).hom ≤
      maximalIdeal R • (⊤ : Submodule R (P.complex.X n)))
    (n : ℕ) [Module.Free R (P.complex.X n)] [Module.Finite R (P.complex.X n)] :
    Module.length R (((Tor (ModuleCat.{u} R) n).obj (ModuleCat.of R (ResidueField R))).obj
      (ModuleCat.of R M)) = bettiNumber R M n := by
  rw [bettiNumber_eq_finrank_of_range_le_smul_top P hP n,
    (torResidueFieldIso P hP n).toLinearEquiv.length_eq]
  exact length_residueField_tensorProduct _

end IsLocalRing
