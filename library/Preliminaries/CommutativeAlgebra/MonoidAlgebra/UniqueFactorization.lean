/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The group algebra of a free abelian group of finite rank is factorial

## Main results

* `LaurentPolynomial.uniqueFactorizationMonoid`: the Laurent polynomials over a factorial domain
  form a factorial domain.
* `AddMonoidAlgebra.isDomain`: the group algebra of a free abelian group of finite rank over a
  domain is a domain.
* `AddMonoidAlgebra.uniqueFactorizationMonoid`: the group algebra of a free abelian group of finite
  rank over a factorial domain is factorial.

## Tags

group algebra, Laurent polynomial, unique factorization
-/

@[expose] public section

/-- The Laurent polynomials over a factorial domain form a factorial domain. -/
instance LaurentPolynomial.uniqueFactorizationMonoid (R : Type*) [CommRing R]
    [UniqueFactorizationMonoid R] : UniqueFactorizationMonoid (LaurentPolynomial R) :=
  .of_isLocalization (S := .powers (Polynomial.X : Polynomial R)) (LaurentPolynomial R)

namespace AddMonoidAlgebra

/-- The group algebra of $ℤ^{n+1}$ as the Laurent polynomials over the group algebra of $ℤ^n$. -/
private noncomputable def finSuccEquiv (R : Type*) [CommRing R] (n : ℕ) :
    AddMonoidAlgebra R (Fin (n + 1) → ℤ) ≃+* LaurentPolynomial (AddMonoidAlgebra R (Fin n → ℤ)) :=
  (domCongr R R
    (Fin.consLinearEquiv ℤ fun _ : Fin (n + 1) ↦ ℤ).symm.toAddEquiv).toRingEquiv.trans
    curryRingEquiv

private theorem uniqueFactorizationMonoid_fin (R : Type*) [CommRing R]
    [UniqueFactorizationMonoid R] (n : ℕ) :
    UniqueFactorizationMonoid (AddMonoidAlgebra R (Fin n → ℤ)) := by
  induction n with
  | zero =>
    exact (uniqueAlgEquiv R (Fin 0 → ℤ)).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  | succ n ih =>
    exact (finSuccEquiv R n).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

/-- The group algebra of a free abelian group of finite rank over a domain is a domain. -/
theorem isDomain (R M : Type*) [CommRing R] [IsDomain R] [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] : IsDomain (AddMonoidAlgebra R M) :=
  let b := (Module.Free.chooseBasis ℤ M).reindex (Fintype.equivFin _)
  (domCongr R R b.equivFun.toAddEquiv).toMulEquiv.isDomain

/-- The group algebra of a free abelian group of finite rank over a factorial ring is
factorial. -/
theorem uniqueFactorizationMonoid (R M : Type*) [CommRing R]
    [UniqueFactorizationMonoid R] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    UniqueFactorizationMonoid (AddMonoidAlgebra R M) :=
  let b := (Module.Free.chooseBasis ℤ M).reindex (Fintype.equivFin _)
  (domCongr R R b.equivFun.symm.toAddEquiv).toMulEquiv.uniqueFactorizationMonoid
    (uniqueFactorizationMonoid_fin R _)

end AddMonoidAlgebra
