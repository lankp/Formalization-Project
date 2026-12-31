/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.MonoidScheme
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The affine line as a toric variety

The affine line is the spectrum of the monoid algebra of the natural numbers.  With the action of
the split torus of dimension one it is a toric variety that is not a torus.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Polynomial LaurentPolynomial

namespace DCAG.Toric

variable (k : Type) [Field k]

instance isOpenImmersion_affineLine :
    IsOpenImmersion (monoidSchemeMap k (Nat.castAddMonoidHom ℤ)).left := by
  let e : k[X] ≃+* AddMonoidAlgebra k ℕ := Polynomial.toFinsuppIso k
  have h1 : (algebraMap k[X] k[T;T⁻¹]) =
      (AddMonoidAlgebra.mapDomainAlgHom k k (Nat.castAddMonoidHom ℤ)).toRingHom.comp
        e.toRingHom := by
    rfl
  have h2 : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap k[X] k[T;T⁻¹]))) :=
    .of_isLocalization (Polynomial.X : k[X])
  have h3 : IsIso (CommRingCat.ofHom e.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 e.bijective
  have h4 : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := inferInstance
  rw [h1, CommRingCat.ofHom_comp, Spec.map_comp] at h2
  exact (MorphismProperty.cancel_right_of_respectsIso @IsOpenImmersion _
    (Spec.map (CommRingCat.ofHom e.toRingHom))).1 h2

/-- The affine line, with the torus of dimension one, is a toric variety. -/
theorem isToricVariety_affineLine :
    letI := monoidSchemeAction k (Nat.castAddMonoidHom ℤ)
    IsToricVariety (monoidSchemeMap k (Nat.castAddMonoidHom ℤ)) := by
  let e : k[X] ≃+* AddMonoidAlgebra k ℕ := Polynomial.toFinsuppIso k
  have : IsDomain (AddMonoidAlgebra k ℕ) := e.symm.toMulEquiv.isDomain k[X]
  have : IsIntegrallyClosed (AddMonoidAlgebra k ℕ) := .of_equiv e
  exact isToricVariety_monoidSchemeMap k _

end DCAG.Toric
