/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/ThickeningBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.RingHom.Flat
public import SchemeTheory.MoreOnMorphisms.Thickenings

/-!
# Flatness along an isomorphism of rings

Let `e : A ≃ A'` be an isomorphism of rings, `N` an `A`-module, `N'` an `A'`-module and `N ≃ N'` an
additive isomorphism that is semilinear over `e`.  If `N'` is flat over `A'`, then `N` is flat over
`A`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing DCAG.Thickenings
open DCAG.Thickenings

universe u

namespace DCAG.Flatness

/-! ### Transport of flatness -/

/-- Flatness transports along a ring isomorphism: if `e : A ≃+* A'` and `φ : N ≃+ N'` is semilinear
over `e`, then flatness of `N'` over `A'` gives flatness of `N` over `A`. -/
theorem flat_of_ringEquiv {A A' N N' : Type*} [CommRing A] [CommRing A']
    [AddCommGroup N] [AddCommGroup N'] [Module A N] [Module A' N'] [Module.Flat A' N']
    (e : A ≃+* A') (φ : N ≃+ N') (hφ : ∀ (a : A) (n : N), φ (a • n) = e a • φ n) :
    Module.Flat A N := by
  let algAA' : Algebra A A' := (e : A →+* A').toAlgebra
  let modAN' : Module A N' := Module.compHom N' (e : A →+* A')
  have hsmul : ∀ (a : A) (n : N'), a • n = e a • n := fun _ _ ↦ rfl
  have : IsScalarTower A A' N' := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat A A' := RingHom.Flat.of_bijective (f := (e : A →+* A')) e.bijective
  have : Module.Flat A N' := Module.Flat.trans A A' N'
  exact Module.Flat.of_linearEquiv (φ.toLinearEquiv (R := A) fun a n ↦ by rw [hφ, hsmul])

end DCAG.Flatness
