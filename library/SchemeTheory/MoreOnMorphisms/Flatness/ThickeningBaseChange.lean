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
# Flatness across cartesian thickenings

Let `X ⊆ X'`, `Y ⊆ Y'` and `S ⊆ S'` be thickenings, let `f : X ⟶ Y` and `f' : X' ⟶ Y'` be compatible
morphisms over `S` and `S'`, and assume both closed subschemes are the base change of the base
thickening: `X = S ×_{S'} X'` and `Y = S ×_{S'} Y'`. If `X' → S'` is flat and locally of finite
presentation, `Y' → S'` is locally of finite type and `f` is flat, then `f'` is flat; and at every
point the local ring of `Y'` is flat and essentially of finite presentation over the local ring of
`S'`.

## References

* [Stacks Project, Lemma 37.10.4 (Tag 0CF3)](https://stacks.math.columbia.edu/tag/0CF3)
* [Stacks Project, Lemma 10.128.9 (Tag 05UV)](https://stacks.math.columbia.edu/tag/05UV)
* [Stacks Project, Definition 37.2.1 (Tag 04EX)](https://stacks.math.columbia.edu/tag/04EX)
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
