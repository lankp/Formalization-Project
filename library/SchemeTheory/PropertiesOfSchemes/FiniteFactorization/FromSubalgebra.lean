/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteFactorization/FromSubalgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.UniversalProperty
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Finiteness

/-!
# Closed immersions over an affine open

## Main results

* `DCAG.FiniteFactorization.isClosedImmersion_morphismRestrict`: a morphism `h : X ⟶ Y` is a closed
  immersion over an affine open `Z` if `h⁻¹(Z)` is affine and the map on sections over `Z` is
  surjective.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.FiniteFactorization

/-- A composite of surjective ring homomorphisms is surjective. -/
theorem surjective_comp {R₁ R₂ R₃ : CommRingCat.{u}} {p : R₁ ⟶ R₂} {q : R₂ ⟶ R₃}
    (hp : Function.Surjective p) (hq : Function.Surjective q) :
    Function.Surjective (p ≫ q) := fun z ↦ by
  obtain ⟨y, hy⟩ := hq z
  obtain ⟨x, hx⟩ := hp y
  exact ⟨x, by rw [ConcreteCategory.comp_apply, hx, hy]⟩

/-- Let `Z` be an affine open of the target of `h` whose inverse image is affine. If the map on
sections over `Z` is surjective, then `h` is a closed immersion over `Z`. -/
theorem isClosedImmersion_morphismRestrict {X Y : Scheme.{u}} (h : X ⟶ Y) (Z : Y.Opens)
    (hZ : IsAffineOpen Z) (hXZ : IsAffineOpen (h ⁻¹ᵁ Z))
    (hs : Function.Surjective (h.app Z)) : IsClosedImmersion (h ∣_ Z) := by
  have : IsAffine Z.toScheme := hZ
  have : IsAffine (h ⁻¹ᵁ Z).toScheme := hXZ
  have hs' : Function.Surjective (h.app (Z.ι ''ᵁ ⊤)) := by
    rw [Scheme.Opens.ι_image_top]; exact hs
  refine IsClosedImmersion.of_surjective_of_isAffine _ ?_
  rw [morphismRestrict_appTop]
  exact surjective_comp hs' (ConcreteCategory.bijective_of_isIso
    (X.presheaf.map (eqToHom (image_morphismRestrict_preimage h Z ⊤)).op)).2

end DCAG.FiniteFactorization
