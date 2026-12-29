/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteFactorization/FromSubalgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.UniversalProperty
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Finiteness

/-! # scratch -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.FiniteFactorization

/-- Surjectivity passes to a composite of ring maps. -/
theorem surjective_comp {R₁ R₂ R₃ : CommRingCat.{u}} {p : R₁ ⟶ R₂} {q : R₂ ⟶ R₃}
    (hp : Function.Surjective p) (hq : Function.Surjective q) :
    Function.Surjective (p ≫ q) := fun z => by
  obtain ⟨y, hy⟩ := hq z
  obtain ⟨x, hx⟩ := hp y
  exact ⟨x, by rw [ConcreteCategory.comp_apply, hx, hy]⟩

/-- A morphism restricted to an affine open of the target, over which its source is affine and
the map on sections is surjective, is a closed immersion. -/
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

end
