/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentMayerVietoris.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic

/-!
# Additivity of the maps between derived morphism sets of a factorisation

For morphisms `f ≫ g = k` of schemes, derived pullback along `f` induces a map
`Hom(Lg^*K, Lg^*L) ⟶ Hom(Lk^*K, Lk^*L)`.  It is additive.

## Main results

* `DCAG.DerivedPullback.schemeFactorHom_add`: the map is additive.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe w u

namespace DCAG.DerivedPullback

variable {X Y Z : Scheme.{u}}

/-- **For morphisms `f ≫ g = k` of schemes, the map `Hom(Lg^*K, Lg^*L) ⟶ Hom(Lk^*K, Lk^*L)` is
additive.** -/
theorem schemeFactorHom_add (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)))
    (φ φ' : (derivedPullback g.toLRSHom.toShHom).obj K ⟶
      (derivedPullback g.toLRSHom.toShHom).obj L) :
    schemeFactorHom f g k h K L (φ + φ') =
      schemeFactorHom f g k h K L φ + schemeFactorHom f g k h K L φ' := by
  simp only [schemeFactorHom, Iso.homCongr_apply, Functor.map_add, Preadditive.comp_add,
    Preadditive.add_comp]

end DCAG.DerivedPullback

end
