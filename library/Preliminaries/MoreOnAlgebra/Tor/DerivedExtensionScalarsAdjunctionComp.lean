/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedExtensionScalarsAdjunctionComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

/-!
# The adjunction of a derived extension of scalars, and composition

Let `f : R →+* A` be a homomorphism of commutative rings and let `D` be a total derived
extension of scalars along `f`, in arbitrary models of the two derived categories. This file
records the adjunction `D ⊣ f_*` of Stacks 0GMT for the bundle `D`, the fact that a
bounded-above complex of flat modules computes `D`, and the composition of derived extensions of
scalars along `R → R₁ → R₂`: the composite of the two derived functors is the derived functor
of the composite, by uniqueness of left adjoints, and adjoint transposes compose accordingly.

## Main definitions

* `CochainComplex.DerivedExtensionScalars.derivedRestrictScalarsCompIso`: derived restriction
  of scalars along `φ₂` and then `φ₁` is derived restriction along `φ₂ ∘ φ₁`, in any models.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v w wR wA w₀ w₁ w₂

namespace CochainComplex.DerivedExtensionScalars

section Comp

variable {R R₁ R₂ : Type u} [CommRing R] [CommRing R₁] [CommRing R₂]
  [HasDerivedCategory.{w₀} (ModuleCat.{max v u} R)]
  [HasDerivedCategory.{w₁} (ModuleCat.{max v u} R₁)]
  [HasDerivedCategory.{w₂} (ModuleCat.{max v u} R₂)]

/-- Derived restriction of scalars along `φ₂` followed by derived restriction along `φ₁` is
derived restriction along `φ₂ ∘ φ₁`, in any models of the three derived categories. -/
def derivedRestrictScalarsCompIso (φ₁ : R →+* R₁) (φ₂ : R₁ →+* R₂) :
    (ModuleCat.restrictScalars.{max v u} φ₂).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{max v u} φ₁).mapDerivedCategory ≅
        (ModuleCat.restrictScalars.{max v u} (φ₂.comp φ₁)).mapDerivedCategory := by
  let F := ModuleCat.restrictScalars.{max v u} φ₂
  let G := ModuleCat.restrictScalars.{max v u} φ₁
  let H := ModuleCat.restrictScalars.{max v u} (φ₂.comp φ₁)
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{max v u} R₂) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ G.mapDerivedCategory)
    (DerivedCategory.Q ⋙ H.mapDerivedCategory)
    (F.mapDerivedCategory ⋙ G.mapDerivedCategory) H.mapDerivedCategory
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso
        (ModuleCat.restrictScalarsComp φ₁ φ₂).symm (ComplexShape.up ℤ)) _ ≪≫
      H.mapDerivedCategoryFactors.symm)

end Comp

end CochainComplex.DerivedExtensionScalars
