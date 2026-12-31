/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/ExtensionModelIsoComponent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorBaseChangeBridge
import all Preliminaries.MoreOnAlgebra.TensorBaseChangeBridge

/-!
# Components of the comparison of two models of derived extension of scalars

The isomorphism `Dualizing.extensionModelIso` between two models of derived extension of scalars is
compatible with their comparison maps to termwise extension of scalars.

## Main results

* `Dualizing.extensionModelIso_hom_app_comp_comparison`: the defining identity — on a localized
  complex the comparison carries `comparison` back to `D.comparison`.
-/

section ExtensionModelComponent

open CategoryTheory DCAG.DerivedHom

namespace Dualizing

universe uR uA uM

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
    DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [hF : F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]
  (D : CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.{uR,
    max uR uA uM, uA} f)

/-- The defining identity of the comparison of two models of derived extension of scalars.
On a localized complex `Q X`, the component of `Dualizing.extensionModelIso` followed by the
comparison `comparison` of the model `F` is the comparison `D.comparison` of the total derived
model `D`. -/
public theorem extensionModelIso_hom_app_comp_comparison
    (X : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ) :
    (extensionModelIso.{uR, uA, uM} f F comparison D).hom.app (DerivedCategory.Q.obj X) ≫
        comparison.app X =
      D.comparison.app X :=
  (Functor.leftDerivedNatTrans_app D.functor F D.comparison comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ)) (𝟙 _)
    X).trans (Category.comp_id _)

end Dualizing

end ExtensionModelComponent
