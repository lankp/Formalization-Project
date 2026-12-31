/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorComparisonBraided.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafBraidingSections
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The pullback of modules on ringed spaces is braided

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace PresheafOfModules

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.PullbackTensorCoherence

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

/-- The braided structure on sheaves of modules. -/
@[instance_reducible]
noncomputable def braidedCategory (Z : RingedSpace.{u, u}) :
    BraidedCategory (SheafOfModules.{u} (structureRingSheaf Z)) :=
  DCAG.SheafOfModules.Strict.braidedCategory Z.presheaf
    (structureSheafRing Z).property

attribute [local instance] braidedCategory

section Sections

variable (Z : RingedSpace.{u, u}) (A B : SheafOfModules.{u} (structureRingSheaf Z))

/-- The braiding sends `a ⊗ b` to `b ⊗ a`. -/
theorem braiding_tmul (U : (Opens Z.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U) :
    (β_ A B).hom.val.app U (tmul Z A B U a b) = tmul Z B A U b a :=
  DCAG.SheafOfModules.braiding_tensorSectionsAt Z.presheaf
    (structureSheafRing Z).property U A B a b

end Sections

section Pullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (A B : SheafOfModules.{u} (structureRingSheaf Y))

/-- The isomorphism `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B` respects the braidings. -/
theorem pullbackTensorComparison_braiding :
    (pullbackFunctor f).map (β_ A B).hom ≫ pullbackTensorComparison f B A =
      pullbackTensorComparison f A B ≫
        (β_ ((pullbackFunctor f).obj A) ((pullbackFunctor f).obj B)).hom :=
  pullback_tensor_hom_ext f fun U a b ↦ by
    rw [SheafOfModules.comp_val_app_apply, SheafOfModules.comp_val_app_apply,
      pullbackUnit_naturality, braiding_tmul, pullbackTensorComparison_pullbackUnit,
      pullbackTensorComparison_pullbackUnit, braiding_tmul]

end Pullback

end DCAG.PullbackTensorCoherence
