/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EtaSheafPullbackIncl.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EtaSheafPullback
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.Tags.StacksAttribute

/-!
# The pullback of the inclusion of an ideal sheaf
-/

@[expose] public section

attribute [local instance_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.TensorSheafification.structureSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory

open scoped TensorProduct

open RingedSpaceModuleAdjunction (opensMap modulePullbackObjUnitIso)

open DCAG.RingedSpace (pullbackFunctor comparisonBifunctorIso pullbackUnit pullbackUnit_smul
  pullbackUnit_naturality sharp structureRingSheaf)

open DCAG.PullbackTensorCoherence (tmul pullbackTensorComparison pullback_tensor_hom_ext
  pullbackTensorComparison_pullbackUnit)

universe u

namespace DCAG.IdealTorsion.Eta

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

/-- The morphism `f^* I ⟶ f^* O_Y ≅ O_X` of an ideal `I ⟶ O_Y`. -/
noncomputable def pullbackIdealIncl
    (I : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)))
    (ι : I ⟶ SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf))) :
    (pullbackFunctor f).obj I ⟶
      SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) :=
  (pullbackFunctor f).map ι ≫ (modulePullbackObjUnitIso f).hom

/-- `pullbackIdealIncl` takes the pullback of a section `a` of `I` to its image under `f♯`. -/
theorem idealSection_pullbackIdealIncl
    (I : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)))
    (ι : I ⟶ SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)))
    (U : (Opens Y.carrier)ᵒᵖ)
    (a : I.val.obj U) :
    DCAG.IdealTorsion.idealSection X (pullbackIdealIncl f I ι) ((opensMap f).op.obj U)
        (pullbackUnit f I U a) =
      sharp f U (DCAG.IdealTorsion.idealSection Y ι U a) :=
  (pullbackUnit_naturality f ι U a ▸
      DCAG.PullbackAlgebra.pullbackUnitIso_hom_pullbackUnit f U
        (DCAG.IdealTorsion.idealSection Y ι U a) :
    (modulePullbackObjUnitIso f).hom.val.app ((opensMap f).op.obj U)
        (((pullbackFunctor f).map ι).val.app ((opensMap f).op.obj U)
          (pullbackUnit f I U a)) =
      sharp f U (DCAG.IdealTorsion.idealSection Y ι U a))

end DCAG.IdealTorsion.Eta
