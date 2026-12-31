/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/TwistAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.Morphism.TwistMulLeg
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaRestrictionSections

/-!
# The product of the inverse image of a graded algebra

For a morphism of schemes `f : X ⟶ Y` and a graded algebra `A` on `Y`, the products
`f^*A_i ⊗ f^*A_j ⟶ f^*A_{i+j}` of `f^*A` are the inverse images of those of `A`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjMapTwist.comparison_comp_mulSheaf_pullbackGradedAlgebra`
* `DCAG.AlgebraicGeometry.RelativeProjMapTwist.mulSheaf_pullbackGradedAlgebra_eq_pbMul`

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.RingedSpace PresheafOfModules RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.ProjMapCard
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.RelativeProjMapTwist

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {X Y : Scheme.{u}}

/-- The comparison `f^*(A_i ⊗ A_j) ≅ f^*A_i ⊗ f^*A_j` followed by the product of `f^*A` is the
inverse image of the product of `A`. -/
theorem comparison_comp_mulSheaf_pullbackGradedAlgebra (f : X ⟶ Y)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y.toRingedSpace)) (i j : ℤ) :
    (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).hom.app
          (A.piece i, A.piece j) ≫
        SheafOfModules.GradedAlgebra.mulSheaf
          (DCAG.RingedSpace.pullbackGradedAlgebra f.toLRSHom.toShHom A) i j =
      (Scheme.Modules.pullback f).map (SheafOfModules.GradedAlgebra.mulSheaf A i j) := by
  refine pullbackTensor_hom_ext f.toLRSHom.toShHom (A.piece i) (A.piece j) _ _ fun V a b ↦ ?_
  refine Eq.trans
    (congrArg
      (Hom.app (SheafOfModules.GradedAlgebra.mulSheaf
        (DCAG.RingedSpace.pullbackGradedAlgebra f.toLRSHom.toShHom A) i j).val
        (op ((opensMap f.toLRSHom.toShHom).obj V)))
      (comparison_pullbackUnit_tensorSheafUnit f.toLRSHom.toShHom
        (A.piece i) (A.piece j) V a b)) ?_
  refine Eq.trans
    (SheafOfModules.GradedAlgebra.mulSheaf_unit
      (DCAG.RingedSpace.pullbackGradedAlgebra f.toLRSHom.toShHom A) i j
      (op ((opensMap f.toLRSHom.toShHom).obj V))
      (pullbackUnit f.toLRSHom.toShHom (A.piece i) (op V) a)
      (pullbackUnit f.toLRSHom.toShHom (A.piece j) (op V) b)) ?_
  refine Eq.trans
    (DCAG.RingedSpace.pullbackGradedAlgebra_mul_pullbackUnit
      f.toLRSHom.toShHom A i j V a b) ?_
  refine Eq.trans
    (congrArg (pullbackUnit f.toLRSHom.toShHom (A.piece (i + j)) (op V))
      (SheafOfModules.GradedAlgebra.mulSheaf_unit A i j (op V) a b).symm) ?_
  exact (pullbackUnit_naturality f.toLRSHom.toShHom
    (SheafOfModules.GradedAlgebra.mulSheaf A i j) (op V)
    (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
        Y.toRingedSpace.sheaf).unit.app
      (PresheafOfModules.tensorObj (O := (Y.toRingedSpace).presheaf)
        ((A.piece i)).val ((A.piece j)).val)) (op V) (a ⊗ₜ b))).symm

/-- The product of `f^*A` is the inverse image `DCAG.AlgebraicGeometry.TwistMulLeg.pbMul` of the
product of `A`. -/
theorem mulSheaf_pullbackGradedAlgebra_eq_pbMul (f : X ⟶ Y)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y.toRingedSpace)) (i j : ℤ) :
    SheafOfModules.GradedAlgebra.mulSheaf
        (DCAG.RingedSpace.pullbackGradedAlgebra f.toLRSHom.toShHom A) i j =
      TwistMulLeg.pbMul f (SheafOfModules.GradedAlgebra.mulSheaf A i j) :=
  (Iso.cancel_iso_hom_left ((DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).app
      (A.piece i, A.piece j)) _ _).mp
    ((comparison_comp_mulSheaf_pullbackGradedAlgebra f A i j).trans
      (TwistMulLeg.comparison_comp_pbMul f (SheafOfModules.GradedAlgebra.mulSheaf A i j)).symm)

end DCAG.AlgebraicGeometry.RelativeProjMapTwist
