/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SliceRestrictionMonoidalSheafTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree

/-!
# Restriction of modules to an object is monoidal

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace DCAG.SheafOfModules.SliceRestriction

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  (R : Sheaf J CommRingCat.{max u v}) (U : C)
  [HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

/-- The restriction of sheaves of modules to `U` is a monoidal functor. -/
@[instance_reducible]
def overFunctorMonoidalSheafTensor :
    @Functor.Monoidal _ _ (_root_.SheafOfModules.monoidalCategorySheafTensor R) _ _
      (_root_.SheafOfModules.monoidalCategorySheafTensor (R.over U))
      (_root_.SheafOfModules.overFunctor.{max u v}
        (DCAG.SheafOfModules.Tensor.ringSheaf R) U) :=
  @Functor.Monoidal.instComp _ _ (_root_.SheafOfModules.monoidalCategorySheafTensor R) _ _
      (DCAG.SheafOfModules.Strict.monoidalCategory R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)) _ _
      (_root_.SheafOfModules.monoidalCategorySheafTensor (R.over U)) (𝟭 _) _
      (_root_.SheafOfModules.idMonoidalSheafTensorToStrict R)
    (@Functor.Monoidal.instComp _ _
      (DCAG.SheafOfModules.Strict.monoidalCategory R.obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R)) _ _
      (DCAG.SheafOfModules.Strict.monoidalCategory (R.over U).obj
        (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf (R.over U))) _ _
      (_root_.SheafOfModules.monoidalCategorySheafTensor (R.over U))
      (_root_.SheafOfModules.overFunctor.{max u v}
        (DCAG.SheafOfModules.Tensor.ringSheaf R) U) (𝟭 _)
      (overFunctorStrictMonoidal R.obj (DCAG.SheafOfModules.Strict.isSheaf_ringSheaf R) U)
      (_root_.SheafOfModules.idMonoidalStrictToSheafTensor (R.over U)))

end DCAG.SheafOfModules.SliceRestriction
