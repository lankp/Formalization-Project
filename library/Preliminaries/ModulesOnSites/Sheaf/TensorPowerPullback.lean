/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackMonoidalSheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence

/-!
# Pullback and tensor powers of an invertible sheaf of modules

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

open DCAG.RingedSpace DCAG.PullbackTensorCoherence

open DCAG.SheafOfModules.TensorPower

universe u

namespace DCAG.TensorPowerPullback

/-- The structure presheaf of a ringed space is a sheaf. -/
abbrev isSheafStructure (Z : RingedSpace.{u, u}) :=
  (structureSheafRing Z).property

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (L : SheafOfModules.{u} (structureRingSheaf Y))
  [DCAG.SheafOfModules.IsInvertible Y.presheaf (isSheafStructure Y) L]

/-- The tensor product with an invertible sheaf of modules is an equivalence. -/
instance instIsEquivalenceTensorRightInvertible :
    ((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨Y.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ Y.presheaf (forget₂ CommRingCat RingCat)
        (isSheafStructure Y)⟩).flip.obj L).IsEquivalence :=
  isEquivalence_tensorRightFunctor Y.presheaf (isSheafStructure Y) L

/-- The tensor product with the pullback of an invertible sheaf of modules is an equivalence. -/
instance instIsEquivalenceTensorRightPullback :
    ((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
        (isSheafStructure X)⟩).flip.obj ((pullbackFunctor f).obj L)).IsEquivalence :=
  isEquivalence_tensorRightFunctor X.presheaf (isSheafStructure X) ((pullbackFunctor f).obj L)

/-- The isomorphism `f^*(M ⊗ L) ≅ f^* M ⊗ f^* L`. -/
def pullbackTensorFactorIso (M : SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackFunctor f).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨Y.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ Y.presheaf (forget₂ CommRingCat RingCat)
            (isSheafStructure Y)⟩).obj M).obj L) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (isSheafStructure X)⟩).obj ((pullbackFunctor f).obj M)).obj ((pullbackFunctor f).obj L) :=
  (asIso (pullbackTensorComparison f M L) :)

/-- The isomorphisms `f^*(M ⊗ L) ≅ f^* M ⊗ f^* L` for all `M`. -/
def tensorFactorComparison :
    TensorComparison Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
      (pullbackFunctor f) L :=
  fun M ↦ pullbackTensorFactorIso f L M

/-- The isomorphism `f^* O_Y ≅ O_X`. -/
def pullbackUnitSheafIso :
    (pullbackFunctor f).obj
        (SheafOfModules.unit
          (DCAG.SheafOfModules.TensorSheafification.structureSheaf Y.presheaf
            (isSheafStructure Y))) ≅
      SheafOfModules.unit
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf X.presheaf
          (isSheafStructure X)) :=
  DCAG.PullbackAlgebra.pullbackUnitIso f

/-- The isomorphism `f^*(L^{⊗ n}) ≅ (f^* L)^{⊗ n}`. -/
def pullbackIntPowIso (n : ℤ) :
    (pullbackFunctor f).obj (tensorPower Y.presheaf (isSheafStructure Y) L n) ≅
      tensorPower X.presheaf (isSheafStructure X) ((pullbackFunctor f).obj L) n :=
  mapTensorPowerIso Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
    (pullbackFunctor f) L (tensorFactorComparison f L) (pullbackUnitSheafIso f) n

/-- `pullbackIntPowIso` for `n = 0` is `f^* O_Y ≅ O_X`. -/
theorem pullbackIntPowIso_zero : pullbackIntPowIso f L 0 = pullbackUnitSheafIso f :=
  mapTensorPowerIso_zero Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
    (pullbackFunctor f) L (tensorFactorComparison f L) (pullbackUnitSheafIso f)

end DCAG.TensorPowerPullback
