/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/InvertibleTwistExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Equivalence
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerMultiplication
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Tensoring by an invertible module on a scheme

For an invertible module `ℒ` on a scheme `X`, the functor `ℳ ↦ ℳ ⊗ ℒ` is an additive equivalence of
`X.Modules` with itself.

## Main definitions

* `DCAG.SheafOfModules.Invertible.tensorModuleFunctor`: this functor.

## Implementation notes

The functor is `DCAG.SheafOfModules.TensorPower.tensorRightFunctor` with the type `X.Modules ⥤
X.Modules`, for which instance search finds the abelian structure and the derived category.

## References

* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.SheafOfModules (IsInvertible)
open DCAG.SheafOfModules.TensorSheafification (structureSheaf)

universe w v u

namespace DCAG.SheafOfModules.Invertible

/-! ### Tensoring by an invertible module on a scheme, as an equivalence -/

section Scheme

open AlgebraicGeometry

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertible X.presheaf X.ringCatSheaf.property L]

/-- Tensoring by an invertible `𝒪_X`-module `ℒ`, as an endofunctor of `X.Modules`. -/
def tensorModuleFunctor : X.Modules ⥤ X.Modules :=
  (DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
      (forget₂ CommRingCat RingCat) X.ringCatSheaf.property⟩).flip.obj L

/-- Tensoring by an invertible `𝒪_X`-module is an equivalence ([Stacks, Tag 01CS]). -/
instance tensorModuleFunctor_isEquivalence : (tensorModuleFunctor L).IsEquivalence :=
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor
    X.presheaf X.ringCatSheaf.property L

/-- Tensoring by an invertible `𝒪_X`-module is additive. -/
instance tensorModuleFunctor_additive : (tensorModuleFunctor L).Additive :=
  Functor.additive_of_isEquivalence _

end Scheme

end DCAG.SheafOfModules.Invertible
