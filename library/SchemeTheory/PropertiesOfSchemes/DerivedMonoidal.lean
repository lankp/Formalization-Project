/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/DerivedMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove

/-!
# The symmetric monoidal derived category of a scheme

The derived tensor product makes the derived category of a ringed site a symmetric monoidal category
([Stacks, Tag 0FPT]).  This file has it for the site of opens of a scheme.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedMonoidal`: the derived tensor product on `D(𝒪_X)`
* `AlgebraicGeometry.Scheme.Modules.derivedSymmetric`: its symmetry
* `AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal`: the same structure with tensor
  product equal to that of [Stacks, Tag 06YU] and unit equal to `𝒪_X[0]`

## Main results

* `AlgebraicGeometry.Scheme.Modules.curriedTensor_canonicalDerivedMonoidal`
* `AlgebraicGeometry.Scheme.Modules.tensorUnit_canonicalDerivedMonoidal`

## Implementation notes

The structures are not global instances, so that a derived category has only one where it is used.
The model of the derived category is an argument.  `X.Modules` is unfolded in this file, since the
constructions are stated for `SheafOfModules`.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

attribute [local implicit_reducible] _root_.AlgebraicGeometry.Scheme.Modules
  _root_.AlgebraicGeometry.Scheme.Modules.Hom _root_.AlgebraicGeometry.Scheme.Modules.instCategory
  _root_.AlgebraicGeometry.SheafedSpace.sheaf TopCat.Sheaf CategoryTheory.sheafCompose

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable (X : Scheme.{u})

variable [derivedModel : HasDerivedCategory.{w} X.Modules]

/-- The monoidal structure on the derived category of a scheme given by the derived tensor product
([Stacks, Tag 0FPT]). -/
@[instance_reducible]
def derivedMonoidal : MonoidalCategory (DerivedCategory X.Modules) :=
  @DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal _ _ _ X.sheaf _ _ derivedModel

/-- The symmetry of the derived tensor product on a scheme, induced by that of complexes. -/
@[instance_reducible]
def derivedSymmetric :
    @SymmetricCategory (DerivedCategory X.Modules) _ (derivedMonoidal X) :=
  @DCAG.SheafOfModules.DerivedMonoidal.derivedSymmetric _ _ _ X.sheaf _ _ derivedModel

/-- The monoidal structure on the derived category of a scheme whose tensor product is that of
[Stacks, Tag 06YU] and whose unit is `𝒪_X[0]`, both as equalities. -/
@[instance_reducible]
def canonicalDerivedMonoidal : MonoidalCategory (DerivedCategory X.Modules) :=
  @DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal _ _ _ X.sheaf _ _ derivedModel

/-- The tensor product of `canonicalDerivedMonoidal` is the derived tensor product of [Stacks, Tag
06YU]. -/
theorem curriedTensor_canonicalDerivedMonoidal :
    @curriedTensor (DerivedCategory X.Modules) _ (canonicalDerivedMonoidal X) =
      @DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        _ _ _ X.sheaf _ _ derivedModel
        (DCAG.SheafOfModules.Tensor.sheafTensor_additive X.sheaf)
        (fun moduleSheaf ↦
          DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive X.sheaf moduleSheaf)
        (fun leftComplex rightComplex ↦
          DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor X.sheaf
            leftComplex rightComplex) :=
  @DCAG.SheafOfModules.DerivedMonoidal.curriedTensor_canonicalDerivedMonoidal
    _ _ _ X.sheaf _ _ derivedModel

/-- The unit of `canonicalDerivedMonoidal` is the structure sheaf in degree zero. -/
theorem tensorUnit_canonicalDerivedMonoidal :
    @tensorUnit (DerivedCategory X.Modules) _
        (canonicalDerivedMonoidal X).toMonoidalCategoryStruct =
      (DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf) :=
  @DCAG.SheafOfModules.DerivedMonoidal.tensorUnit_canonicalDerivedMonoidal
    _ _ _ X.sheaf _ _ derivedModel

end AlgebraicGeometry.Scheme.Modules
