/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/BoundedFlatRepresentative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The structure sheaf as a flat module

## Main definitions

* `DCAG.Cohomology.TorAmplitude.BoundedFlatRepresentative.structureSheafModule`: the structure
  sheaf of a ringed space as a module over itself.
* `DCAG.Cohomology.TorAmplitude.BoundedFlatRepresentative.tensorStructureSheafIso`: the tensor
  product with it on the right is the identity.

## Main results

* `DCAG.Cohomology.TorAmplitude.BoundedFlatRepresentative.isFlat_structureSheafModule`: it is flat.

## References

* [Stacks Project, Tag 05NI](https://stacks.math.columbia.edu/tag/05NI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TopologicalSpace
open StrictlyPerfect AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

namespace DCAG.Cohomology.TorAmplitude.BoundedFlatRepresentative

universe u

variable {X : RingedSpace.{u, u}}

/-- The structure sheaf of a ringed space, viewed as a module over itself. It is the unit of
the tensor product of `O_X`-modules. -/
def structureSheafModule (X : RingedSpace.{u, u}) : Modules X :=
  SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)

/-- **Tensoring on the right with the structure sheaf is the identity.** This is the right
unitor of the monoidal structure on `Mod(O_X)` whose tensor product is the sheaf tensor
product and whose unit is the structure sheaf. -/
def tensorStructureSheafIso (X : RingedSpace.{u, u}) :
    (DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj (structureSheafModule X) ≅
      𝟭 (Modules X) := by
  letI := SheafOfModules.monoidalCategorySheafTensor X.sheaf
  rw [show structureSheafModule X = 𝟙_ (Modules X) from
      (SheafOfModules.tensorUnit_sheafTensor X.sheaf).symm,
    show DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf = curriedTensor (Modules X) from
      (SheafOfModules.curriedTensor_sheafTensor X.sheaf).symm]
  exact MonoidalCategory.rightUnitorNatIso (Modules X)

/-- **The structure sheaf is a flat `O_X`-module.** Tensoring with it is the identity
functor. -/
theorem isFlat_structureSheafModule (X : RingedSpace.{u, u}) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf)
      (structureSheafModule X) :=
  DCAG.SheafOfModules.isFlat_of_exactFunctor_sheafTensorFlip X.sheaf _
    ((exactFunctor _ _).prop_of_iso (tensorStructureSheafIso X).symm
      (by rw [exactFunctor_iff]; exact ⟨inferInstance, inferInstance⟩))

end DCAG.Cohomology.TorAmplitude.BoundedFlatRepresentative

end
