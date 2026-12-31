/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulesMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal

/-!
# The tensor product of modules on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.modulesMonoidalCategory`: the monoidal category of `𝒪_F`-modules.
* `AlgebraicGeometry.Space.modulesTensorObjIso`: the tensor product of `modulesMonoidalCategory` is
  the sheafification of that of the sections.
* `AlgebraicGeometry.Space.modulesBraidedCategory`: the braiding of the tensor product of
  `𝒪_F`-modules.

## Main results

* `AlgebraicGeometry.Space.structureRingPresheaf_isSheaf`: the structure sheaf of an algebraic space
  is a sheaf of rings.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The structure sheaf of an algebraic space is a sheaf of rings. -/
theorem structureRingPresheaf_isSheaf :
    Presheaf.IsSheaf (SmallEtale.topology B S hS F)
      (DCAG.ringPresheaf (structureSheaf B S hS F
        hF).obj) :=
  ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).property

/-- The monoidal category of `𝒪_F`-modules. -/
@[instance_reducible]
noncomputable def modulesMonoidalCategory :
    MonoidalCategory (Modules.{u, u} B S hS F hF) :=
  DCAG.SheafOfModules.monoidalCategory (structureSheaf B S hS F hF).obj
    (structureRingPresheaf_isSheaf B S hS F hF)

attribute [local instance] modulesMonoidalCategory

/-- The tensor product of `modulesMonoidalCategory` is the sheafification of that of the sections.
-/
noncomputable def modulesTensorObjIso (G G' : Modules.{u, u} B S hS F hF) :
    G ⊗ G' ≅ ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      (structureSheaf B S hS F hF)).obj G).obj G' :=
  DCAG.SheafOfModules.tensorObjIso (structureSheaf B S hS F hF).obj
    (structureRingPresheaf_isSheaf B S hS F hF) G G'

/-- The braiding of the tensor product of `𝒪_F`-modules. -/
@[instance_reducible]
noncomputable def modulesBraidedCategory :
    BraidedCategory (Modules.{u, u} B S hS F hF) :=
  DCAG.SheafOfModules.braidedCategory (structureSheaf B S hS F hF).obj
    (structureRingPresheaf_isSheaf B S hS F hF)

end AlgebraicGeometry.Space

end
