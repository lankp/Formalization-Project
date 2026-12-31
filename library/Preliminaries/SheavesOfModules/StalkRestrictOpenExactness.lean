/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/StalkRestrictOpenExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.StalkRestrictOpen
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOfModules.StalkTensor

/-!
# Exactness of restriction and stalks on a ringed space

## Main results

* `AlgebraicGeometry.RingedSpace.additive_restrictModules`: restriction of modules to an open set is
  additive.
* `AlgebraicGeometry.RingedSpace.preservesFiniteLimits_restrictModules`: restriction of modules to
  an open set preserves finite limits.
* `AlgebraicGeometry.RingedSpace.preservesFiniteColimits_restrictModules`: restriction of modules to
  an open set preserves finite colimits.
* `AlgebraicGeometry.RingedSpace.additive_stalkFunctor`: the stalk of modules on a ringed space is
  additive.
* `AlgebraicGeometry.RingedSpace.preservesFiniteLimits_stalkFunctor`: the stalk of modules on a
  ringed space preserves finite limits.
* `AlgebraicGeometry.RingedSpace.preservesFiniteColimits_stalkFunctor`: the stalk of modules on a
  ringed space preserves finite colimits.
* `AlgebraicGeometry.RingedSpace.commRingStalkStructureSheafOfRings`: the stalk of the structure
  sheaf, taken in rings, is a commutative ring.

## Implementation notes

The other instances repeat these for `AlgebraicGeometry.RingedSpace.restrictModules`, for
`DCAG.SheafOfModules.Tensor.ringSheaf` and for points of an open subspace, where instance search
does not see through the definitions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open StrictlyPerfect

universe u

namespace AlgebraicGeometry.RingedSpace

variable (W : AlgebraicGeometry.RingedSpace.{u, u})

/-! ### Exactness of restriction to an open -/

/-- Restriction to an open set preserves finite limits, for
`AlgebraicGeometry.RingedSpace.restrictModules`. -/
instance preservesFiniteLimits_strictlyPerfectRestrictModules (U : Opens W.carrier) :
    PreservesFiniteLimits (AlgebraicGeometry.RingedSpace.restrictModules.{u, u, u} W U) :=
  StrictlyPerfect.preservesFiniteLimits_restrictModules.{u} U

/-- Restriction to an open set preserves finite colimits, for
`AlgebraicGeometry.RingedSpace.restrictModules`. -/
instance preservesFiniteColimits_strictlyPerfectRestrictModules (U : Opens W.carrier) :
    PreservesFiniteColimits (AlgebraicGeometry.RingedSpace.restrictModules.{u, u, u} W U) :=
  StrictlyPerfect.preservesFiniteColimits_restrictModules.{u} U

/-- Restriction of modules to an open set is additive. -/
instance additive_restrictModules (U : Opens W.carrier) :
    (AlgebraicGeometry.RingedSpace.restrictModules.{u, u, u} W U).Additive :=
  inferInstanceAs (AlgebraicGeometry.RingedSpace.restrictModules.{u, u, u} W U).Additive

/-- Restriction of modules to an open set preserves finite limits. -/
instance preservesFiniteLimits_restrictModules (U : Opens W.carrier) :
    PreservesFiniteLimits (AlgebraicGeometry.RingedSpace.restrictModules.{u, u, u} W U) :=
  StrictlyPerfect.preservesFiniteLimits_restrictModules.{u} U

/-- Restriction of modules to an open set preserves finite colimits. -/
instance preservesFiniteColimits_restrictModules (U : Opens W.carrier) :
    PreservesFiniteColimits (AlgebraicGeometry.RingedSpace.restrictModules.{u, u, u} W U) :=
  StrictlyPerfect.preservesFiniteColimits_restrictModules.{u} U

/-! ### Exactness of the stalk functor of a bare ringed space -/

/-- The stalk of modules on a ringed space is additive. -/
instance additive_stalkFunctor (y : W.carrier) :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafOfRings W) y).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The stalk of modules on a ringed space preserves finite limits. -/
instance preservesFiniteLimits_stalkFunctor (y : W.carrier) :
    PreservesFiniteLimits
      (AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafOfRings W) y) :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits _ y

/-- The stalk of modules on a ringed space preserves finite colimits. -/
instance preservesFiniteColimits_stalkFunctor (y : W.carrier) :
    PreservesFiniteColimits
      (AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafOfRings W) y) :=
  have := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
    (structureSheafOfRings W) y
  inferInstance

/-- The statement of `additive_stalkFunctor` for `DCAG.SheafOfModules.Tensor.ringSheaf`. -/
instance additive_stalkFunctor_tensorRingSheaf (y : W.carrier) :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} W.sheaf) y).Additive :=
  additive_stalkFunctor W y

/-- The statement of `preservesFiniteLimits_stalkFunctor` for
`DCAG.SheafOfModules.Tensor.ringSheaf`. -/
instance preservesFiniteLimits_stalkFunctor_tensorRingSheaf (y : W.carrier) :
    PreservesFiniteLimits (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} W.sheaf) y) :=
  preservesFiniteLimits_stalkFunctor W y

/-- The statement of `preservesFiniteColimits_stalkFunctor` for
`DCAG.SheafOfModules.Tensor.ringSheaf`. -/
instance preservesFiniteColimits_stalkFunctor_tensorRingSheaf (y : W.carrier) :
    PreservesFiniteColimits (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} W.sheaf) y) :=
  preservesFiniteColimits_stalkFunctor W y

variable (U : Opens W.carrier) {y : W.carrier}

/-- The statement of `additive_stalkFunctor` for an open subspace. -/
instance additive_stalkFunctor_restrict (hy : y ∈ U) :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (structureSheafOfRings (W.restrict U.isOpenEmbedding)) ⟨y, hy⟩).Additive :=
  additive_stalkFunctor _ _

/-- The statement of `preservesFiniteLimits_stalkFunctor` for an open subspace. -/
instance preservesFiniteLimits_stalkFunctor_restrict (hy : y ∈ U) :
    PreservesFiniteLimits (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (structureSheafOfRings (W.restrict U.isOpenEmbedding)) ⟨y, hy⟩) :=
  preservesFiniteLimits_stalkFunctor _ _

/-- The statement of `preservesFiniteColimits_stalkFunctor` for an open subspace. -/
instance preservesFiniteColimits_stalkFunctor_restrict (hy : y ∈ U) :
    PreservesFiniteColimits (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (structureSheafOfRings (W.restrict U.isOpenEmbedding)) ⟨y, hy⟩) :=
  preservesFiniteColimits_stalkFunctor _ _

/-! ### Commutativity of the stalk ring -/

/-- The stalk of the structure sheaf, taken in rings, is a commutative ring. -/
instance commRingStalkStructureSheafOfRings (y : W.carrier) :
    CommRing (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafOfRings W).obj y)) :=
  DCAG.StalkTensor.commRingStalk W.presheaf y

/-- The statement of `commRingStalkStructureSheafOfRings` for
`DCAG.SheafOfModules.Tensor.ringSheaf`. -/
instance commRingStalkTensorRingSheaf (y : W.carrier) :
    CommRing (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} W.sheaf).obj y)) :=
  commRingStalkStructureSheafOfRings W y

/-- The statement of `commRingStalkStructureSheafOfRings` for an open subspace. -/
instance commRingStalkStructureSheafOfRingsRestrict (hy : y ∈ U) :
    CommRing (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafOfRings (W.restrict U.isOpenEmbedding)).obj ⟨y, hy⟩)) :=
  commRingStalkStructureSheafOfRings _ _

end AlgebraicGeometry.RingedSpace

end
