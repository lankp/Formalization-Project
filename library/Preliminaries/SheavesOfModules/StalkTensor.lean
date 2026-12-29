/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/StalkTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk

/-!
# The stalk of a tensor product of sheaves of modules, in the K-flatness spelling

On a ringed space `(X, 𝒪_X)`, the sheafified tensor product
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf`, whose stalks are
`F_x ⊗_{𝒪_{X,x}} G_x`, is definitionally the value of the bifunctor
`DCAG.SheafOfModules.Tensor.sheafTensor`. The `RingCat`-valued stalk of a sheaf of commutative
rings is a commutative ring.

## Main results

* `DCAG.StalkTensor.commRing_stalk`,
  `DCAG.StalkTensor.commRing_stalk_ringSheaf`: the `RingCat`-valued stalk of a sheaf of
  commutative rings is a commutative ring.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

noncomputable section

namespace DCAG.StalkTensor

/-- The `RingCat`-valued stalk of a presheaf of commutative rings is a commutative ring. -/
instance commRing_stalk {X : TopCat.{u}} (R : TopCat.Presheaf CommRingCat.{u} X) (x : X) :
    CommRing (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x)) :=
  { (inferInstance : Ring (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x))) with
    mul_comm := fun a b => (SemilinearStalk.commStalkRingEquiv R x).injective
      (by rw [map_mul, map_mul, mul_comm]) }

/-- The `RingCat`-valued stalk of the underlying sheaf of rings
`(DCAG.SheafOfModules.Tensor.ringSheaf R).obj` of a sheaf of commutative rings `R` is a
commutative ring. -/
instance commRing_stalk_ringSheaf {X : TopCat.{u}}
    (R : CategoryTheory.Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (x : X) :
    CommRing ((TopCat.Presheaf.stalk (C := RingCat.{u})
      (DCAG.SheafOfModules.Tensor.ringSheaf R).obj x : RingCat.{u}) : Type u) :=
  commRing_stalk R.obj x

end DCAG.StalkTensor

end

end
