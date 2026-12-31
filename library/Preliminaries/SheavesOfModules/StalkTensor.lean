/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/StalkTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafify
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk

/-!
# The stalk of a sheaf of commutative rings, as a stalk of rings, is commutative

## Main definitions

* `DCAG.StalkTensor.commRingStalk`: the commutative ring of germs of a presheaf of commutative
  rings, the colimit being taken in the category of rings.
* `DCAG.StalkTensor.commRingStalkRingSheaf`: the same for the sheaf of rings that underlies a
  sheaf of commutative rings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

noncomputable section

namespace DCAG.StalkTensor

/-- The stalk of a presheaf of commutative rings, taken in the category of rings, is a commutative
ring. -/
instance commRingStalk {X : TopCat.{u}} (R : TopCat.Presheaf CommRingCat.{u} X) (x : X) :
    CommRing (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x)) :=
  { (inferInstance : Ring (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x))) with
    mul_comm := fun a b ↦ (SemilinearStalk.commStalkRingEquiv R x).injective
      (by rw [map_mul, map_mul, mul_comm]) }

/-- The stalk of the sheaf of rings that underlies a sheaf of commutative rings is a commutative
ring. -/
instance commRingStalkRingSheaf {X : TopCat.{u}}
    (R : CategoryTheory.Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (x : X) :
    CommRing ((TopCat.Presheaf.stalk (C := RingCat.{u})
      (DCAG.SheafOfModules.Tensor.ringSheaf R).obj x : RingCat.{u}) : Type u) :=
  commRingStalk R.obj x

end DCAG.StalkTensor

end

end
