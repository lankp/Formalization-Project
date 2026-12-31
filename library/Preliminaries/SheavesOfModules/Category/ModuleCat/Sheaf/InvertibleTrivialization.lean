/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleTrivialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace

/-!
# Stalks of a morphism of modules, as groups and as modules

## Main results

* `DCAG.SheafOfModules.bijective_stalkFunctor_iff`: the homomorphisms of stalks of a morphism of
  modules, as groups and as modules, are bijective at the same time.
-/

@[expose] public section

open CategoryTheory TensorProduct Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

open DCAG.SheafOfModules.TensorStalkRingedSpace

variable {X : RingedSpace.{u, u}}

/-- The homomorphisms of stalks of a morphism of modules, as groups and as modules, are bijective at
the same time. -/
lemma bijective_stalkFunctor_iff (F G : _root_.SheafOfModules.{u} (structureSheafRing X))
    (φ : F ⟶ G) (x : X.carrier) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((_root_.SheafOfModules.toSheaf (structureSheafRing X)).map φ).hom)
      ↔ Function.Bijective (stalkMapL X F.val G.val φ.val x) := Iff.rfl

end DCAG.SheafOfModules
