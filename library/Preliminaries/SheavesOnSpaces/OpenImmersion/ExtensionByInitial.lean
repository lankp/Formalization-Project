/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/OpenImmersion/ExtensionByInitial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Sheafify

/-!
# The stalks of the sheafification

## Main definitions

* `TopCat.Presheaf.ExtensionByInitial.stalkSheafifyIso`: a presheaf and its sheafification have
  the same stalks.
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace TopCat.Presheaf.ExtensionByInitial

variable {C : Type u} [Category.{v} C] [HasColimits.{v} C] {X : TopCat.{v}} [HasTerminal C]
  [HasWeakSheafify (Opens.grothendieckTopology X) C]

/-- The stalks of a presheaf and of its sheafification are isomorphic, by the morphism `P ⟶ P^#`. -/
noncomputable def stalkSheafifyIso (P : Presheaf C X) (x : X) :
    P.stalk x ≅
      stalk ((sheafToPresheaf (Opens.grothendieckTopology X) C).obj
        ((presheafToSheaf (Opens.grothendieckTopology X) C).obj P)) x := by
  have : IsIso ((stalkFunctor C x).map
      ((sheafificationAdjunction (Opens.grothendieckTopology X) C).unit.app P)) := by
    rw [sheafificationAdjunction_unit_app]
    exact stalkFunctor_map_unit_toSheafify_isIso x C P
  let e := asIso ((stalkFunctor C x).map
    ((sheafificationAdjunction (Opens.grothendieckTopology X) C).unit.app P))
  exact e

end TopCat.Presheaf.ExtensionByInitial
