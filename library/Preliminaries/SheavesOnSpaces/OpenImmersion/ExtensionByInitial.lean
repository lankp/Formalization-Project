/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/OpenImmersion/ExtensionByInitial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.Tags.StacksAttribute

/-!
# Extension by an initial object along an open immersion

Let `X` be a topological space and let `j : U → X` be the inclusion of an open subset.
For a category `C` with an initial object `e` and a presheaf `F` on `U` with values in
`C`, the *extension of `F` by `e`* is the presheaf on `X` given by

* `V ↦ F(V)` when `V ⊆ U`,
* `V ↦ e` when `V ⊄ U`,

with the obvious restriction maps. When `C` admits sheafification, the extension by `e`
of a sheaf on `U` is the sheafification of this presheaf.

## Main definitions

The restriction functor `j^{-1} : Sh(X) ⥤ Sh(U)` on sheaves is Mathlib's
`TopologicalSpace.Opens.sheafRestrict`.

## Main results

Since the zero object of a category of algebraic structures (abelian groups, modules over
a ring, …) is in particular initial, this covers the classical *extension by zero*.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace TopCat.Presheaf

variable {C : Type u} [Category.{v} C] [HasInitial C] {X : TopCat.{w}} (U : Opens X)

/-! ### Restriction as a left adjoint

For an open immersion `j`, restriction sits in an adjoint triple `j_! ⊣ j^{-1} ⊣ j_*`, and the
pushforward `j_*` is fully faithful. -/

/-! ### Stalks of the extension by an initial object -/

section Stalks

variable {C : Type u} [Category.{v} C] [HasInitial C] [HasColimits.{v} C] {X : TopCat.{v}}
  (U : Opens X)

section SheafifyStalks

variable [HasTerminal C] [HasWeakSheafify (Opens.grothendieckTopology X) C]

namespace ExtensionByInitial

/-- **Sheafification does not change stalks.** The unit `P ⟶ P^#` of the sheafification
adjunction induces an isomorphism on every stalk. -/
noncomputable def stalkSheafifyIso (P : Presheaf C X) (x : X) :
    P.stalk x ≅
      stalk ((sheafToPresheaf (Opens.grothendieckTopology X) C).obj
        ((presheafToSheaf (Opens.grothendieckTopology X) C).obj P)) x := by
  have h : IsIso ((stalkFunctor C x).map
      ((sheafificationAdjunction (Opens.grothendieckTopology X) C).unit.app P)) := by
    rw [sheafificationAdjunction_unit_app]
    exact stalkFunctor_map_unit_toSheafify_isIso x C P
  exact @asIso _ _ _ _ _ h

end ExtensionByInitial

end SheafifyStalks

end Stalks

end TopCat.Presheaf
