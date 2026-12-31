/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/Coherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.Tags.StacksAttribute

/-!
# The category of coherent sheaves of modules

## Main definitions

* `AlgebraicGeometry.SheafOfModules.CoherentModules`: the full subcategory of the coherent sheaves
  of modules on a ringed space.

## References

* [Stacks Project, Tag 01BV](https://stacks.math.columbia.edu/tag/01BV)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.SheafOfModules

/-- The full subcategory of the coherent sheaves of modules on a ringed space. -/
@[stacks 01BV "the category Coh"]
abbrev CoherentModules {X : Type u} [TopologicalSpace X]
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :=
  ObjectProperty.FullSubcategory (C := _root_.SheafOfModules.{u} R) (fun M ↦ M.IsCoherent)

/-- An object of `CoherentModules R` is coherent. -/
instance {X : Type u} [TopologicalSpace X]
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (M : CoherentModules R) :
    M.obj.IsCoherent :=
  M.property

end AlgebraicGeometry.SheafOfModules
