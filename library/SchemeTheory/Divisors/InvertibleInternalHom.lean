/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/InvertibleInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible

/-!
# The underlying presheaf of a sheaf of modules

## Main definitions

* `valPresheaf`: the presheaf of modules of a sheaf of modules, over a presheaf of commutative
  rings.

## References

* [Stacks Project, Tag 0841](https://stacks.math.columbia.edu/tag/0841)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct

universe u w

namespace DCAG.SheafOfModules.Invertible

open DCAG.SheafOfModules (IsInvertible)
open DCAG.SheafOfModules.TensorSheafification
variable {C : Type u} [Category.{w} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

section Pairing

/-- The monoidal structure `PresheafOfModulesOfCommRing.monoidalCategory` on presheaves of
modules over the structure sheaf of rings. -/
local instance monoidalCategoryStructureSheaf :
    MonoidalCategory (_root_.PresheafOfModules.{w} (structureSheaf O hO).obj) :=
  _root_.PresheafOfModulesOfCommRing.monoidalCategory (R := O)

/-- The underlying presheaf of modules of a sheaf of modules, read over the presheaf of rings
`DCAG.ringPresheaf O` that indexes the presheaf-level constructions. -/
def valPresheaf (M : _root_.SheafOfModules.{w} (structureSheaf O hO)) :
    _root_.PresheafOfModules.{w} (ringPresheaf O) := M.val

/-- A morphism of sheaves of modules, read as a morphism of the underlying presheaves of
modules over `DCAG.ringPresheaf O`. -/
def valPresheafMap {M N : _root_.SheafOfModules.{w} (structureSheaf O hO)} (φ : M ⟶ N) :
    valPresheaf O hO M ⟶ valPresheaf O hO N := φ.val

end Pairing

end DCAG.SheafOfModules.Invertible

end
