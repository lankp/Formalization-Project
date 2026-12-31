/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/StructureSheafModulesMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.Defs
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor

/-!
# The monoidal structure on modules on a ringed space

## Main definitions

* `DCAG.SheafOfModules.monoidalSpace'`, `DCAG.SheafOfModules.symmetricSpace'`,
  `DCAG.SheafOfModules.monoidalPreadditiveSpace'`, `DCAG.SheafOfModules.monoidalClosedSpace'`: the
  symmetric monoidal, additive and closed structures on the modules over the structure sheaf of a
  ringed space.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace DCAG.SheafOfModules

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The monoidal structure on `Mod(O_X)` whose tensor product is `⊗_{O_X}`. -/
local instance monoidalSpace' : MonoidalCategory (StructureSheafModules Rc) :=
  SheafOfModules.monoidalCategorySheafTensor (J := Opens.grothendieckTopology X) Rc

/-- `⊗_{O_X}` is symmetric. -/
local instance symmetricSpace' : SymmetricCategory (StructureSheafModules Rc) :=
  SheafOfModules.symmetricCategorySheafTensor (J := Opens.grothendieckTopology X) Rc

/-- `⊗_{O_X}` is bilinear on morphisms. -/
local instance monoidalPreadditiveSpace' : MonoidalPreadditive (StructureSheafModules Rc) :=
  SheafOfModules.monoidalPreadditiveSheafTensor (J := Opens.grothendieckTopology X) Rc

/-- `Mod(O_X)` is monoidal closed. -/
local instance monoidalClosedSpace' : MonoidalClosed (StructureSheafModules Rc) :=
  SheafOfModules.monoidalClosedSheafTensor (J := Opens.grothendieckTopology X) Rc

end DCAG.SheafOfModules

end
