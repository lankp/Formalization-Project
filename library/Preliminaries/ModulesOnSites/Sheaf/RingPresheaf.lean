/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorEncodings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Sites.Whiskering
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# The presheaf of rings of a sheaf of commutative rings
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w z a

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The presheaf of rings of a sheaf of commutative rings is a sheaf. -/
theorem isSheaf_ringPresheaf (O : Sheaf J CommRingCat.{w}) :
    Presheaf.IsSheaf J (ringPresheaf O.obj) :=
  GrothendieckTopology.HasSheafCompose.isSheaf O.obj O.property

end DCAG.SheafOfModules
