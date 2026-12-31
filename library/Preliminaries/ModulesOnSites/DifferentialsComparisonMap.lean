/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/DifferentialsComparisonMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# The sheaf of rings of a sheaf of commutative rings

## Main definitions

* `DCAG.Sheaves.Differentials.ringSheaf`: the sheaf of rings underlying a sheaf of commutative
  rings.
-/

@[expose] public section

open CategoryTheory

namespace DCAG.Sheaves.Differentials

universe v u

/-- The sheaf of rings underlying a sheaf of commutative rings `O`. A sheaf of `O`-modules is a
`SheafOfModules` over it. -/
noncomputable abbrev ringSheaf {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (O : Sheaf J CommRingCat.{u}) : Sheaf J RingCat.{u} :=
  (sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u})).obj O

end DCAG.Sheaves.Differentials
