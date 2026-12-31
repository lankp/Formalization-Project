/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Sheafification of presheaves of modules over a sheaf of rings

## Main definitions

* `DCAG.SheafOfModules.FreeSheafification.shf`: this functor.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe v u u'

namespace DCAG.SheafOfModules.FreeSheafification

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The sheafification of presheaves of modules over `R.obj`. -/
noncomputable abbrev shf : PresheafOfModules.{u} R.obj ⥤ SheafOfModules.{u} R :=
  PresheafOfModules.sheafification (J := J) (𝟙 R.obj)

end DCAG.SheafOfModules.FreeSheafification

end
