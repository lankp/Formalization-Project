/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/LocallyBijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Locally bijective morphisms of sheaves of modules

## Main results

* `DCAG.SheafOfModules.isIso_of_isLocallyBijective`: a morphism of sheaves of modules that is
  locally injective and locally surjective is an isomorphism.

## References

* [Stacks Project, Tag 03CY](https://stacks.math.columbia.edu/tag/03CY)
* [Stacks Project, Section 03CX](https://stacks.math.columbia.edu/tag/03CX)
-/

@[expose] public section

open CategoryTheory

universe v v' u u'

namespace DCAG.SheafOfModules

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}

/-- A morphism of sheaves of modules that is locally injective and locally surjective is an
isomorphism. -/
theorem isIso_of_isLocallyBijective {M N : SheafOfModules.{v} R} (f : M ⟶ N)
    [PresheafOfModules.IsLocallyInjective J f.val]
    [PresheafOfModules.IsLocallySurjective J f.val] :
    IsIso f := by
  have hi : Sheaf.IsLocallyInjective ((_root_.SheafOfModules.toSheaf.{v} R).map f) :=
    inferInstanceAs (Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf R.obj).map f.val))
  have hs : Sheaf.IsLocallySurjective ((_root_.SheafOfModules.toSheaf.{v} R).map f) :=
    inferInstanceAs (Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R.obj).map f.val))
  have : IsIso ((_root_.SheafOfModules.toSheaf.{v} R).map f) :=
    (Sheaf.isLocallyBijective_iff_isIso
      ((_root_.SheafOfModules.toSheaf.{v} R).map f)).1 ⟨hi, hs⟩
  exact isIso_of_reflects_iso f (_root_.SheafOfModules.toSheaf.{v} R)

end DCAG.SheafOfModules

end
