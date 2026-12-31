/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/AdicQuotientModuleTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Inclusions between submodules of a sheaf of modules

## Main definitions

* `DCAG.SheafOfModules.Submodule.homOfLE`: the inclusion of a submodule of a sheaf of modules into a
  larger one.

## References

* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w u₁ v₁

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {M : _root_.SheafOfModules.{v} R}

/-- The inclusion of a submodule of a sheaf of modules into a larger one. -/
def Submodule.homOfLE {N₁ N₂ : M.Submodule} (h : N₁ ≤ N₂) :
    N₁.toSheafOfModules ⟶ N₂.toSheafOfModules :=
  ⟨PresheafOfModules.Submodule.homOfLE (_root_.SheafOfModules.Submodule.le_iff.1 h)⟩

/-- The morphism of presheaves of modules underlying `Submodule.homOfLE h` is the inclusion. -/
@[simp]
lemma Submodule.homOfLE_val {N₁ N₂ : M.Submodule} (h : N₁ ≤ N₂) :
    (Submodule.homOfLE h).val =
      PresheafOfModules.Submodule.homOfLE (_root_.SheafOfModules.Submodule.le_iff.1 h) :=
  rfl

/-- The inclusion of `N₁` into `N₂`, followed by that of `N₂` into `M`, is the inclusion of `N₁`
into `M`. -/
@[reassoc (attr := simp)]
lemma Submodule.homOfLE_comp_ι {N₁ N₂ : M.Submodule} (h : N₁ ≤ N₂) :
    Submodule.homOfLE h ≫ N₂.ι = N₁.ι :=
  rfl

/-- The inclusion of a submodule into a larger one is a monomorphism. -/
instance Submodule.mono_homOfLE {N₁ N₂ : M.Submodule} (h : N₁ ≤ N₂) :
    Mono (Submodule.homOfLE h) :=
  (_root_.SheafOfModules.forget R).mono_of_mono_map
    (inferInstanceAs (Mono (PresheafOfModules.Submodule.homOfLE
      (_root_.SheafOfModules.Submodule.le_iff.1 h))))

end DCAG.SheafOfModules

end
