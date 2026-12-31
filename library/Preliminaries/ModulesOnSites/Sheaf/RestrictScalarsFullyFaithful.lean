/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RestrictScalarsFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Restriction of scalars along a locally surjective morphism of sheaves of rings

## Main definitions

* `DCAG.SheafOfModules.ChangeOfRings.fullyFaithfulOfIsLocallySurjective`: restriction of scalars
  along a locally surjective morphism of sheaves of rings is fully faithful.

## References

* [Stacks Project, Tag 0930](https://stacks.math.columbia.edu/tag/0930)
-/

@[expose] public section

open CategoryTheory

universe v v' u u'

namespace DCAG.SheafOfModules.ChangeOfRings

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
variable {O O' : Sheaf J RingCat.{u}} (f : O ⟶ O')

/-- Restriction of scalars along any morphism of sheaves of rings is faithful. -/
instance faithful_restrictScalars :
    (SheafOfModules.restrictScalars.{v} f).Faithful where
  map_injective h :=
    SheafOfModules.hom_ext ((PresheafOfModules.restrictScalars f.hom).map_injective
      (congrArg SheafOfModules.Hom.val h))

/-- If `f : O ⟶ O'` is a locally surjective morphism of sheaves of rings, restriction of scalars
along `f` is fully faithful: an `O`-linear morphism between sheaves of `O'`-modules is `O'`-linear.
-/
noncomputable def fullyFaithfulOfIsLocallySurjective [Sheaf.IsLocallySurjective f] :
    (SheafOfModules.restrictScalars.{v} f).FullyFaithful where
  preimage {_G₁ G₂} g :=
    ⟨(PresheafOfModules.restrictHomEquivOfIsLocallySurjective f.hom G₂.isSheaf).symm g.val⟩
  map_preimage {_G₁ G₂} g := SheafOfModules.hom_ext
    ((PresheafOfModules.restrictHomEquivOfIsLocallySurjective f.hom
      G₂.isSheaf).apply_symm_apply g.val)
  preimage_map {_G₁ G₂} φ := SheafOfModules.hom_ext
    ((PresheafOfModules.restrictHomEquivOfIsLocallySurjective f.hom
      G₂.isSheaf).symm_apply_apply φ.val)

/-- Restriction of scalars along a locally surjective morphism of sheaves of rings is full. -/
instance full_restrictScalars [Sheaf.IsLocallySurjective f] :
    (SheafOfModules.restrictScalars.{v} f).Full :=
  (fullyFaithfulOfIsLocallySurjective.{v} f).full

end DCAG.SheafOfModules.ChangeOfRings

end
