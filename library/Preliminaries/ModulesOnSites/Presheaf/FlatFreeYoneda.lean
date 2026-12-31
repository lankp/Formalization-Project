/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/FlatFreeYoneda.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.ObjectwiseFlat

/-!
# The presheaf extension by zero of the structure sheaf is flat

Let `O` be a presheaf of commutative rings on a category and `U` an object. The extension by zero of
the structure presheaf from the slice over `U` is the free presheaf of modules on the presheaf of
sets represented by `U`.

## Main results

* `DCAG.PresheafOfModules.FlatFreeYoneda.isFlat_freeObj`: the free presheaf of modules on a presheaf
  of sets is flat.
* `DCAG.PresheafOfModules.FlatFreeYoneda.isFlat_freeYoneda`: the case of a representable presheaf.

## References

* [Stacks Project, Tag 03EV](https://stacks.math.columbia.edu/tag/03EV)
* [Stacks Project, Tag 03ES](https://stacks.math.columbia.edu/tag/03ES)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u w

namespace DCAG.PresheafOfModules.FlatFreeYoneda

open AlgebraicGeometry.SheafOfModules

variable {C : Type u} [Category.{v} C]

/-! ### The free presheaf of modules on a presheaf of types is flat -/

section Free

variable (O : Cᵒᵖ ⥤ CommRingCat.{w})

/-- The free presheaf of `O`-modules on a presheaf of sets is flat. -/
lemma isFlat_freeObj (F : Cᵒᵖ ⥤ Type w) :
    PresheafOfModules.IsFlat (_root_.PresheafOfModules.freeObj (R := ringPresheaf O) F) :=
  PresheafOfModules.isFlat_of_objectwise_flat _ fun _ ↦ Module.Flat.finsupp _

end Free

/-! ### `j_{U!}O_U` is flat -/

section Yoneda

/-- The free presheaf of `O`-modules on the presheaf represented by `U` is flat. -/
theorem isFlat_freeYoneda (O : Cᵒᵖ ⥤ CommRingCat.{v}) (U : C) :
    PresheafOfModules.IsFlat
      (_root_.PresheafOfModules.freeObj (R := ringPresheaf O) (yoneda.obj U)) :=
  isFlat_freeObj O _

end Yoneda

end DCAG.PresheafOfModules.FlatFreeYoneda
