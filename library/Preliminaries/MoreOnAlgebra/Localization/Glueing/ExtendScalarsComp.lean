/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Glueing/CategoricalPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Extension of scalars along a composite, for rings in independent universes

`ModuleCat.extendScalarsComp` compares extension of scalars along `g ∘ f` with the composite of the
two extensions for rings in one universe.  This file has the same isomorphism for rings
in three universes.

## Main definitions

* `ModuleGlueing.extendScalarsComp`: extension of scalars along `g ∘ f` is the composite of the
  extensions along `f` and along `g`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

namespace ModuleGlueing

/-- Composition of extension of scalars, allowing the three rings to live in independent
universes. This uses the same adjunction construction as `ModuleCat.extendScalarsComp`. -/
noncomputable def extendScalarsComp.{u, u₁, u₂, u₃}
    {R₁ : Type u₁} {R₂ : Type u₂} {R₃ : Type u₃}
    [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f : R₁ →+* R₂) (g : R₂ →+* R₃) :
    ModuleCat.extendScalars.{u₁, u₃, max u u₂ u₃} (g.comp f) ≅
      ModuleCat.extendScalars.{u₁, u₂, max u u₂ u₃} f ⋙
        ModuleCat.extendScalars.{u₂, u₃, max u u₂ u₃} g :=
  (conjugateIsoEquiv
    ((ModuleCat.extendRestrictScalarsAdj.{max u u₂ u₃} f).comp
      (ModuleCat.extendRestrictScalarsAdj.{max u u₂ u₃} g))
    (ModuleCat.extendRestrictScalarsAdj.{max u u₂ u₃} (g.comp f))).symm
      (ModuleCat.restrictScalarsComp.{max u u₂ u₃} f g).symm

/-- Under the extension-restriction adjunction for `g.comp f`, the component of
`extendScalarsComp f g` at `M` corresponds to the composite of the units of the adjunctions for
`f` and `g`, followed by the identification `restrictScalarsComp f g`. -/
lemma homEquiv_extendScalarsComp.{u, u₁, u₂, u₃}
    {R₁ : Type u₁} {R₂ : Type u₂} {R₃ : Type u₃}
    [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (f : R₁ →+* R₂) (g : R₂ →+* R₃) (M : ModuleCat.{max u u₂ u₃} R₁) :
    (ModuleCat.extendRestrictScalarsAdj.{max u u₂ u₃} (g.comp f)).homEquiv _ _
      ((extendScalarsComp.{u} f g).hom.app M) =
      (ModuleCat.extendRestrictScalarsAdj.{max u u₂ u₃} f).unit.app M ≫
        (ModuleCat.restrictScalars f).map
          ((ModuleCat.extendRestrictScalarsAdj.{max u u₂ u₃} g).unit.app _) ≫
        (ModuleCat.restrictScalarsComp.{max u u₂ u₃} f g).inv.app _ := by
  rw [Adjunction.homEquiv_unit]
  refine (unit_conjugateEquiv_symm
    ((ModuleCat.extendRestrictScalarsAdj.{max u u₂ u₃} f).comp
      (ModuleCat.extendRestrictScalarsAdj.{max u u₂ u₃} g))
    (ModuleCat.extendRestrictScalarsAdj.{max u u₂ u₃} (g.comp f))
    (ModuleCat.restrictScalarsComp.{max u u₂ u₃} f g).inv M).symm.trans ?_
  rw [Adjunction.comp_unit_app]
  exact Category.assoc _ _ _

end ModuleGlueing
