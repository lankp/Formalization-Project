/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/SliceRestrictionColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Restriction of sheaves of modules to a slice site preserves colimits

Let `R` be a sheaf of rings on a site. The site need not have products, as it must in Mathlib's
`SheafOfModules.overPushforwardOverAdj`.

## Main results

* `DCAG.SheafOfModules.preservesColimits_toSheaf`, `DCAG.SheafOfModules.reflectsColimits_toSheaf`:
  the functor from sheaves of modules to abelian sheaves preserves and reflects colimits.
* `DCAG.SheafOfModules.preservesColimits_overFunctor`: restriction to a slice site preserves
  colimits.

## References

* [Stacks Project, Tag 082T](https://stacks.math.columbia.edu/tag/082T)
* [Stacks Project, Tag 01BP](https://stacks.math.columbia.edu/tag/01BP)
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules

universe u v₁ u₁

namespace DCAG.SheafOfModules

section ToSheaf

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The functor from sheaves of modules to abelian sheaves preserves colimits. -/
theorem preservesColimits_toSheaf :
    PreservesColimitsOfSize.{u, u} (SheafOfModules.toSheaf.{u} R) where
  preservesColimitsOfShape {K} _ :=
    { preservesColimit := fun {D} ↦ by
        have hc : PreservesColimitsOfSize.{u, u}
            (PresheafOfModules.sheafification.{u} (𝟙 R.obj) ⋙ SheafOfModules.toSheaf.{u} R) :=
          preservesColimits_of_natIso
            (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm
        let E := D ⋙ SheafOfModules.forget R
        let L := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
        let e : E ⋙ L ≅ D := Functor.isoWhiskerLeft D
          (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit)
        have h : IsColimit
            ((SheafOfModules.toSheaf.{u} R).mapCocone (L.mapCocone (colimit.cocone E))) :=
          isColimitOfPreserves (L ⋙ SheafOfModules.toSheaf.{u} R) (colimit.isColimit E)
        have := preservesColimit_of_preserves_colimit_cocone
          (isColimitOfPreserves L (colimit.isColimit E)) h
        exact preservesColimit_of_iso_diagram (SheafOfModules.toSheaf.{u} R) e }

/-- The functor from sheaves of modules to abelian sheaves reflects colimits. -/
theorem reflectsColimits_toSheaf :
    ReflectsColimitsOfSize.{u, u} (SheafOfModules.toSheaf.{u} R) :=
  have := preservesColimits_toSheaf.{u} (R := R)
  reflectsColimits_of_reflectsIsomorphisms

end ToSheaf

section Over

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction of sheaves of modules to the slice site over `V` preserves colimits, if abelian
presheaves have pointwise right Kan extensions along `Over.forget V`. -/
theorem preservesColimits_overFunctor (V : C)
    [∀ F : (Over V)ᵒᵖ ⥤ AddCommGrpCat.{u},
      (Over.forget V).op.HasPointwiseRightKanExtension F] :
    PreservesColimitsOfSize.{u, u} (overFunctor.{u} R V) :=
  have _hres : PreservesColimitsOfSize.{u, u}
      ((Over.forget V).sheafPushforwardContinuous AddCommGrpCat.{u} (J.over V) J) :=
    ((Over.forget V).sheafAdjunctionCocontinuous
      AddCommGrpCat.{u} (J.over V) J).leftAdjoint_preservesColimits
  have _hcomp : PreservesColimitsOfSize.{u, u}
      (overFunctor.{u} R V ⋙ SheafOfModules.toSheaf.{u} (R.over V)) :=
    have := preservesColimits_toSheaf.{u} (R := R)
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (SheafOfModules.toSheaf.{u} R ⋙
      (Over.forget V).sheafPushforwardContinuous AddCommGrpCat.{u} (J.over V) J))
  have := reflectsColimits_toSheaf.{u} (R := R.over V)
  preservesColimits_of_reflects_of_preserves _ (SheafOfModules.toSheaf.{u} (R.over V))

end Over

section Small

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction of sheaves of modules on a small site to a slice site preserves colimits. -/
@[sga "4 IV 11.2.2" "partial"]
theorem preservesColimits_overFunctor_of_small (V : C) :
    PreservesColimitsOfSize.{u, u} (overFunctor.{u} R V) :=
  preservesColimits_overFunctor R V

end Small

end DCAG.SheafOfModules

end
