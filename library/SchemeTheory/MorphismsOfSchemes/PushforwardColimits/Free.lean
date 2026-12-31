/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PushforwardColimits/Free.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.QcohOverAlgebra.RestrictScalars
public import SchemeTheory.MorphismsOfSchemes.PushforwardColimits.Basic
public import SchemeTheory.MorphismsOfSchemes.QcohUnitCounit.Basic

/-!
# Colimits and the direct image to modules over `f_* 𝒪_X`

Let `f : X ⟶ S` be an affine morphism of schemes. The direct image from `𝒪_X`-modules to `f_*
𝒪_X`-modules commutes with colimits of quasi-coherent modules.

## Main results

* `DCAG.AlgebraicGeometry.PushforwardColimits.preservesColimit_pushforwardModules`: the direct image
  to `f_* 𝒪_X`-modules preserves colimits of quasi-coherent modules.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe v₂ u₂ u

noncomputable section

namespace DCAG.AlgebraicGeometry.PushforwardColimits

open DCAG.AlgebraicGeometry.AffineQcohPushforward

variable {K : Type u₂} [Category.{v₂} K] [HasColimitsOfShape K AddCommGrpCat.{u}]
  [∀ R : CommRingCat.{u}, HasColimitsOfShape K (ModuleCat.{u} R)]
  [∀ W : Scheme.{u}, HasColimitsOfShape K W.Modules]

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- For an affine morphism `f : X ⟶ S`, the direct image from `𝒪_X`-modules to `f_* 𝒪_X`-modules
preserves colimits of quasi-coherent modules. -/
theorem preservesColimit_pushforwardModules [IsAffineHom f]
    [HasColimitsOfShape K (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))]
    {D : K ⥤ SheafOfModules.{u} X.ringCatSheaf} (hD : ∀ k, (D.obj k).IsQuasicoherent) :
    PreservesColimit D (pushforwardModules.{u} f.base X.ringCatSheaf) := by
  have _h1 : PreservesColimit D (pushforwardModules.{u} f.base X.ringCatSheaf ⋙
      SheafOfModules.restrictScalars f.toRingCatSheafHom) :=
    preservesColimit_pushforward_of_isAffineHom f hD
  have _h2 : ReflectsColimit (D ⋙ pushforwardModules.{u} f.base X.ringCatSheaf)
      (SheafOfModules.restrictScalars f.toRingCatSheafHom) :=
    (QcohOverAlgebra.reflectsColimitsOfShape_restrictScalars.{v₂, u₂}
      f.toRingCatSheafHom K).reflectsColimit
  exact preservesColimit_of_reflects_of_preserves (pushforwardModules.{u} f.base X.ringCatSheaf)
    (SheafOfModules.restrictScalars f.toRingCatSheafHom)

end DCAG.AlgebraicGeometry.PushforwardColimits

end
