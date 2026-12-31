/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PushforwardColimits/Counit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.PushforwardColimits.Unit
public import SchemeTheory.MorphismsOfSchemes.QcohRestrictEquiv.PushforwardRestrict
public import SchemeTheory.MorphismsOfSchemes.RestrictEquivalence.Basic

/-!
# The counit at quasi-coherent modules

Let `f : X ⟶ S` be an affine morphism of schemes. The counit of the adjunction between `f_*
𝒪_X`-modules and `𝒪_X`-modules is an isomorphism at quasi-coherent modules. This is local on `S`,
and over an affine open the module has a presentation.

## Main results

* `DCAG.AlgebraicGeometry.PushforwardColimits.isIso_counit_app_of_isQuasicoherent`: the counit is an
  isomorphism at quasi-coherent modules.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

noncomputable section

namespace DCAG.AlgebraicGeometry.PushforwardColimits

open DCAG.AlgebraicGeometry.AffineQcohPushforward
open DCAG.AlgebraicGeometry.AffineQcohEquivalence
open DCAG.AlgebraicGeometry.AffineQcohRestriction

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- For an affine morphism `f : X ⟶ S`, the counit of the adjunction between `f_* 𝒪_X`-modules and
`𝒪_X`-modules is an isomorphism at quasi-coherent modules. -/
theorem isIso_counit_app_of_isQuasicoherent [IsAffineHom f]
    (M : SheafOfModules.{u} X.ringCatSheaf) (hM : M.IsQuasicoherent) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app M) := by
  refine QcohRestrictEquiv.isIso_counit_of_isIso_counit_affineOpens f M fun U ↦ ?_
  have hV : IsAffine (U : S.Opens).toScheme := U.2
  have hU : IsAffine (f ⁻¹ᵁ (U : S.Opens)).toScheme := U.2.preimage f
  have hN : ((restrictOver (f ⁻¹ᵁ (U : S.Opens)) X.ringCatSheaf).obj M).IsQuasicoherent :=
    RestrictEquivalence.isQuasicoherent_restrictOver_structureSheaf
      (f ⁻¹ᵁ (U : S.Opens)) M hM
  have haff : IsAffineHom (resPreimage f (U : S.Opens)) :=
    @isAffineHom_of_isAffine _ _ (resPreimage f (U : S.Opens)) hU hV
  exact @isIso_counit_app_of_presentation _ _ _ haff _
    (@AffinePushforward.nonempty_presentation_of_isoSpec _ _
      (@Scheme.isoSpec (f ⁻¹ᵁ (U : S.Opens)).toScheme hU) _ hN).some

end DCAG.AlgebraicGeometry.PushforwardColimits

end
