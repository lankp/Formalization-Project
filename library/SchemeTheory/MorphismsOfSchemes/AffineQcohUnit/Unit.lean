/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineQcohUnit/Unit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.PushforwardColimits.Counit

/-!
# The unit at quasi-coherent modules

Let `f : X ⟶ S` be an affine morphism of schemes. The unit of the adjunction between `f_*
𝒪_X`-modules and `𝒪_X`-modules is an isomorphism at quasi-coherent modules. This is local on `S`,
and over an affine open the module has a presentation.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineQcohUnit.presentationPushforwardRestrictCompareRing`: a presentation
  of the restriction of a quasi-coherent `f_* 𝒪_X`-module to an affine open.

## Main results

* `DCAG.AlgebraicGeometry.AffineQcohUnit.isIso_unit_app_of_isQuasicoherent`: the unit is an
  isomorphism at quasi-coherent modules.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
* [Stacks Project, Tag 0H88](https://stacks.math.columbia.edu/tag/0H88)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

noncomputable section

namespace DCAG.AlgebraicGeometry.AffineQcohUnit

open DCAG.AlgebraicGeometry.AffineQcohPushforward
open DCAG.AlgebraicGeometry.AffineQcohEquivalence
open DCAG.AlgebraicGeometry.AffineQcohRestriction

attribute [local instance] Topology.IsOpenEmbedding.functor_isContinuous

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A presentation of the restriction of an `f_* 𝒪_X`-module to an affine open of `S`, for an affine
morphism `f : X ⟶ S` and a module that is quasi-coherent over `𝒪_S`. -/
def presentationPushforwardRestrictCompareRing [IsAffineHom f]
    (G : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))
    (hG : ((SheafOfModules.restrictScalars f.toRingCatSheafHom).obj G).IsQuasicoherent)
    {V : S.Opens} (hV : IsAffineOpen V) :
    ((SheafOfModules.pushforward.{u} (restrictCompareRing f V)).obj G).Presentation := by
  have hVa : IsAffine (V : S.Opens).toScheme := hV
  have hUa : IsAffine (f ⁻¹ᵁ V).toScheme := hV.preimage f
  have haff : IsAffineHom (resPreimage f V) :=
    @isAffineHom_of_isAffine _ _ (resPreimage f V) hUa hVa
  have hNres : ((SheafOfModules.restrictScalars (resPreimage f V).toRingCatSheafHom).obj
      ((SheafOfModules.pushforward.{u} (restrictCompareRing f V)).obj G)).IsQuasicoherent :=
    @QcohOverAlgebra.isQuasicoherent_restrictScalars_pushforwardModules _ _
      (resPreimage f V) haff _
      (RestrictEquivalence.isQuasicoherent_pushforward_restrictCompareRing f V G hG)
  exact RestrictEquivalence.presentationOfIsoSpec (resPreimage f V).toRingCatSheafHom hV.isoSpec
    (@isQuasicoherent_restrictScalars_pushforwardRing _ _ (resPreimage f V) haff) _ hNres

/-- For an affine morphism `f : X ⟶ S`, the unit of the adjunction between `f_* 𝒪_X`-modules and
`𝒪_X`-modules is an isomorphism at quasi-coherent modules. -/
theorem isIso_unit_app_of_isQuasicoherent [IsAffineHom f]
    (G : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)) (hG : G.IsQuasicoherent) :
    IsIso ((pullbackPushforwardAdjunction f).unit.app G) := by
  have hqcG : ((SheafOfModules.restrictScalars f.toRingCatSheafHom).obj G).IsQuasicoherent :=
    have := hG
    QcohOverAlgebra.isQuasicoherent_restrictScalars_pushforwardModules f G
  refine QcohRestrictEquiv.isIso_unit_of_isIso_unit_affineOpens f G fun U ↦ ?_
  have hV : IsAffine (U : S.Opens).toScheme := U.2
  have hU : IsAffine (f ⁻¹ᵁ (U : S.Opens)).toScheme := U.2.preimage f
  have haff : IsAffineHom (resPreimage f (U : S.Opens)) :=
    @isAffineHom_of_isAffine _ _ (resPreimage f (U : S.Opens)) hU hV
  exact @PushforwardColimits.isIso_unit_app_of_presentation _ _ _ haff _
    (presentationPushforwardRestrictCompareRing f G hqcG U.2)

end DCAG.AlgebraicGeometry.AffineQcohUnit

end
