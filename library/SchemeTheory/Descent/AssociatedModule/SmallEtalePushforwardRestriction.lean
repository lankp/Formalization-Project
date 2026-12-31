/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtalePushforwardRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange

/-!
# Direct images on small étale sites and restriction to the Zariski site

Let `r : X ⟶ Y` be a morphism of schemes of a big étale site. For a sheaf of modules `𝓖` on the
small étale site of `X`, the restriction to `Y_Zar` of the direct image of `𝓖` is the direct image
along `r` of the restriction of `𝓖` to `X_Zar`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.restrictModulePushforwardSquareIso`: the isomorphism of functors.
* `AlgebraicGeometry.SmallEtale.restrictModulePushforwardObjIso`: its value at a sheaf of modules.

## Main results

* `AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule_pushforward`: for an affine morphism
  `r` and a quasi-coherent `𝓖`, the restriction to `Y_Zar` of the direct image is quasi-coherent.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (a : X ⟶ Y)

/-- The direct image along the morphism of small étale sites of `r : X ⟶ Y`, followed by
restriction to `Y_Zar`, is isomorphic to restriction to `X_Zar` followed by the direct image
along `r`. -/
noncomputable def restrictModulePushforwardSquareIso :
    SheafOfModules.pushforward.{u} (smallEtaleStructureMapRing B a) ⋙
        restrictModule B Y.obj Y.property ≅
      restrictModule B X.obj X.property ⋙ Scheme.Modules.pushforward (schemeHom B a) :=
  SheafOfModules.pushforwardComp.{u} (structureMap B Y.obj Y.property)
      (smallEtaleStructureMapRing B a) ≪≫
    SheafOfModules.pushforwardCongr₂.{u}
      (SheafOfModules.comparisonComp (structureMap B Y.obj Y.property)
        (smallEtaleStructureMapRing B a))
      (baseChangeOpensIso B a) (structureMap_comp_baseChangeOpensIso B a) ≪≫
    (SheafOfModules.pushforwardComp.{u} (schemeHom B a).toRingCatSheafHom
      (structureMap B X.obj X.property)).symm

/-- The isomorphism `restrictModulePushforwardSquareIso` at a sheaf of modules `𝓖`. -/
noncomputable def restrictModulePushforwardObjIso
    (𝓖 : SheafOfModules.{u} (structureSheaf B X.obj X.property)) :
    (restrictModule B Y.obj Y.property).obj
        ((SheafOfModules.pushforward.{u} (smallEtaleStructureMapRing B a)).obj 𝓖) ≅
      (Scheme.Modules.pushforward (schemeHom B a)).obj
        ((restrictModule B X.obj X.property).obj 𝓖) :=
  (restrictModulePushforwardSquareIso B a).app 𝓖

/-- For an affine morphism `r : X ⟶ Y` and a quasi-coherent module `𝓖` on the small étale site of
`X`, the restriction to `Y_Zar` of the direct image of `𝓖` is quasi-coherent. -/
theorem isQuasicoherent_restrictModule_pushforward
    (𝓖 : SheafOfModules.{u} (structureSheaf B X.obj X.property))
    (h𝓖 : SheafOfModules.IsQuasicoherentOnSite 𝓖) [IsAffineHom (schemeHom B a)] :
    SheafOfModules.IsQuasicoherent (R := Y.obj.ringCatSheaf)
      ((restrictModule B Y.obj Y.property).obj
        ((SheafOfModules.pushforward.{u} (smallEtaleStructureMapRing B a)).obj 𝓖)) := by
  have : SheafOfModules.IsQuasicoherent (R := X.obj.ringCatSheaf)
      ((restrictModule B X.obj X.property).obj 𝓖) :=
    isQuasicoherent_restrictModule B X.obj X.property 𝓖 h𝓖
  exact ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent Y.obj.ringCatSheaf)
    (restrictModulePushforwardObjIso B a 𝓖).symm inferInstance

end AlgebraicGeometry.SmallEtale

end
