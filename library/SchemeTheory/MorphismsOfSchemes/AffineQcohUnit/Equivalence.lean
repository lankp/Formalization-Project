/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineQcohUnit/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineQcohUnit.Unit

/-!
# Direct image along an affine morphism is an equivalence on quasi-coherent modules

Let `f : X ⟶ S` be an affine morphism of schemes. The direct image is an equivalence from
quasi-coherent `𝒪_X`-modules to quasi-coherent modules over `f_* 𝒪_X`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineQcohUnit.quasicoherentPullback`: the quasi-inverse.

## Main results

* `DCAG.AlgebraicGeometry.AffineQcohUnit.isEquivalence_affineQuasicoherentPushforward`: the direct
  image is an equivalence.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.AffineQcohUnit

open DCAG.AlgebraicGeometry.AffineQcohPushforward
open DCAG.AlgebraicGeometry.AffineQcohEquivalence

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The functor `𝒢 ↦ f^*𝒢 ⊗_{f^* f_* 𝒪_X} 𝒪_X` on quasi-coherent modules, for an affine morphism. -/
noncomputable def quasicoherentPullback [IsAffineHom f] :
    (SheafOfModules.isQuasicoherent
        (pushforwardRing f.base X.ringCatSheaf)).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ pullbackModules f) fun G ↦
    RestrictEquivalence.isQuasicoherent_pullbackModules f G.obj G.property

/-- The unit of the adjunction between inverse and direct image is an isomorphism on quasi-coherent
modules, for an affine morphism. -/
noncomputable def quasicoherentUnitIso [IsAffineHom f] :
    𝟭 _ ≅ quasicoherentPullback f ⋙ affineQuasicoherentPushforward f :=
  NatIso.ofComponents
    (fun G ↦ ObjectProperty.isoMk _
      (@asIso _ _ _ _ _ (isIso_unit_app_of_isQuasicoherent f G.obj G.property)))
    fun φ ↦ ObjectProperty.hom_ext _ ((pullbackPushforwardAdjunction f).unit.naturality φ.hom)

/-- The counit of the adjunction between inverse and direct image is an isomorphism on
quasi-coherent modules, for an affine morphism. -/
noncomputable def quasicoherentCounitIso [IsAffineHom f] :
    affineQuasicoherentPushforward f ⋙ quasicoherentPullback f ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _
      (@asIso _ _ _ _ _
        (PushforwardColimits.isIso_counit_app_of_isQuasicoherent f M.obj M.property)))
    fun φ ↦ ObjectProperty.hom_ext _ ((pullbackPushforwardAdjunction f).counit.naturality φ.hom)

/-- For an affine morphism `f : X ⟶ S`, the direct image is an
equivalence from quasi-coherent `𝒪_X`-modules to quasi-coherent modules over `f_* 𝒪_X`. -/
@[stacks 01SB "the equivalence"]
theorem isEquivalence_affineQuasicoherentPushforward [IsAffineHom f] :
    (affineQuasicoherentPushforward f).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (affineQuasicoherentPushforward f) (quasicoherentPullback f)
    (quasicoherentCounitIso f).symm (quasicoherentUnitIso f).symm).isEquivalence_functor

end DCAG.AlgebraicGeometry.AffineQcohUnit
