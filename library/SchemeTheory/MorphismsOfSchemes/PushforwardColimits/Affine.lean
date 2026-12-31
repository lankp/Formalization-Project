/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PushforwardColimits/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.PushforwardColimits.Gamma

/-!
# Colimits of quasi-coherent modules and direct images between affine schemes

The direct image along a morphism of affine schemes commutes with colimits of quasi-coherent
modules.

## Main definitions

* `DCAG.AlgebraicGeometry.PushforwardColimits.pushforwardEquiv`: the direct image along an
  isomorphism of schemes, as an equivalence of categories of modules.

## Main results

* `DCAG.AlgebraicGeometry.PushforwardColimits.isEquivalence_pushforward_of_isIso`: the direct image
  along an isomorphism is an equivalence.
* `DCAG.AlgebraicGeometry.PushforwardColimits.preservesColimit_pushforward_of_isAffine`: the direct
  image along a morphism of affine schemes preserves colimits of quasi-coherent modules.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe v₂ u₂ u

noncomputable section

namespace DCAG.AlgebraicGeometry.PushforwardColimits

variable {Y Z : Scheme.{u}}

/-! ### Direct image along an isomorphism of schemes -/

/-- The direct image along an isomorphism of schemes, followed by the direct image along its
inverse, is the identity. -/
def pushforwardCompHomInv (e : Y ≅ Z) :
    Scheme.Modules.pushforward e.hom ⋙ Scheme.Modules.pushforward e.inv ≅ 𝟭 Y.Modules :=
  Scheme.Modules.pushforwardComp e.hom e.inv ≪≫
    Scheme.Modules.pushforwardCongr e.hom_inv_id ≪≫ Scheme.Modules.pushforwardId Y

/-- The direct image along the inverse of an isomorphism of schemes, followed by the direct image
along the isomorphism, is the identity. -/
def pushforwardCompInvHom (e : Y ≅ Z) :
    Scheme.Modules.pushforward e.inv ⋙ Scheme.Modules.pushforward e.hom ≅ 𝟭 Z.Modules :=
  Scheme.Modules.pushforwardComp e.inv e.hom ≪≫
    Scheme.Modules.pushforwardCongr e.inv_hom_id ≪≫ Scheme.Modules.pushforwardId Z

/-- The direct image along an isomorphism of schemes is an equivalence of categories of modules. -/
def pushforwardEquiv (e : Y ≅ Z) : Y.Modules ≌ Z.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward e.hom)
    (Scheme.Modules.pushforward e.inv)
    (pushforwardCompHomInv e).symm (pushforwardCompInvHom e)

/-- The direct image along an isomorphism of schemes is an equivalence. -/
instance isEquivalence_pushforward_of_isIso (g : Y ⟶ Z) [IsIso g] :
    (Scheme.Modules.pushforward g).IsEquivalence :=
  (pushforwardEquiv (asIso g)).isEquivalence_functor

/-! ### Direct image between affine schemes -/

variable {K : Type u₂} [Category.{v₂} K] [HasColimitsOfShape K AddCommGrpCat.{u}]
  [∀ R : CommRingCat.{u}, HasColimitsOfShape K (ModuleCat.{u} R)]
  [∀ W : Scheme.{u}, HasColimitsOfShape K W.Modules]

/-- The direct image along a morphism of affine schemes preserves colimits of quasi-coherent
modules. -/
theorem preservesColimit_pushforward_of_isAffine [IsAffine Y] [IsAffine Z] (g : Y ⟶ Z)
    {D : K ⥤ Y.Modules} (hD : ∀ k, (D.obj k).IsQuasicoherent) :
    PreservesColimit D (Scheme.Modules.pushforward g) := by
  have key : g = Y.isoSpec.hom ≫ (Spec.map g.appTop ≫ Z.isoSpec.inv) := by
    rw [Scheme.isoSpec_inv_naturality, Iso.hom_inv_id_assoc]
  have e : Scheme.Modules.pushforward g ≅
      Scheme.Modules.pushforward Y.isoSpec.hom ⋙
        (Scheme.Modules.pushforward (Spec.map g.appTop) ⋙
          Scheme.Modules.pushforward Z.isoSpec.inv) :=
    Scheme.Modules.pushforwardCongr key ≪≫ (Scheme.Modules.pushforwardComp _ _).symm ≪≫
      Functor.isoWhiskerLeft _ (Scheme.Modules.pushforwardComp _ _).symm
  have hD1 : ∀ k, ((D ⋙ Scheme.Modules.pushforward Y.isoSpec.hom).obj k).IsQuasicoherent :=
    fun k ↦
      have := hD k
      AffinePushforward.isQuasicoherent_pushforward_of_isIso Y.isoSpec (D.obj k)
  have hmid : PreservesColimit (D ⋙ Scheme.Modules.pushforward Y.isoSpec.hom)
      (Scheme.Modules.pushforward (Spec.map g.appTop)) :=
    preservesColimit_pushforward_specMap g.appTop hD1
  have hcomp : PreservesColimit D
      (Scheme.Modules.pushforward Y.isoSpec.hom ⋙
        (Scheme.Modules.pushforward (Spec.map g.appTop) ⋙
          Scheme.Modules.pushforward Z.isoSpec.inv)) :=
    inferInstance
  exact preservesColimit_of_natIso D e.symm

end DCAG.AlgebraicGeometry.PushforwardColimits

end
