/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/OpenRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModulePullback

/-!
# Pullback of sheaves of modules and localization

Let `F` be a morphism of ringed sites given by a continuous functor `C ⥤ D` and let `X` be an object
of `C`. The restriction of the pullback of a sheaf of modules to the localization at `F.obj X` is
the pullback of its restriction to the localization at `X`, if `F` preserves the products with `X`.

## Main definitions

* `SheafOfModules.overComparison`: the morphism of structure sheaves of the localized morphism.
* `SheafOfModules.overFunctorPullbackIso`: pullback commutes with restriction to a localization.

## References

* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 03FH](https://stacks.math.columbia.edu/tag/03FH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe v u u₁ u₂ v₁ v₂

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [HasBinaryProducts C] [HasBinaryProducts D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K]
  {R : Sheaf J RingCat.{u}} {R' : Sheaf K RingCat.{u}}
  (φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R') (X : C)
  [(Over.post (X := X) F).IsContinuous (J.over X) (K.over (F.obj X))]
  [(Over.star X ⋙ Over.post F).IsContinuous J (K.over (F.obj X))]
  [(F ⋙ Over.star (F.obj X)).IsContinuous J (K.over (F.obj X))]

/-- The morphism of structure sheaves of the localization at `X` of a morphism of ringed sites. -/
noncomputable def overComparison :
    R.over X ⟶ ((Over.post F).sheafPushforwardContinuous RingCat.{u} (J.over X)
      (K.over (F.obj X))).obj (R'.over (F.obj X)) :=
  ((Over.forget X).sheafPushforwardContinuous RingCat.{u} (J.over X) J).map φ

/-- The two composites in the square formed by a morphism of ringed sites, its localization at
`X` and the two localization morphisms have the same morphism of structure sheaves. -/
theorem comparisonComp_overComparison
    (e : Over.star X ⋙ Over.post F ≅ F ⋙ Over.star (F.obj X))
    (hleft : ∀ Y : C, (e.hom.app Y).left = prodComparison F X Y) :
    comparisonComp φ (pushforwardOver (F.obj X)) ≫
        (Functor.sheafPushforwardContinuousNatTrans e.hom RingCat.{u} J
          (K.over (F.obj X))).app (R'.over (F.obj X)) =
      comparisonComp (pushforwardOver X) (overComparison φ X) := by
  ext : 2
  funext Y
  change φ.hom.app Y ≫ R'.obj.map (prod.snd).op ≫
      R'.obj.map ((e.hom.app Y.unop).left).op =
    R.obj.map (prod.snd).op ≫ φ.hom.app _
  have h1 : R'.obj.map ((prod.snd : F.obj X ⨯ F.obj Y.unop ⟶ F.obj Y.unop)).op ≫
      R'.obj.map (prodComparison F X Y.unop).op
      = R'.obj.map ((F.map (prod.snd : X ⨯ Y.unop ⟶ Y.unop)).op) := by
    rw [← R'.obj.map_comp, ← op_comp, prodComparison_snd]
  rw [hleft]
  exact (congrArg (fun k ↦ φ.hom.app Y ≫ k) h1).trans (φ.hom.naturality (prod.snd).op).symm

/-- The pushforward along the localization morphism at `Y` has a left adjoint. -/
instance isRightAdjoint_pushforward_pushforwardOver (Y : C) :
    (pushforward.{v} (pushforwardOver (R := R) Y)).IsRightAdjoint :=
  (overPushforwardOverAdj.{v} Y).isRightAdjoint

/-- The pullback along the localization morphism at `Y` is the restriction to the localization at
`Y`. -/
noncomputable def pullbackPushforwardOverIso (Y : C) :
    pullback.{v} (pushforwardOver (R := R) Y) ≅ overFunctor.{v} R Y :=
  Adjunction.leftAdjointUniq (pullbackPushforwardAdjunction.{v} _) (overPushforwardOverAdj.{v} Y)

variable [(pushforward.{v} φ).IsRightAdjoint]
  [(pushforward.{v} (overComparison φ X)).IsRightAdjoint]

/-- The pullback of sheaves of modules along a morphism of ringed sites commutes with the
restriction to the localizations at `X` and at `F.obj X`, if `F` preserves the products with `X`. -/
noncomputable def overFunctorPullbackIso
    (e : Over.star X ⋙ Over.post F ≅ F ⋙ Over.star (F.obj X))
    (hleft : ∀ Y : C, (e.hom.app Y).left = prodComparison F X Y) :
    overFunctor.{v} R X ⋙ pullback.{v} (overComparison φ X) ≅
      pullback.{v} φ ⋙ overFunctor.{v} R' (F.obj X) :=
  Functor.isoWhiskerRight (pullbackPushforwardOverIso.{v} X).symm _ ≪≫
    pullbackSquareIso.{v} (pushforwardOver X) (overComparison φ X) φ
      (pushforwardOver (F.obj X)) e (comparisonComp_overComparison φ X e hleft) ≪≫
    Functor.isoWhiskerLeft _ (pullbackPushforwardOverIso.{v} (F.obj X))

end SheafOfModules

end
