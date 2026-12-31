/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs

/-!
# Base change of étale charts along a representable morphism

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces over `S`.  Base change along `f`
maps étale charts of `Y` to étale charts of `X`.  It is a morphism of small étale sites, and its
morphism of topoi is `AlgebraicGeometry.Space.smallToposMorphism f`.

## Main definitions

* `AlgebraicGeometry.Space.smallBaseChange`: base change of étale charts along `f`.
* `AlgebraicGeometry.Space.smallBaseChangeSpacesProjection`: its projection to the original chart.
* `AlgebraicGeometry.Space.smallBaseChangeComparison`: the comparison with base change on the
  spaces-étale sites.
* `AlgebraicGeometry.Space.smallBaseChangeTopos`: the comparison of the direct images.

## Main results

* `AlgebraicGeometry.Space.smallBaseChange_isPullback`: the base change of a chart is a fibre
  product.
* `AlgebraicGeometry.Space.smallBaseChange_isMorphismOfSites`: base change is a morphism of sites.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆ u

/-! ### Transport and composition -/

namespace MorphismOfTopoi

variable {E : Type u₁} [Category.{v₁} E] {F : Type u₂} [Category.{v₂} F]
  {G : Type u₃} [Category.{v₃} G] {E' : Type u₄} [Category.{v₄} E']
  {F' : Type u₅} [Category.{v₅} F'] {G' : Type u₆} [Category.{v₆} G']

/-- A functor maps a composite of three morphisms to the composite of the images. -/
private theorem map_comp_map_comp_map (T : G ⥤ G') {A₁ A₂ A₃ A₄ : G} (x : A₁ ⟶ A₂) (y : A₂ ⟶ A₃)
    (z : A₃ ⟶ A₄) : T.map x ≫ T.map y ≫ T.map z = T.map (x ≫ y ≫ z) := by
  simp

/-- The isomorphism `π` commutes with the inverses of the units of the equivalences. -/
private theorem map_unitIso_inv_comp (φ : MorphismOfTopoi E F) (ψ : MorphismOfTopoi F G)
    (χ : MorphismOfTopoi E G) (π : φ.pushforward ⋙ ψ.pushforward ≅ χ.pushforward)
    (eE : E ≌ E') (eF : F ≌ F') (W : E) :
    ψ.pushforward.map (eF.inverse.map
          (eF.functor.map (φ.pushforward.map (eE.unitIso.inv.app W)))) ≫
        ψ.pushforward.map (eF.unitIso.inv.app (φ.pushforward.obj W)) ≫ π.hom.app W =
      ψ.pushforward.map (eF.unitIso.inv.app
          (φ.pushforward.obj (eE.inverse.obj (eE.functor.obj W)))) ≫
        π.hom.app (eE.inverse.obj (eE.functor.obj W)) ≫
          χ.pushforward.map (eE.unitIso.inv.app W) := by
  have hunit : eF.inverse.map (eF.functor.map (φ.pushforward.map (eE.unitIso.inv.app W))) ≫
        eF.unitIso.inv.app (φ.pushforward.obj W) =
      eF.unitIso.inv.app (φ.pushforward.obj (eE.inverse.obj (eE.functor.obj W))) ≫
        φ.pushforward.map (eE.unitIso.inv.app W) :=
    eF.unitIso.inv.naturality (φ.pushforward.map (eE.unitIso.inv.app W))
  have hnat : ψ.pushforward.map (φ.pushforward.map (eE.unitIso.inv.app W)) ≫ π.hom.app W =
      π.hom.app (eE.inverse.obj (eE.functor.obj W)) ≫
        χ.pushforward.map (eE.unitIso.inv.app W) :=
    π.hom.naturality (eE.unitIso.inv.app W)
  rw [← hnat]
  simp only [← Category.assoc, ← ψ.pushforward.map_comp, hunit]

/-- Let `π` be an isomorphism between the composite of the direct images of `φ` and `ψ` and the
direct image of `χ`. Its transport along equivalences is compatible with the comparison isomorphisms
`transportPushforwardComparison`. -/
theorem transport_comp_pushforward_comparison (φ : MorphismOfTopoi E F)
    (ψ : MorphismOfTopoi F G) (χ : MorphismOfTopoi E G)
    (π : φ.pushforward ⋙ ψ.pushforward ≅ χ.pushforward)
    (eE : E ≌ E') (eF : F ≌ F') (eG : G ≌ G') (W : E) :
    (ψ.transport eF eG).pushforward.map
        ((φ.transportPushforwardComparison eE eF).hom.app W) ≫
      (ψ.transportPushforwardComparison eF eG).hom.app (φ.pushforward.obj W) ≫
        eG.functor.map (π.hom.app W) =
      (transportCompPushforward φ ψ eE eF eG ≪≫
          Functor.isoWhiskerLeft eE.inverse
            (Functor.isoWhiskerRight π eG.functor)).hom.app (eE.functor.obj W) ≫
        (χ.transportPushforwardComparison eE eG).hom.app W := by
  have hR : (transportCompPushforward φ ψ eE eF eG ≪≫
        Functor.isoWhiskerLeft eE.inverse
          (Functor.isoWhiskerRight π eG.functor)).hom.app (eE.functor.obj W) =
      eG.functor.map (ψ.pushforward.map (eF.unitIso.inv.app
          (φ.pushforward.obj (eE.inverse.obj (eE.functor.obj W))))) ≫
        eG.functor.map (π.hom.app (eE.inverse.obj (eE.functor.obj W))) := rfl
  have hL : (ψ.transport eF eG).pushforward.map
        ((φ.transportPushforwardComparison eE eF).hom.app W) =
      eG.functor.map (ψ.pushforward.map (eF.inverse.map
        (eF.functor.map (φ.pushforward.map (eE.unitIso.inv.app W))))) :=
    congrArg (fun q ↦ (ψ.transport eF eG).pushforward.map q) (Category.comp_id _)
  have hLg : (ψ.transportPushforwardComparison eF eG).hom.app (φ.pushforward.obj W) =
      eG.functor.map (ψ.pushforward.map (eF.unitIso.inv.app (φ.pushforward.obj W))) :=
    Category.comp_id _
  have hX : (χ.transportPushforwardComparison eE eG).hom.app W =
      eG.functor.map (χ.pushforward.map (eE.unitIso.inv.app W)) := Category.comp_id _
  rw [hR, hL, hLg, hX]
  exact (map_comp_map_comp_map eG.functor _ _ _).trans
    ((congrArg (fun q ↦ eG.functor.map q) (map_unitIso_inv_comp φ ψ χ π eE eF W)).trans
      ((map_comp_map_comp_map eG.functor _ _ _).symm.trans (Category.assoc _ _ _).symm))

end MorphismOfTopoi

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Base change of étale charts -/

/-- The base change of an étale chart along a representable morphism is an étale chart. -/
theorem isEtaleChart_representablePullback {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    IsEtaleChart B S hS X.1 (CostructuredArrow.mk (hf.fst V.1.hom)) :=
  (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
    (hf.isPullback V.1.hom).flip V.property

/-- The square which defines the base change of a morphism of étale charts commutes. -/
theorem representablePullback_lift_cond {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) {V W : SmallEtale B S hS Y.1} (k : V ⟶ W) :
    hf.fst V.1.hom ≫ f.hom = yoneda.map (hf.snd V.1.hom ≫ k.hom.left) ≫ W.1.hom := by
  have hw : yoneda.map k.hom.left ≫ W.1.hom = V.1.hom := CostructuredArrow.w k.hom
  rw [hf.w V.1.hom, yoneda.map_comp, Category.assoc, hw]

/-- Base change of étale charts along a representable morphism. -/
@[stacks 03G2 "part (4), base change on scheme charts"]
noncomputable def smallBaseChange {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    SmallEtale B S hS Y.1 ⥤ SmallEtale B S hS X.1 where
  obj V := ⟨CostructuredArrow.mk (hf.fst V.1.hom),
    isEtaleChart_representablePullback B S hS f hf V⟩
  map {V W} k := ObjectProperty.homMk (CostructuredArrow.homMk
    (hf.lift (hf.fst V.1.hom) (hf.snd V.1.hom ≫ k.hom.left)
      (representablePullback_lift_cond B S hS f hf k))
    (hf.lift_fst _ _ _))
  map_id V := by
    refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (hf.hom_ext ?_ ?_)) <;> simp
  map_comp {U V W} k l := by
    refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (hf.hom_ext ?_ ?_)) <;> simp

/-- The base change of a morphism of étale charts commutes with the projections. -/
theorem smallBaseChange_map_snd {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) {V W : SmallEtale B S hS Y.1} (k : V ⟶ W) :
    ((smallBaseChange B S hS f hf).map k).hom.left ≫ hf.snd W.1.hom =
      hf.snd V.1.hom ≫ k.hom.left :=
  hf.lift_snd _ _ _

/-- The projection from the base change of an étale chart to the chart, as a morphism of algebraic
spaces. -/
@[stacks 03G2 "part (4), projection of pulled-back scheme charts"]
noncomputable def smallBaseChangeSpacesProjection {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    (smallBaseChange B S hS f hf ⋙ comparisonFunctor B S hS X) ⋙
        SpacesEtale.toSpaces B S hS X ⟶
      comparisonFunctor B S hS Y ⋙ SpacesEtale.toSpaces B S hS Y where
  app V := ObjectProperty.homMk (yoneda.map (hf.snd V.1.hom))
  naturality {V W} k := by
    refine ObjectProperty.hom_ext _ ?_
    change yoneda.map ((smallBaseChange B S hS f hf).map k).hom.left ≫
        yoneda.map (hf.snd W.1.hom) =
      yoneda.map (hf.snd V.1.hom) ≫ yoneda.map k.hom.left
    exact ((yoneda.map_comp _ _).symm.trans
      (congrArg (fun q ↦ yoneda.map q)
        (smallBaseChange_map_snd B S hS f hf k))).trans (yoneda.map_comp _ _)

/-- The base change of an étale chart is a fibre product of algebraic spaces. -/
@[stacks 03G2 "part (4), cartesian scheme-chart base change"]
theorem smallBaseChange_isPullback {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    IsPullback ((smallBaseChangeSpacesProjection B S hS f hf).app V)
      ((smallBaseChange B S hS f hf ⋙ comparisonFunctor B S hS X).obj V).1.hom
      ((comparisonFunctor B S hS Y).obj V).1.hom f :=
  IsPullback.of_map_of_faithful (ObjectProperty.ι _) (hf.isPullback V.1.hom).flip

/-- The base change of an étale chart is isomorphic to its base change on the spaces-étale site. -/
noncomputable def smallBaseChangeComparisonIso {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    (smallBaseChange B S hS f hf ⋙ comparisonFunctor B S hS X).obj V ≅
      (comparisonFunctor B S hS Y ⋙ (spacesBaseChange B S hS f).functor).obj V :=
  (IsEtaleOver B S hS X).isoMk (Over.isoMk
    ((smallBaseChange_isPullback B S hS f hf V).isoIsPullback _ _
      ((spacesBaseChange B S hS f).isPullback ((comparisonFunctor B S hS Y).obj V)))
    ((smallBaseChange_isPullback B S hS f hf V).isoIsPullback_hom_snd _ _ _))

/-- The isomorphism `smallBaseChangeComparisonIso` commutes with the projections to the chart. -/
theorem smallBaseChangeComparisonIso_hom_projection {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    (smallBaseChangeComparisonIso B S hS f hf V).hom.hom.left ≫
        (spacesBaseChange B S hS f).projection.app ((comparisonFunctor B S hS Y).obj V) =
      (smallBaseChangeSpacesProjection B S hS f hf).app V :=
  (smallBaseChange_isPullback B S hS f hf V).isoIsPullback_hom_fst _ _ _

/-- The isomorphism `smallBaseChangeComparisonIso` commutes with the projections to `X`. -/
theorem smallBaseChangeComparisonIso_hom_hom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    (smallBaseChangeComparisonIso B S hS f hf V).hom.hom.left ≫
        ((spacesBaseChange B S hS f).functor.obj ((comparisonFunctor B S hS Y).obj V)).1.hom =
      ((comparisonFunctor B S hS X).obj ((smallBaseChange B S hS f hf).obj V)).1.hom :=
  (smallBaseChange_isPullback B S hS f hf V).isoIsPullback_hom_snd _ _ _

/-- The isomorphism `smallBaseChangeComparisonIso` is natural after projection to the chart. -/
theorem smallBaseChangeComparisonIso_naturality_projection {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom) {V W : SmallEtale B S hS Y.1}
    (k : V ⟶ W) :
    ((smallBaseChange B S hS f hf ⋙ comparisonFunctor B S hS X).map k ≫
          (smallBaseChangeComparisonIso B S hS f hf W).hom).hom.left ≫
        (spacesBaseChange B S hS f).projection.app ((comparisonFunctor B S hS Y).obj W) =
      ((smallBaseChangeComparisonIso B S hS f hf V).hom ≫
          (comparisonFunctor B S hS Y ⋙ (spacesBaseChange B S hS f).functor).map k).hom.left ≫
        (spacesBaseChange B S hS f).projection.app ((comparisonFunctor B S hS Y).obj W) := by
  have hp : ((comparisonFunctor B S hS Y ⋙ (spacesBaseChange B S hS f).functor).map k).hom.left ≫
        (spacesBaseChange B S hS f).projection.app ((comparisonFunctor B S hS Y).obj W) =
      (spacesBaseChange B S hS f).projection.app ((comparisonFunctor B S hS Y).obj V) ≫
        (SpacesEtale.toSpaces B S hS Y).map ((comparisonFunctor B S hS Y).map k) :=
    (spacesBaseChange B S hS f).projection.naturality ((comparisonFunctor B S hS Y).map k)
  have hn : ((smallBaseChange B S hS f hf ⋙ comparisonFunctor B S hS X).map k).hom.left ≫
        (smallBaseChangeSpacesProjection B S hS f hf).app W =
      (smallBaseChangeSpacesProjection B S hS f hf).app V ≫
        (SpacesEtale.toSpaces B S hS Y).map ((comparisonFunctor B S hS Y).map k) :=
    (smallBaseChangeSpacesProjection B S hS f hf).naturality k
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    Over.comp_left, Over.comp_left, Category.assoc,
    smallBaseChangeComparisonIso_hom_projection, hn, Category.assoc, hp, ← Category.assoc,
    smallBaseChangeComparisonIso_hom_projection]

/-- The isomorphism `smallBaseChangeComparisonIso` is natural after projection to `X`. -/
theorem smallBaseChangeComparisonIso_naturality_hom {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom) {V W : SmallEtale B S hS Y.1}
    (k : V ⟶ W) :
    ((smallBaseChange B S hS f hf ⋙ comparisonFunctor B S hS X).map k ≫
          (smallBaseChangeComparisonIso B S hS f hf W).hom).hom.left ≫
        ((spacesBaseChange B S hS f).functor.obj ((comparisonFunctor B S hS Y).obj W)).1.hom =
      ((smallBaseChangeComparisonIso B S hS f hf V).hom ≫
          (comparisonFunctor B S hS Y ⋙ (spacesBaseChange B S hS f).functor).map k).hom.left ≫
        ((spacesBaseChange B S hS f).functor.obj ((comparisonFunctor B S hS Y).obj W)).1.hom :=
  (Over.w _).trans (Over.w _).symm

/-- Base change of étale charts agrees with base change on the spaces-étale sites. -/
@[stacks 03G2 "part (4), comparison square"]
noncomputable def smallBaseChangeComparison {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    smallBaseChange B S hS f hf ⋙ comparisonFunctor B S hS X ≅
      comparisonFunctor B S hS Y ⋙ (spacesBaseChange B S hS f).functor :=
  NatIso.ofComponents (smallBaseChangeComparisonIso B S hS f hf) (fun {_ W} k ↦
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (((spacesBaseChange B S hS f).isPullback ((comparisonFunctor B S hS Y).obj W)).hom_ext
        (smallBaseChangeComparisonIso_naturality_projection B S hS f hf k)
        (smallBaseChangeComparisonIso_naturality_hom B S hS f hf k))))

/-- Base change of étale charts is continuous. -/
theorem isContinuous_smallBaseChange {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    (smallBaseChange B S hS f hf).IsContinuous
      (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) := by
  have hcomp : (smallBaseChange B S hS f hf ⋙ comparisonFunctor B S hS X).IsContinuous
      (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS X) :=
    Functor.isContinuous_comp' (smallBaseChangeComparison B S hS f hf).symm
      (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y)
      (SpacesEtale.topology B S hS X)
  refine ⟨fun G ↦ ?_⟩
  have e := (sheafToPresheaf (SmallEtale.topology B S hS X.1) (Type (u + 1))).mapIso
    (((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type (u + 1))
      (SmallEtale.topology B S hS X.1)
      (SpacesEtale.topology B S hS X)).objObjPreimageIso G)
  refine (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_of_iso_iff (J := SmallEtale.topology B S hS Y.1)
      (Functor.isoWhiskerLeft (smallBaseChange B S hS f hf).op e)).mp ?_)
  exact (smallBaseChange B S hS f hf ⋙ comparisonFunctor B S hS X).op_comp_isSheaf
    (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS X) _

/-- The direct images of the two base changes agree under the comparison of the topoi. -/
noncomputable def smallBaseChangePushforwardIso {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom) :
    letI := isContinuous_smallBaseChange B S hS f hf
    ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type (u + 1))
        (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)) ⋙
      (smallBaseChange B S hS f hf).sheafPushforwardContinuous (Type (u + 1))
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) ≅
    ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type (u + 1))
        (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)) ⋙
      (comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type (u + 1))
        (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y) :=
  letI := isContinuous_smallBaseChange B S hS f hf
  letI := Functor.isContinuous_comp (smallBaseChange B S hS f hf) (comparisonFunctor B S hS X)
    (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)
    (SpacesEtale.topology B S hS X)
  letI := Functor.isContinuous_comp (comparisonFunctor B S hS Y)
    (spacesBaseChange B S hS f).functor (SmallEtale.topology B S hS Y.1)
    (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)
  Functor.sheafPushforwardContinuousComp (smallBaseChange B S hS f hf)
      (comparisonFunctor B S hS X) (Type (u + 1)) (SmallEtale.topology B S hS Y.1)
      (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X) ≪≫
    Functor.sheafPushforwardContinuousIso (smallBaseChangeComparison B S hS f hf)
      (Type (u + 1)) (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS X) ≪≫
    (Functor.sheafPushforwardContinuousComp (comparisonFunctor B S hS Y)
      (spacesBaseChange B S hS f).functor (Type (u + 1)) (SmallEtale.topology B S hS Y.1)
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)).symm

/-- Base change of étale charts is a morphism of small étale sites. -/
@[stacks 03G2 "part (4), small-site morphism"]
theorem smallBaseChange_isMorphismOfSites {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    _root_.IsMorphismOfSites.{u + 1} (smallBaseChange B S hS f hf)
      (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) :=
  let := isContinuous_smallBaseChange B S hS f hf
  { toIsContinuous := isContinuous_smallBaseChange B S hS f hf
    hasExactLeftAdjoint :=
      ⟨(smallToposMorphism B S hS f).inverseImage,
        ⟨(smallToposMorphism B S hS f).adj.ofNatIsoRight
          (((Functor.whiskeringLeft _ _ _).obj
            ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type (u + 1))
              (SmallEtale.topology B S hS X.1)
              (SpacesEtale.topology B S hS X))).preimageIso
            (smallToposMorphismComparison B S hS f ≪≫
              (smallBaseChangePushforwardIso B S hS f hf).symm))⟩,
        (smallToposMorphism B S hS f).preservesFiniteLimits⟩ }

/-- The direct image of `smallToposMorphism f` is the direct image of base change of étale charts.
-/
@[stacks 03G2 "part (4), induced morphism of topoi"]
noncomputable def smallBaseChangeTopos {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    letI := (smallBaseChange_isMorphismOfSites B S hS f hf).toIsContinuous
    (smallToposMorphism B S hS f).pushforward ≅
      (smallBaseChange B S hS f hf).sheafPushforwardContinuous (Type (u + 1))
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) :=
  letI := (smallBaseChange_isMorphismOfSites B S hS f hf).toIsContinuous
  ((Functor.whiskeringLeft _ _ _).obj
    ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type (u + 1))
      (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X))).preimageIso
    (smallToposMorphismComparison B S hS f ≪≫
      (smallBaseChangePushforwardIso B S hS f hf).symm)

end AlgebraicGeometry.Space

end
