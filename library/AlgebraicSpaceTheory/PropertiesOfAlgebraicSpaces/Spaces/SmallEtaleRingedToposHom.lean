/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRingedToposHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleEssentiallySmall
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf

/-!
# The morphism of small étale ringed topoi of a morphism of algebraic spaces

A morphism `f : X ⟶ Y` of algebraic spaces over `S` induces a morphism of the small étale ringed
topoi.  It consists of the morphism of topoi `AlgebraicGeometry.Space.smallToposMorphismTypeU` and
of the structure map `AlgebraicGeometry.Space.structureSharp`.

## Main definitions

* `AlgebraicGeometry.Space.ChartDiagram`, `AlgebraicGeometry.Space.FMap`: commutative squares of
  étale charts over a morphism, and maps of sections along the morphism.
* `AlgebraicGeometry.Space.smallEtaleRingedTopos`: the small étale ringed topos.
* `AlgebraicGeometry.Space.structureSharpCommRing`: the structure map as a morphism of sheaves of
  commutative rings.
* `AlgebraicGeometry.Space.smallEtaleRingedToposHom`: the morphism of ringed topoi.
* `AlgebraicGeometry.Space.smallEtaleRingedToposHomRepresentableIso`,
  `AlgebraicGeometry.Space.smallEtaleRingedToposHomRepresentableRingIso`: its direct image for a
  representable morphism is base change of étale charts.
* `AlgebraicGeometry.Space.smallEtaleRingedToposHomCompRingIso`: the direct image of a composite.
* `AlgebraicGeometry.Space.IsChartCorrespondence`: the property which characterizes the bijection
  between maps along `f` and morphisms to the direct image.

## Main results

* `AlgebraicGeometry.Space.forgetCommRingSheaf_map_fSharp`: the structure map of the morphism of
  ringed topoi is `AlgebraicGeometry.Space.structureSharp`.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

/-! ### Sheaves of commutative rings and natural isomorphisms -/

namespace DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

section Transport

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww'} RingCat.{ww'})]
  [J.HasSheafCompose (forget CommRingCat.{ww})] [K.HasSheafCompose (forget CommRingCat.{ww'})]
  {Φ Φ' : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)}
  [PreservesFiniteProducts Φ] [PreservesFiniteProducts Φ']
  (O : Sheaf K CommRingCat.{ww'})

/-- The isomorphism of functors on sheaves of commutative rings induced by `θ : Φ ≅ Φ'` is `θ` on
sheaves of sets. -/
@[simp]
lemma underlyingRingSheaf_map_pullbackCommRingSheafFunctorIsoOfNatIso_hom (θ : Φ ≅ Φ') :
    (sheafCompose J (forget CommRingCat.{ww})).map
        ((pullbackCommRingSheafFunctorIsoOfNatIso J θ).hom.app O) =
      θ.hom.app (DCAG.underlyingRingSheaf K O) :=
  (congrArg (fun m ↦ (sheafCompose J (forget CommRingCat.{ww})).map m)
      (pullbackCommRingSheafFunctorIsoOfNatIso_hom_app J θ O)).trans
    (pullbackCommRingSheafIsoOfNatIso_hom_forget J θ O)

end Transport

section Restriction

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  [K.HasSheafCompose (forget₂ CommRingCat.{ww} RingCat.{ww})]
  (G : C ⥤ D) [G.IsContinuous J K]

/-- The isomorphism `restrictionCommRingNatIso` is the identity on sheaves of sets. -/
@[simp]
lemma underlyingRingSheaf_map_restrictionCommRingNatIso_hom
    [J.HasSheafCompose (forget CommRingCat.{ww})] [K.HasSheafCompose (forget CommRingCat.{ww})]
    (O : Sheaf K CommRingCat.{ww}) :
    (sheafCompose J (forget CommRingCat.{ww})).map
        ((restrictionCommRingNatIso J K G).hom.app O) =
      𝟙 ((G.sheafPushforwardContinuous (Type ww) J K).obj
        (DCAG.underlyingRingSheaf K O)) :=
  restrictionCommRingIso_hom_forget J K G O

end Restriction

end DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.Space

universe u v w

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Maps of sections along a morphism -/

section FMap

variable (F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : F ⟶ G)

/-- A commutative square of an étale chart `U` of `F` and an étale chart `V` of `G` over a morphism
`f : F ⟶ G`. -/
structure ChartDiagram where
  /-- The étale chart of the source. -/
  U : SmallEtale B S hS F
  /-- The étale chart of the target. -/
  V : SmallEtale B S hS G
  /-- The morphism of the charts. -/
  g : (SmallEtale.toOver B S hS F).obj U ⟶ (SmallEtale.toOver B S hS G).obj V
  /-- The square commutes. -/
  comm : U.1.hom ≫ f = yoneda.map g ≫ V.1.hom

/-- A map of sections from `Q` to `P` along `f : F ⟶ G`: a map for each square of étale charts,
compatible with restriction. -/
@[stacks 03G3]
structure FMap (P : (SmallEtale B S hS F)ᵒᵖ ⥤ Type v)
    (Q : (SmallEtale B S hS G)ᵒᵖ ⥤ Type w) where
  /-- The map of sections for a square of étale charts. -/
  app : (d : ChartDiagram B S hS F G f) → Q.obj (op d.V) → P.obj (op d.U)
  /-- The maps of sections commute with restriction. -/
  naturality : ∀ (d d' : ChartDiagram B S hS F G f) (i : d'.U ⟶ d.U) (j : d'.V ⟶ d.V),
      (SmallEtale.toOver B S hS F).map i ≫ d.g =
        d'.g ≫ (SmallEtale.toOver B S hS G).map j →
      ∀ s : Q.obj (op d.V), app d' (Q.map j.op s) = P.map i.op (app d s)

end FMap

/-- The small étale ringed topos of an algebraic space. -/
noncomputable abbrev smallEtaleRingedTopos (X : AlgebraicSpaces B S hS) :
    RingedTopos.{u, u + 1, u} :=
  { C := SmallEtale B S hS X.1
    J := SmallEtale.topology B S hS X.1
    O := structureSheaf B S hS X.1 X.2 }

variable {X Y : AlgebraicSpaces B S hS}

/-- The structure map of a morphism of algebraic spaces, as a morphism of sheaves of commutative
rings. -/
noncomputable def structureSharpCommRing (f : X ⟶ Y) :
    (smallEtaleRingedTopos B S hS Y).O ⟶
      (pushforwardCommRingFunctor.{u, u, u, u + 1, u, u + 1}
        (smallToposMorphismTypeU B S hS f)).obj (smallEtaleRingedTopos B S hS X).O :=
  (fullyFaithfulForgetCommRingSheaf.{u, u, u + 1}
    (SmallEtale.topology B S hS Y.1)).preimage (structureSharp B S hS f)

/-- The morphism `structureSharpCommRing` is `structureSharp` on sheaves of rings. The definition of
`structureSharpCommRing` uses choice and is irreducible, so this lemma characterizes it. -/
theorem map_structureSharpCommRing (f : X ⟶ Y) :
    (sheafCompose (SmallEtale.topology B S hS Y.1)
          (forget₂ CommRingCat.{u} RingCat.{u})).map (structureSharpCommRing B S hS f) =
      structureSharp B S hS f :=
  (fullyFaithfulForgetCommRingSheaf.{u, u, u + 1}
    (SmallEtale.topology B S hS Y.1)).map_preimage _

attribute [irreducible] structureSharpCommRing

/-- The morphism of small étale ringed topoi of a morphism of algebraic spaces. -/
@[stacks 03G8 "canonical morphism of ringed topoi",
  stacks 0DF9 "case (4): f_small as a morphism of ringed topoi"]
noncomputable def smallEtaleRingedToposHom (f : X ⟶ Y) :
    RingedToposHom (smallEtaleRingedTopos B S hS X) (smallEtaleRingedTopos B S hS Y) where
  toToposHom := smallToposMorphismTypeU B S hS f
  fSharp := structureSharpCommRing B S hS f

/-- The direct image of `smallEtaleRingedToposHom f` corresponds to that of the spaces-étale topoi.
-/
@[stacks 03G8 "underlying geometric morphism"]
noncomputable def smallEtaleRingedToposHomPushforwardIso (f : X ⟶ Y) :
    ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type u)
          (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)) ⋙
        (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward ≅
      ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)) ⋙
        (comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
          (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y) :=
  smallToposMorphismTypeUComparison B S hS f

/-- The direct image of the spaces-étale topoi along a composite is the composite of the direct
images. -/
noncomputable def spacesBaseChangePushforwardCompTypeU {X Y Z : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
        (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)) ⋙
      ((spacesBaseChange B S hS g).functor.sheafPushforwardContinuous (Type u)
        (SpacesEtale.topology B S hS Z) (SpacesEtale.topology B S hS Y)) ≅
      (spacesBaseChange B S hS (f ≫ g)).functor.sheafPushforwardContinuous (Type u)
        (SpacesEtale.topology B S hS Z) (SpacesEtale.topology B S hS X) :=
  Functor.sheafPushforwardContinuousComp' (spacesBaseChangeComp B S hS f g) (Type u)
    (SpacesEtale.topology B S hS Z) (SpacesEtale.topology B S hS Y)
    (SpacesEtale.topology B S hS X)

/-- The direct images of the two base changes agree under the comparison of the topoi, for sheaves
in `Type u`. -/
noncomputable def smallBaseChangePushforwardIsoTypeU (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    letI := isContinuous_smallBaseChange B S hS f hf
    ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)) ⋙
      (smallBaseChange B S hS f hf).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) ≅
    ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
        (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)) ⋙
      (comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y) :=
  letI := isContinuous_smallBaseChange B S hS f hf
  letI := Functor.isContinuous_comp (smallBaseChange B S hS f hf) (comparisonFunctor B S hS X)
    (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)
    (SpacesEtale.topology B S hS X)
  letI := Functor.isContinuous_comp (comparisonFunctor B S hS Y)
    (spacesBaseChange B S hS f).functor (SmallEtale.topology B S hS Y.1)
    (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)
  Functor.sheafPushforwardContinuousComp (smallBaseChange B S hS f hf)
      (comparisonFunctor B S hS X) (Type u) (SmallEtale.topology B S hS Y.1)
      (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X) ≪≫
    Functor.sheafPushforwardContinuousIso (smallBaseChangeComparison B S hS f hf)
      (Type u) (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS X) ≪≫
    (Functor.sheafPushforwardContinuousComp (comparisonFunctor B S hS Y)
      (spacesBaseChange B S hS f).functor (Type u) (SmallEtale.topology B S hS Y.1)
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)).symm

/-- The direct image of `smallEtaleRingedToposHom f` for a representable morphism `f` is restriction
along base change of étale charts. -/
@[stacks 03G8 "agreement with scheme-chart base change"]
noncomputable def smallEtaleRingedToposHomRepresentableIso (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    letI := (smallBaseChange_isMorphismOfSites B S hS f hf).toIsContinuous
    (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward ≅
      (smallBaseChange B S hS f hf).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) :=
  letI := (smallBaseChange_isMorphismOfSites B S hS f hf).toIsContinuous
  ((Functor.whiskeringLeft _ _ _).obj
    ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type u)
      (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X))).preimageIso
    (smallToposMorphismTypeUComparison B S hS f ≪≫
      (smallBaseChangePushforwardIsoTypeU B S hS f hf).symm)

/-- The direct image of sheaves of commutative rings for a representable morphism `f` is restriction
along base change of étale charts. -/
noncomputable def smallEtaleRingedToposHomRepresentableRingIso (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    letI := (smallBaseChange_isMorphismOfSites B S hS f hf).toIsContinuous
    pushforwardCommRingFunctor.{u, u, u, u + 1, u, u + 1}
        (smallEtaleRingedToposHom B S hS f).toToposHom ≅
      (smallBaseChange B S hS f hf).sheafPushforwardContinuous CommRingCat.{u}
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) :=
  letI := (smallBaseChange_isMorphismOfSites B S hS f hf).toIsContinuous
  pullbackCommRingSheafFunctorIsoOfNatIso.{u, u, u, u + 1, u, u + 1}
      (SmallEtale.topology B S hS Y.1)
      (Φ := (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward)
      (Φ' := (smallBaseChange B S hS f hf).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1))
      (smallEtaleRingedToposHomRepresentableIso B S hS f hf) ≪≫
    restrictionCommRingNatIso.{u, u, u + 1, u, u + 1}
      (SmallEtale.topology B S hS Y.1)
      (SmallEtale.topology B S hS X.1) (smallBaseChange B S hS f hf)

/-- The isomorphism on sheaves of commutative rings is the isomorphism on sheaves of sets. -/
theorem smallEtaleRingedToposHom_representableRing_forget (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom)
    (R : Sheaf (SmallEtale.topology B S hS X.1) CommRingCat.{u}) :
    letI := (smallBaseChange_isMorphismOfSites B S hS f hf).toIsContinuous
    (smallEtaleRingedTopos B S hS Y).forgetRing.map
        ((smallEtaleRingedToposHomRepresentableRingIso B S hS f hf).hom.app R) =
      (smallEtaleRingedToposHomRepresentableIso B S hS f hf).hom.app
        ((smallEtaleRingedTopos B S hS X).forgetRing.obj R) := by
  have := (smallBaseChange_isMorphismOfSites B S hS f hf).toIsContinuous
  simp only [smallEtaleRingedToposHomRepresentableRingIso, Iso.trans_hom, NatTrans.comp_app,
    CategoryTheory.Functor.map_comp,
    underlyingRingSheaf_map_pullbackCommRingSheafFunctorIsoOfNatIso_hom,
    underlyingRingSheaf_map_restrictionCommRingNatIso_hom]
  exact Category.comp_id _

/-- The structure map of `smallEtaleRingedToposHom f` is `structureSharp f` on sheaves of rings. -/
@[simp]
theorem forgetCommRingSheaf_map_fSharp (f : X ⟶ Y) :
    (sheafCompose (SmallEtale.topology B S hS Y.1)
          (forget₂ CommRingCat.{u} RingCat.{u})).map
        (smallEtaleRingedToposHom B S hS f).fSharp =
      structureSharp B S hS f :=
  map_structureSharpCommRing B S hS f

/-! ### Composition -/

/-- The direct image of the small étale topoi along a composite is the composite of the direct
images. -/
noncomputable def smallToposMorphismTypeUComp {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (MorphismOfTopoi.comp (smallToposMorphismTypeU B S hS g)
        (smallToposMorphismTypeU B S hS f)).pushforward ≅
      (smallToposMorphismTypeU B S hS (f ≫ g)).pushforward :=
  MorphismOfTopoi.transportCompPushforward _ _ (smallEtaleToposEquivTypeU B S hS X)
      (smallEtaleToposEquivTypeU B S hS Y) (smallEtaleToposEquivTypeU B S hS Z) ≪≫
    Functor.isoWhiskerLeft (smallEtaleToposEquivTypeU B S hS X).inverse
      (Functor.isoWhiskerRight (spacesBaseChangePushforwardCompTypeU B S hS f g)
        (smallEtaleToposEquivTypeU B S hS Z).functor)

/-- The isomorphism `smallToposMorphismTypeUComp` corresponds to the isomorphism on the spaces-étale
topoi. -/
theorem smallToposMorphismTypeU_comp_comparison {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y ⟶ Z) (F : Sheaf (SpacesEtale.topology B S hS X) (Type u)) :
    (smallToposMorphismTypeU B S hS g).pushforward.map
        ((smallToposMorphismTypeUComparison B S hS f).hom.app F) ≫
      (smallToposMorphismTypeUComparison B S hS g).hom.app
        (((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)).obj F) ≫
      (smallEtaleComparisonRestriction B S hS Z).map
        ((spacesBaseChangePushforwardCompTypeU B S hS f g).hom.app F) =
    (smallToposMorphismTypeUComp B S hS f g).hom.app
        ((smallEtaleComparisonRestriction B S hS X).obj F) ≫
      (smallToposMorphismTypeUComparison B S hS (f ≫ g)).hom.app F :=
  MorphismOfTopoi.transport_comp_pushforward_comparison
    (spacesToposMorphismTypeU B S hS f) (spacesToposMorphismTypeU B S hS g)
    (spacesToposMorphismTypeU B S hS (f ≫ g))
    (spacesBaseChangePushforwardCompTypeU B S hS f g)
    (smallEtaleToposEquivTypeU B S hS X) (smallEtaleToposEquivTypeU B S hS Y)
    (smallEtaleToposEquivTypeU B S hS Z) F

/-- The same for a sheaf `P` on the small étale site with an isomorphism to the restriction of a
sheaf `H` on the spaces-étale site. -/
theorem smallToposMorphismTypeU_comp_presentation {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y ⟶ Z) (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (H : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (e : P ≅ (smallEtaleComparisonRestriction B S hS X).obj H) :
    (smallToposMorphismTypeU B S hS g).pushforward.map
        ((smallToposMorphismTypeU B S hS f).pushforward.map e.hom ≫
          (smallToposMorphismTypeUComparison B S hS f).hom.app H) ≫
      (smallToposMorphismTypeUComparison B S hS g).hom.app
        (((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)).obj H) ≫
      (smallEtaleComparisonRestriction B S hS Z).map
        ((spacesBaseChangePushforwardCompTypeU B S hS f g).hom.app H) =
    (smallToposMorphismTypeUComp B S hS f g).hom.app P ≫
      (smallToposMorphismTypeU B S hS (f ≫ g)).pushforward.map e.hom ≫
      (smallToposMorphismTypeUComparison B S hS (f ≫ g)).hom.app H := by
  have hnat : (smallToposMorphismTypeU B S hS g).pushforward.map
          ((smallToposMorphismTypeU B S hS f).pushforward.map e.hom) ≫
        (smallToposMorphismTypeUComp B S hS f g).hom.app
          ((smallEtaleComparisonRestriction B S hS X).obj H) =
      (smallToposMorphismTypeUComp B S hS f g).hom.app P ≫
        (smallToposMorphismTypeU B S hS (f ≫ g)).pushforward.map e.hom :=
    (smallToposMorphismTypeUComp B S hS f g).hom.naturality e.hom
  rw [CategoryTheory.Functor.map_comp, Category.assoc,
    smallToposMorphismTypeU_comp_comparison B S hS f g H, ← Category.assoc]
  exact Eq.trans (Category.assoc _ _ _).symm
    (congrArg (fun m ↦ m ≫
      (smallToposMorphismTypeUComparison B S hS (f ≫ g)).hom.app H) hnat)

/-- The direct image of sheaves of commutative rings along a composite is the composite of the
direct images. -/
noncomputable def smallEtaleRingedToposHomCompRingIso {X Y Z : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushforwardCommRingFunctor.{u, u, u, u + 1, u, u + 1}
        ((smallEtaleRingedToposHom B S hS g).comp
          (smallEtaleRingedToposHom B S hS f)).toToposHom ≅
      pushforwardCommRingFunctor.{u, u, u, u + 1, u, u + 1}
        (smallEtaleRingedToposHom B S hS (f ≫ g)).toToposHom :=
  pullbackCommRingSheafFunctorIsoOfNatIso.{u, u, u, u + 1, u, u + 1}
    (SmallEtale.topology B S hS Z.1)
    (Φ := ((smallEtaleRingedToposHom B S hS g).comp
      (smallEtaleRingedToposHom B S hS f)).toToposHom.pushforward)
    (Φ' := (smallEtaleRingedToposHom B S hS (f ≫ g)).toToposHom.pushforward)
    (smallToposMorphismTypeUComp B S hS f g)

/-- The bijection `e` between maps of sections along `f` and morphisms to the direct image is given
by restriction: the map of sections for a square is the morphism on sections followed by restriction
along the induced morphism to `X ×_Y V`. -/
def IsChartCorrespondence (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (Q : Sheaf (SmallEtale.topology B S hS Y.1) (Type u))
    (e : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj ≃
      (Q ⟶ (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.obj P)) : Prop :=
  ∀ (H : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (i : P ≅ (smallEtaleComparisonRestriction B S hS X).obj H)
    (ξ : FMap B S hS X.1 Y.1 f.hom P.obj Q.obj)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (h : (comparisonFunctor B S hS X).obj d.U ⟶
      (spacesBaseChange B S hS f).functor.obj ((comparisonFunctor B S hS Y).obj d.V))
    (_hh : HEq
      (((SpacesEtale.toSpaces B S hS X).map h) ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d.V)).hom
      (yoneda.map d.g))
    (s : Q.obj.obj (op d.V)),
    let ψ : Q ⟶ (smallEtaleComparisonRestriction B S hS Y).obj
        (((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)).obj H) :=
      e ξ ≫
        (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map i.hom ≫
        (smallEtaleRingedToposHomPushforwardIso B S hS f).hom.app H
    (((sheafToPresheaf (SmallEtale.topology B S hS X.1)
      (Type u)).map i.hom).app (op d.U)) (ξ.app d s) =
      H.obj.map h.op
        (((sheafToPresheaf (SmallEtale.topology B S hS Y.1)
          (Type u)).map ψ).app (op d.V) s)

end AlgebraicGeometry.Space

add_to_stacks 03G8 "schemes regarded as algebraic spaces" AlgebraicGeometry.schemeSpace

end
