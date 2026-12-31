/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePushforwardChartComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.ClosedImmersionStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMap
public import Preliminaries.CommutativeAlgebra.Length.SemilinearTransfer
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModuleNatIso
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleRestriction

/-!
# The direct image of modules along a representable morphism, on charts

Let $f : X → Y$ be a representable morphism of algebraic spaces. The sections of $f_*𝒢$ over an
étale chart $V$ of $Y$ are the sections of $𝒢$ over the chart $V ×_Y X$ of $X$. As functors, $f_*$
is isomorphic to the direct image along base change of étale charts, for sheaves of sets and for
modules.

## Main definitions

* `AlgebraicGeometry.Space.chartRanIso`: $f_*$ of sheaves of sets is restriction along base change
  of charts.
* `AlgebraicGeometry.Space.modulePushforwardChartIso`: the same for modules.
* `AlgebraicGeometry.Space.modulePushforwardIsoChartDirectImage`: the case of a closed immersion.

## Main results

* `AlgebraicGeometry.Space.structureSharp_comp_chartRanIso`: $𝒪_Y → f_*𝒪_X$ is, over $V$, the
  pullback of functions along $V ×_Y X → V$.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 04CF](https://stacks.math.columbia.edu/tag/04CF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

namespace DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  {Φ Φ' Φ'' : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)}
  [PreservesFiniteProducts Φ] [PreservesFiniteProducts Φ'] [PreservesFiniteProducts Φ'']
  (O : Sheaf K RingCat.{ww'})

omit [J.HasSheafCompose (forget RingCat.{ww})] in
/-- The morphisms of pullbacks of a sheaf of rings induced by natural transformations compose. -/
theorem pullbackRingSheafMapOfNatTrans_comp (θ : Φ ⟶ Φ') (θ' : Φ' ⟶ Φ'') :
    pullbackRingSheafMapOfNatTrans J O θ ≫ pullbackRingSheafMapOfNatTrans J O θ' =
      pullbackRingSheafMapOfNatTrans J O (θ ≫ θ') := rfl

end DCAG.Sheaves.ToposPullback

namespace SheafOfModules

universe wv wu wv' wu'

variable {C : Type wu} [Category.{wv} C] {D : Type wu'} [Category.{wv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {G : C ⥤ D} [G.IsContinuous J K]

/-- Pushforward of sheaves of modules followed by restriction of scalars is pushforward along the
composite morphism of sheaves of rings. -/
theorem pushforward_comp_restrictScalars {R : Sheaf K RingCat.{u}} {T S : Sheaf J RingCat.{u}}
    (a : T ⟶ (G.sheafPushforwardContinuous RingCat.{u} J K).obj R) (b : S ⟶ T) :
    SheafOfModules.pushforward.{u} a ⋙ SheafOfModules.restrictScalars b =
      SheafOfModules.pushforward.{u} (b ≫ a) := rfl

end SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### The projections to the charts -/

/-- The projection of a section over the algebraic space `W` to a chart: restriction followed by the
counit of the Kan extension. -/
theorem ranChartCone_π_apply (X : AlgebraicSpaces B S hS)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u) (W : SpacesEtale B S hS X)
    (j : StructuredArrow (op W) (comparisonFunctor B S hS X).op)
    (a : ((comparisonFunctor B S hS X).op.ran.obj F).obj (op W)) :
    (ranChartCone B S hS X F W).π.app j a =
      ((comparisonFunctor B S hS X).op.ranCounit.app F).app j.right
        (((comparisonFunctor B S hS X).op.ran.obj F).map j.hom a) := rfl

/-- The projections to the charts are natural in the presheaf. -/
theorem ranChartCone_π_naturality (X : AlgebraicSpaces B S hS)
    {F F' : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u} (ψ : F ⟶ F') (W : SpacesEtale B S hS X)
    (j : StructuredArrow (op W) (comparisonFunctor B S hS X).op)
    (a : ((comparisonFunctor B S hS X).op.ran.obj F).obj (op W)) :
    (ranChartCone B S hS X F' W).π.app j
        (((comparisonFunctor B S hS X).op.ran.map ψ).app (op W) a) =
      ψ.app j.right ((ranChartCone B S hS X F W).π.app j a) := by
  have h := CategoryTheory.congr_app
    ((comparisonFunctor B S hS X).op.ranCounit.naturality ψ) j.right
  refine (ranChartCone_π_apply B S hS X F' W j _).trans ?_
  refine Eq.trans (congrArg
    (((comparisonFunctor B S hS X).op.ranCounit.app F').app j.right)
    (NatTrans.naturality_apply ((comparisonFunctor B S hS X).op.ran.map ψ) j.hom a).symm) ?_
  exact types_congr_hom h (((comparisonFunctor B S hS X).op.ran.obj F).map j.hom a)

/-- The projections to the charts are compatible with morphisms of charts. -/
theorem ranChartCone_π_comp (X : AlgebraicSpaces B S hS)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u) (W : SpacesEtale B S hS X)
    {j j' : StructuredArrow (op W) (comparisonFunctor B S hS X).op} (φ : j ⟶ j')
    (a : ((comparisonFunctor B S hS X).op.ran.obj F).obj (op W)) :
    F.map φ.right ((ranChartCone B S hS X F W).π.app j a) =
      (ranChartCone B S hS X F W).π.app j' a :=
  types_congr_hom ((ranChartCone B S hS X F W).w φ) a

/-! ### The base change of a chart -/

/-- A morphism $V₁ → V₂$ of étale charts of $Y$ induces a morphism between their base changes, as
charts over $X ×_Y V₂$. -/
noncomputable def chartBaseChangeArrowMap (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) {V₁ V₂ : SmallEtale B S hS Y.1} (k : V₁ ⟶ V₂) :
    chartBaseChangeArrow B S hS f hf V₂ ⟶
      (StructuredArrow.mk (((spacesBaseChange B S hS f).functor.map
          ((comparisonFunctor B S hS Y).map k)).op ≫
          (chartBaseChangeArrow B S hS f hf V₁).hom) :
        StructuredArrow (op (chartBaseChange B S hS f V₂))
          (comparisonFunctor B S hS X).op) :=
  StructuredArrow.homMk ((smallBaseChange B S hS f hf).map k).op (by
    change (smallBaseChangeComparisonIso B S hS f hf V₂).hom.op ≫
        ((comparisonFunctor B S hS X).map ((smallBaseChange B S hS f hf).map k)).op =
      ((spacesBaseChange B S hS f).functor.map
          ((comparisonFunctor B S hS Y).map k)).op ≫
        (smallBaseChangeComparisonIso B S hS f hf V₁).hom.op
    exact Quiver.Hom.unop_inj ((smallBaseChangeComparison B S hS f hf).hom.naturality k))

/-! ### Sheaves of sets -/

/-- The projection of the sections over $X ×_Y V$ to the sections over the chart $V ×_Y X$. -/
noncomputable abbrev chartRanApp (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u) (V : SmallEtale B S hS Y.1) :
    ((comparisonFunctor B S hS X).op.ran.obj F).obj (op (chartBaseChange B S hS f V)) ⟶
      F.obj (op ((smallBaseChange B S hS f hf).obj V)) :=
  (ranChartCone B S hS X F (chartBaseChange B S hS f V)).π.app
    (chartBaseChangeArrow B S hS f hf V)

/-- The sections over $X ×_Y V$ are the sections over the chart $V ×_Y X$, the initial object of the
category of charts over $X ×_Y V$. -/
noncomputable def chartRanAppIso (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u) (V : SmallEtale B S hS Y.1) :
    ((comparisonFunctor B S hS X).op.ran.obj F).obj (op (chartBaseChange B S hS f V)) ≅
      F.obj (op ((smallBaseChange B S hS f hf).obj V)) :=
  IsLimit.conePointUniqueUpToIso (ranChartIsLimit B S hS X F (chartBaseChange B S hS f V))
    (limitOfDiagramInitial (chartBaseChangeArrowIsInitial B S hS f hf V) _)

/-- The isomorphism `AlgebraicGeometry.Space.chartRanAppIso` is the projection to the chart $V ×_Y
X$. -/
theorem chartRanAppIso_hom (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u) (V : SmallEtale B S hS Y.1) :
    (chartRanAppIso B S hS f hf F V).hom = chartRanApp B S hS f hf F V :=
  have hπ : (coneOfDiagramInitial (chartBaseChangeArrowIsInitial B S hS f hf V)
        (StructuredArrow.proj (op (chartBaseChange B S hS f V))
          (comparisonFunctor B S hS X).op ⋙ F)).π.app
        (chartBaseChangeArrow B S hS f hf V) = 𝟙 _ :=
    (congrArg (StructuredArrow.proj (op (chartBaseChange B S hS f V))
        (comparisonFunctor B S hS X).op ⋙ F).map
      ((chartBaseChangeArrowIsInitial B S hS f hf V).hom_ext _ (𝟙 _))).trans
      (CategoryTheory.Functor.map_id _ _)
  (Category.comp_id _).symm.trans
    ((congrArg (fun q ↦ (chartRanAppIso B S hS f hf F V).hom ≫ q) hπ.symm).trans
      ((limitOfDiagramInitial (chartBaseChangeArrowIsInitial B S hS f hf V) _).fac
        (ranChartCone B S hS X F (chartBaseChange B S hS f V))
        (chartBaseChangeArrow B S hS f hf V)))

/-- The projection to the chart $V ×_Y X$ is an isomorphism. -/
instance isIso_chartRanApp (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (F : (SmallEtale B S hS X.1)ᵒᵖ ⥤ Type u) (V : SmallEtale B S hS Y.1) :
    IsIso (chartRanApp B S hS f hf F V) := by
  rw [← chartRanAppIso_hom]
  infer_instance

/-- The morphism from the direct image of a sheaf of sets $G$ to its restriction along base change
of charts, on sections over $V$ the projection to $V ×_Y X$. -/
noncomputable def chartRanSheafHom (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    (smallEtaleDirectImageRan B S hS f).obj G ⟶
      ((smallBaseChange B S hS f hf).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)).obj G where
  hom :=
    { app := fun V ↦ chartRanApp B S hS f hf G.obj V.unop
      naturality := fun V₂ V₁ m ↦ by
        ext a
        refine (ranChartCone_π_map B S hS X G.obj
          ((spacesBaseChange B S hS f).functor.map
            ((comparisonFunctor B S hS Y).map m.unop))
          (chartBaseChangeArrow B S hS f hf V₁.unop) a).trans ?_
        exact (ranChartCone_π_comp B S hS X G.obj (chartBaseChange B S hS f V₂.unop)
          (chartBaseChangeArrowMap B S hS f hf m.unop) a).symm }

/-- The morphism from the direct image to the restriction along base change of charts is natural in
the sheaf of sets. -/
noncomputable def chartRanNatTrans (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    smallEtaleDirectImageRan B S hS f ⟶
      (smallBaseChange B S hS f hf).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) where
  app G := chartRanSheafHom B S hS f hf G
  naturality G G' ψ := by
    ext V a
    exact ranChartCone_π_naturality B S hS X ψ.hom (chartBaseChange B S hS f V.unop)
      (chartBaseChangeArrow B S hS f hf V.unop) a

/-- For each sheaf of sets the morphism from the direct image to the restriction along base change
of charts is an isomorphism. -/
instance isIso_chartRanSheafHom (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    IsIso (chartRanSheafHom B S hS f hf G) := by
  have happ : ∀ V : (SmallEtale B S hS Y.1)ᵒᵖ,
      IsIso (((sheafToPresheaf (SmallEtale.topology B S hS Y.1) (Type u)).map
        (chartRanSheafHom B S hS f hf G)).app V) := fun V ↦
    isIso_chartRanApp B S hS f hf G.obj V.unop
  have : IsIso ((sheafToPresheaf (SmallEtale.topology B S hS Y.1) (Type u)).map
      (chartRanSheafHom B S hS f hf G)) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ (sheafToPresheaf (SmallEtale.topology B S hS Y.1) (Type u))

/-- The natural transformation `AlgebraicGeometry.Space.chartRanNatTrans` is an isomorphism. -/
instance isIso_chartRanNatTrans (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    IsIso (chartRanNatTrans B S hS f hf) := by
  have happ : ∀ G : Sheaf (SmallEtale.topology B S hS X.1) (Type u),
      IsIso ((chartRanNatTrans B S hS f hf).app G) := fun G ↦
    isIso_chartRanSheafHom B S hS f hf G
  exact NatIso.isIso_of_isIso_app _

/-- The direct image of sheaves of sets along a representable morphism is the restriction along base
change of étale charts. On sections over $V$ the isomorphism is the projection to the chart $V ×_Y
X$. -/
noncomputable def chartRanIso (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom) :
    smallEtaleDirectImageRan B S hS f ≅
      (smallBaseChange B S hS f hf).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) :=
  asIso (chartRanNatTrans B S hS f hf)

/-- Restriction of sheaves of sets along base change of étale charts preserves finite products. -/
theorem preservesFiniteProducts_smallBaseChange_sheafPushforwardContinuous (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    PreservesFiniteProducts ((smallBaseChange B S hS f hf).sheafPushforwardContinuous (Type u)
      (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)) :=
  have := Functor.preservesFiniteLimits_sheafPushforwardContinuous
    (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) (smallBaseChange B S hS f hf)
    (Type u)
  ⟨fun _ ↦ inferInstance⟩

attribute [local instance] preservesFiniteProducts_smallBaseChange_sheafPushforwardContinuous

/-! ### The structure sheaf -/

open DCAG.Sheaves.ToposPullback in
/-- The morphism $𝒪_Y → f_*𝒪_X$, in the form of a Kan extension, is over $V$ the pullback of
functions along $V ×_Y X → V$. -/
theorem structureSharpRan_comp_chartRanIso (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    structureSharpRan B S hS f ≫
        pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
          (structureRingSheaf B S hS X) (chartRanIso B S hS f hf).hom ≫
        (restrictionRingIso (SmallEtale.topology B S hS Y.1)
          (SmallEtale.topology B S hS X.1) (smallBaseChange B S hS f hf)
          (structureRingSheaf B S hS X)).hom =
      smallBaseChangeSharp B S hS f hf := by
  apply Sheaf.hom_ext
  ext V x
  refine (congrArg (fun φ ↦ φ x) ((chartIsLimit B S hS f V.unop).fac
    (chartPullbackCone B S hS f V.unop) (chartBaseChangeArrow B S hS f hf V.unop))).trans ?_
  exact congrArg (fun g ↦ ((forget CommRingCat.{u}).map
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map g).op)) x)
    (chartBaseChangeMap_chartBaseChangeArrow B S hS f hf V.unop)

open DCAG.Sheaves.ToposPullback in
/-- The morphism $𝒪_Y → f_*𝒪_X$ is, over an étale chart $V$ of $Y$, the pullback of functions along
$V ×_Y X → V$. -/
theorem structureSharp_comp_chartRanIso (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    structureSharp B S hS f ≫
        pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
          (structureRingSheaf B S hS X)
          (smallEtaleDirectImageRanIso B S hS f ≪≫ chartRanIso B S hS f hf).hom ≫
        (restrictionRingIso (SmallEtale.topology B S hS Y.1)
          (SmallEtale.topology B S hS X.1) (smallBaseChange B S hS f hf)
          (structureRingSheaf B S hS X)).hom =
      smallBaseChangeSharp B S hS f hf := by
  refine Eq.trans ?_ (structureSharpRan_comp_chartRanIso B S hS f hf)
  rw [structureSharp, Category.assoc]
  refine congrArg (fun q ↦ structureSharpRan B S hS f ≫ q) ?_
  rw [← Category.assoc, pullbackRingSheafMapOfNatTrans_comp, Iso.trans_hom,
    Iso.inv_hom_id_assoc]

/-! ### Modules -/

/-- Base change of étale charts is continuous for the topology of the ringed small étale site of
$X$. -/
instance isContinuous_smallBaseChange_ringedSiteTarget (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    (smallBaseChange B S hS f hf).IsContinuous (SmallEtale.topology B S hS Y.1)
      (smallEtaleRingedSite B S hS X.1 X.2).J :=
  isContinuous_smallBaseChange B S hS f hf

open DCAG.Sheaves.ToposPullback in
/-- The morphism of sheaves of rings from $f_*𝒪_X$ to the restriction of $𝒪_X$ along base change of
étale charts. -/
noncomputable def chartRingSheafMap (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    structureRingSheafDirectImage B S hS f ⟶
      pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS Y.1)
        ((smallBaseChange B S hS f hf).sheafPushforwardContinuous (Type u)
          (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1))
        (structureRingSheaf B S hS X) :=
  pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
    (structureRingSheaf B S hS X)
    (smallEtaleDirectImageRanIso B S hS f ≪≫ chartRanIso B S hS f hf).hom

open DCAG.Sheaves.ToposPullback in
/-- The pushforward of modules along base change of charts, with its scalars restricted along
$f_*𝒪_X$ and $𝒪_Y → f_*𝒪_X$, is `AlgebraicGeometry.Space.smallBaseChangeModulePushforward`. -/
theorem smallBaseChangeModulePushforward_eq (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    ((SheafOfModules.pushforward.{u}
            (𝟙 (((smallBaseChange B S hS f hf).sheafPushforwardContinuous RingCat.{u}
              (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)).obj
              (structureRingSheaf B S hS X))) ⋙
          SheafOfModules.restrictScalars (restrictionRingIso (SmallEtale.topology B S hS Y.1)
            (SmallEtale.topology B S hS X.1) (smallBaseChange B S hS f hf)
            (structureRingSheaf B S hS X)).hom) ⋙
        SheafOfModules.restrictScalars (chartRingSheafMap B S hS f hf)) ⋙
      SheafOfModules.restrictScalars (structureSharp B S hS f) =
    smallBaseChangeModulePushforward.{u, u} B S hS f hf := by
  rw [SheafOfModules.pushforward_comp_restrictScalars, Category.comp_id,
    SheafOfModules.pushforward_comp_restrictScalars,
    SheafOfModules.pushforward_comp_restrictScalars, chartRingSheafMap,
    structureSharp_comp_chartRanIso]
  rfl

open DCAG.Sheaves.ToposPullback in
/-- The direct image of modules along a representable morphism $f$ is the direct image along base
change of étale charts: $(f_*𝒢)(V) ≅ 𝒢(V ×_Y X)$. -/
noncomputable def modulePushforwardChartIso (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    modulePushforward B S hS f ≅ smallBaseChangeModulePushforward.{u, u} B S hS f hf := by
  refine ?_ ≪≫ eqToIso (smallBaseChangeModulePushforward_eq B S hS f hf)
  exact Functor.isoWhiskerRight
    (pullbackModuleFunctorIsoOfNatIso (SmallEtale.topology B S hS Y.1)
        (structureRingSheaf B S hS X)
        (smallEtaleDirectImageRanIso B S hS f ≪≫ chartRanIso B S hS f hf)
        (chartRingSheafMap B S hS f hf)
        (ringSheafMap_pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
          (structureRingSheaf B S hS X)
          (smallEtaleDirectImageRanIso B S hS f ≪≫ chartRanIso B S hS f hf).hom) ≪≫
      Functor.isoWhiskerRight
        (restrictionModuleIso (SmallEtale.topology B S hS Y.1)
          (SmallEtale.topology B S hS X.1) (smallBaseChange B S hS f hf)
          (structureRingSheaf B S hS X)) _)
    (SheafOfModules.restrictScalars (structureSharp B S hS f))

/-! ### Closed immersions -/

/-- The direct image of a module along a closed immersion is its direct image on charts. -/
noncomputable def modulePushforwardIsoChartDirectImage (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (G : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforward B S hS f).obj G ≅ chartDirectImage.{u, u} B S hS f hf G :=
  (modulePushforwardChartIso B S hS f hf.rep).app G

end AlgebraicGeometry.Space

end
