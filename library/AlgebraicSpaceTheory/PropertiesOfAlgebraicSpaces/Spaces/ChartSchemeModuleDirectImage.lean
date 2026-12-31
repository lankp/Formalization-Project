/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeModuleDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleSemilinear

/-!
# The restriction of a module to an étale chart as a direct image

Let $M$ be a quasi-coherent $𝒪_X$-module and $A$ an étale chart of $X$. The restriction of $M$ to
the opens of the scheme of $A$ is the direct image of $M$ along one continuous functor, from these
opens to the étale charts of $X$.

## Main definitions

* `AlgebraicGeometry.Space.chartComparisonFunctor`: the functor that sends an open of the scheme of
  $A$ to its étale chart of $X$.
* `AlgebraicGeometry.Space.chartComparisonRingMap`: the map of structure sheaves over this functor.

## Main results

* `DCAG.SheafOfModules.pushforward_four_obj`: four direct images in a row are the direct image along
  the composite.
* `AlgebraicGeometry.Space.restrictModule_chartSchemeEtaleModule_eq_pushforward`: the restriction of
  $M$ is the direct image along the functor above.
* `AlgebraicGeometry.Space.chartComparisonPushforward_obj_val_obj`: its sections over an open.

## Implementation notes

The topologies are written with `yoneda.obj (chartFppfObject …)`. Instance search does not find the
continuity of the functors for the spelling `(chartSpace …).1`.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace DCAG.SheafOfModules

universe w m v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {L : GrothendieckTopology E}
  {F : C ⥤ D} {G : D ⥤ E}
  {S : CategoryTheory.Sheaf J RingCat.{w}} {R : CategoryTheory.Sheaf K RingCat.{w}}
  {Q : CategoryTheory.Sheaf L RingCat.{w}}
  [F.IsContinuous J K] [G.IsContinuous K L]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R)
  (ψ : R ⟶ (G.sheafPushforwardContinuous RingCat.{w} K L).obj Q)

section FourLayers

universe v₄ v₅ u₄ u₅

variable {E₄ : Type u₄} [Category.{v₄} E₄] {E₅ : Type u₅} [Category.{v₅} E₅]
  {L₄ : GrothendieckTopology E₄} {L₅ : GrothendieckTopology E₅}
  {G₃ : E ⥤ E₄} {G₄ : E₄ ⥤ E₅}
  {Q₄ : CategoryTheory.Sheaf L₄ RingCat.{w}} {Q₅ : CategoryTheory.Sheaf L₅ RingCat.{w}}
  [G₃.IsContinuous L L₄] [G₄.IsContinuous L₄ L₅]
  (χ : Q ⟶ (G₃.sheafPushforwardContinuous RingCat.{w} L L₄).obj Q₄)
  (ω : Q₄ ⟶ (G₄.sheafPushforwardContinuous RingCat.{w} L₄ L₅).obj Q₅)

/-- The iterated direct image of `N` along four continuous functors, each with a map of sheaves of
rings, is the direct image along the composite functor with the composite map of sheaves of rings.
-/
theorem pushforward_four_obj (N : _root_.SheafOfModules.{m} Q₅) :
    haveI : (F ⋙ G).IsContinuous J L := Functor.isContinuous_comp _ _ _ K _
    haveI : (G₃ ⋙ G₄).IsContinuous L L₅ := Functor.isContinuous_comp _ _ _ L₄ _
    haveI : ((F ⋙ G) ⋙ (G₃ ⋙ G₄)).IsContinuous J L₅ := Functor.isContinuous_comp _ _ _ L _
    (_root_.SheafOfModules.pushforward.{m} φ).obj
        ((_root_.SheafOfModules.pushforward.{m} ψ).obj
          ((_root_.SheafOfModules.pushforward.{m} χ).obj
            ((_root_.SheafOfModules.pushforward.{m} ω).obj N)))
      = (_root_.SheafOfModules.pushforward.{m} (F := (F ⋙ G) ⋙ (G₃ ⋙ G₄))
          ((φ ≫ (F.sheafPushforwardContinuous RingCat.{w} J K).map ψ) ≫
            ((F ⋙ G).sheafPushforwardContinuous RingCat.{w} J L).map
              (χ ≫ (G₃.sheafPushforwardContinuous RingCat.{w} L L₄).map ω))).obj N := rfl

end FourLayers

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))

/-! ### The functor from opens to étale charts -/

/-- The functor that sends an open of the scheme of an étale chart `A` to the étale chart of $X$
that it gives. -/
noncomputable abbrev chartComparisonFunctor (A : SmallEtale B S hS X.1) :
    (chartScheme A).Opens ⥤ SmallEtale B S hS X.1 :=
  ((_root_.AlgebraicGeometry.SmallEtale.opensToSmallEtale (associatedBigEtaleSite B)
      (chartScheme A) (chartFppfObject B S hS X A).left.property) ⋙
    (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A)).inverse) ⋙
    ((SmallEtale.chartLocalizationEquivalence B S hS X.1 A).functor ⋙ Over.forget A)

/-- The morphism of étale charts of $X$ given by an inclusion of opens of the scheme of an étale
chart. -/
noncomputable abbrev openChartOfComparisonHom (A : SmallEtale B S hS X.1)
    {V' V : (chartScheme A).Opens} (h : V' ≤ V) :
    openChartOfComparison B S hS X A V' ⟶ openChartOfComparison B S hS X A V :=
  (chartComparisonFunctor B S hS X A).map (homOfLE h)

/-- A morphism of étale charts is determined by its morphism of schemes. -/
theorem hom_ext_of_toScheme_map_eq {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {P Q : SmallEtale B S hS F} {a b : P ⟶ Q}
    (hab : (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map a)
      = (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map b)) : a = b :=
  ObjectProperty.hom_ext _ <| CostructuredArrow.hom_ext _ _ <| Over.OverMorphism.ext <|
    B.inclusion.map_injective hab

/-- The morphism of schemes of the morphism of étale charts given by $V' ⊆ V$ is the inclusion of
the open subschemes. -/
theorem toScheme_map_toOver_map_openChartOfComparisonHom (A : SmallEtale B S hS X.1)
    {V' V : (chartScheme A).Opens} (h : V' ≤ V) :
    (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map
        (openChartOfComparisonHom B S hS X A h))
      = (chartScheme A).homOfLE h := rfl

/-! ### Continuity -/

/-- The equivalence from the small étale site of an étale chart to the localization at that chart is
continuous. -/
instance isContinuous_chartLocalizationEquivalence_yoneda (A : SmallEtale B S hS X.1) :
    (SmallEtale.chartLocalizationEquivalence B S hS X.1 A).functor.IsContinuous
      (SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
      ((SmallEtale.topology B S hS X.1).over A) :=
  isContinuous_chartLocalization_chartSpace B S hS X A

/-- The equivalence from the small étale site of an étale chart to the localization at that chart,
followed by the projection from the localization, is continuous. -/
instance isContinuous_chartLocalizationEquivalence_comp_forget (A : SmallEtale B S hS X.1) :
    ((SmallEtale.chartLocalizationEquivalence B S hS X.1 A).functor ⋙
      Over.forget A).IsContinuous
      (SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
      (SmallEtale.topology B S hS X.1) :=
  Functor.isContinuous_comp _ _ _ ((SmallEtale.topology B S hS X.1).over A) _

/-- The functor from the opens of the scheme of an étale chart to the small étale site of the
algebraic space that this scheme represents is continuous. -/
instance isContinuous_opensToSmallEtale_comp_representedInverse (A : SmallEtale B S hS X.1) :
    ((_root_.AlgebraicGeometry.SmallEtale.opensToSmallEtale (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property) ⋙
      (representedSmallEtaleEquivalence B S hS
        (chartFppfObject B S hS X A)).inverse).IsContinuous
      (Opens.grothendieckTopology ↥(chartScheme A))
      (SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A))) :=
  Functor.isContinuous_comp _ _ _
    (_root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B) (chartScheme A)
      (chartFppfObject B S hS X A).left.property) _

/-- The functor from the opens of the scheme of an étale chart to the étale charts of $X$ is
continuous. -/
instance isContinuous_chartComparisonFunctor (A : SmallEtale B S hS X.1) :
    (chartComparisonFunctor B S hS X A).IsContinuous
      (Opens.grothendieckTopology ↥(chartScheme A)) (SmallEtale.topology B S hS X.1) :=
  Functor.isContinuous_comp _ _ _
    (SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A))) _

/-! ### The map of structure sheaves -/

/-- The map of structure sheaves from the opens of the scheme of an étale chart to the small étale
site of the algebraic space that this scheme represents. -/
noncomputable def chartComparisonRingMapZariski (A : SmallEtale B S hS X.1) :
    (chartScheme A).ringCatSheaf ⟶
      (((_root_.AlgebraicGeometry.SmallEtale.opensToSmallEtale (associatedBigEtaleSite B)
          (chartScheme A) (chartFppfObject B S hS X A).left.property) ⋙
        (representedSmallEtaleEquivalence B S hS
          (chartFppfObject B S hS X A)).inverse).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology ↥(chartScheme A))
        (SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))).obj
          (chartStructureRingSheaf B S hS X A) :=
  (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B) (chartScheme A)
      (chartFppfObject B S hS X A).left.property) ≫
    ((_root_.AlgebraicGeometry.SmallEtale.opensToSmallEtale (associatedBigEtaleSite B)
          (chartScheme A)
          (chartFppfObject B S hS X A).left.property).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology ↥(chartScheme A))
        (_root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
          (chartScheme A) (chartFppfObject B S hS X A).left.property)).map
      (DCAG.SheafOfModules.reindexBackSharp
        (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
        (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A))
        (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)))

/-- The map of structure sheaves from the small étale site of an étale chart to that of $X$. -/
noncomputable def chartComparisonRingMapEtale (A : SmallEtale B S hS X.1) :
    chartStructureRingSheaf B S hS X A ⟶
      (((SmallEtale.chartLocalizationEquivalence B S hS X.1 A).functor ⋙
        Over.forget A).sheafPushforwardContinuous RingCat.{u}
        (SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
        (SmallEtale.topology B S hS X.1)).obj (structureRingSheaf B S hS X) :=
  (𝟙 (chartStructureRingSheaf B S hS X A)) ≫
    ((SmallEtale.chartLocalizationEquivalence B S hS X.1
          A).functor.sheafPushforwardContinuous RingCat.{u}
        (SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
        ((SmallEtale.topology B S hS X.1).over A)).map
      (𝟙 ((structureRingSheaf B S hS X).over A))

/-- The map of structure sheaves over `AlgebraicGeometry.Space.chartComparisonFunctor`. -/
noncomputable def chartComparisonRingMap (A : SmallEtale B S hS X.1) :
    (chartScheme A).ringCatSheaf ⟶
      ((chartComparisonFunctor B S hS X A).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology ↥(chartScheme A))
        (SmallEtale.topology B S hS X.1)).obj (structureRingSheaf B S hS X) :=
  chartComparisonRingMapZariski B S hS X A ≫
    (((_root_.AlgebraicGeometry.SmallEtale.opensToSmallEtale (associatedBigEtaleSite B)
          (chartScheme A) (chartFppfObject B S hS X A).left.property) ⋙
        (representedSmallEtaleEquivalence B S hS
          (chartFppfObject B S hS X A)).inverse).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology ↥(chartScheme A))
        (SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))).map
      (chartComparisonRingMapEtale B S hS X A)

/-- The component over an open of the map of structure sheaves is
`AlgebraicGeometry.Space.chartSectionsRingHom`. -/
theorem chartComparisonRingMap_hom_app (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) :
    ((chartComparisonRingMap B S hS X A).hom.app (op V)).hom
      = chartSectionsRingHom B S hS X A V := rfl

/-! ### The restriction as a direct image -/

/-- The restriction of a quasi-coherent $𝒪_X$-module to the opens of the scheme of an étale chart is
its direct image along `AlgebraicGeometry.Space.chartComparisonFunctor`. -/
theorem restrictModule_chartSchemeEtaleModule_eq_pushforward (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)
      = (SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).obj M :=
  DCAG.SheafOfModules.pushforward_four_obj
    (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
      (chartScheme A) (chartFppfObject B S hS X A).left.property)
    (DCAG.SheafOfModules.reindexBackSharp
      (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
      (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A))
      (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)))
    (G₃ := (SmallEtale.chartLocalizationEquivalence B S hS X.1 A).functor)
    (G₄ := Over.forget A)
    (L₄ := (SmallEtale.topology B S hS X.1).over A)
    (L₅ := SmallEtale.topology B S hS X.1)
    (Q₄ := (structureRingSheaf B S hS X).over A)
    (Q₅ := structureRingSheaf B S hS X)
    (𝟙 _) (𝟙 _) M

/-- The sections over an open `V` of the direct image of `M` are the sections of `M` over the étale
chart of `V`, with scalars restricted along the map of structure sheaves. -/
theorem chartComparisonPushforward_obj_val_obj (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) :
    ((SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).obj M).val.obj (op V)
      = (ModuleCat.restrictScalars ((chartComparisonRingMap B S hS X A).hom.app (op V)).hom).obj
          (M.val.obj (op (openChartOfComparison B S hS X A V))) :=
  DCAG.SheafOfModules.pushforward_obj_val_obj (chartComparisonRingMap B S hS X A) M V

end AlgebraicGeometry.Space

end
