/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeModuleSemilinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeRestriction

/-!
# Scalars on the sections of the restriction of a module to an étale chart

Let $M$ be a quasi-coherent $𝒪_X$-module and $A$ an étale chart of $X$ with scheme $T$. The sections
over an open $W$ of $T$ of the restriction of $M$ are the sections of $M$ over the étale chart $W$,
with scalars restricted along a surjective ring map from the functions on $W$.

## Main definitions

* `AlgebraicGeometry.Space.chartSectionsRingHom`: the ring map from the functions on $W$ to the
  sections of $𝒪_X$ over the étale chart $W$.
* `AlgebraicGeometry.Space.chartSectionsLinearEquiv`: the isomorphism of sections, linear over the
  functions on $W$.

## Main results

* `DCAG.SheafOfModules.pushforward_obj_val_obj`,
  `DCAG.SheafOfModules.pushforward_pushforward_obj_val_obj`: the sections of a direct image of a
  sheaf of modules, and of two direct images in a row.
* `DCAG.SheafOfModules.pushforward_pushforward_obj`: two direct images in a row are the direct image
  along the composite.
* `AlgebraicGeometry.Space.surjective_chartSectionsRingHom`: the ring map is surjective.
* `AlgebraicGeometry.Space.restrictModule_chartSchemeEtaleModule_obj_moduleCat`: the sections of the
  restriction of $M$.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace DCAG.SheafOfModules

universe w m v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : CategoryTheory.Sheaf J RingCat.{w}} {R : CategoryTheory.Sheaf K RingCat.{w}}
  [F.IsContinuous J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R)
  (N : _root_.SheafOfModules.{m} R) (A : C)

/-- The sections over `A` of the direct image of `N` along `F` and `φ` are the sections of `N` over
`F.obj A`, with scalars restricted along the component of `φ` at `A`. -/
theorem pushforward_obj_val_obj :
    ((_root_.SheafOfModules.pushforward.{m} φ).obj N).val.obj (op A) =
      (ModuleCat.restrictScalars (φ.hom.app (op A)).hom).obj (N.val.obj (op (F.obj A))) := rfl

section TwoLayers

universe v₃ u₃

variable {E : Type u₃} [Category.{v₃} E] {L : GrothendieckTopology E} {G : D ⥤ E}
  [G.IsContinuous K L] {Q : CategoryTheory.Sheaf L RingCat.{w}}
  (ψ : R ⟶ (G.sheafPushforwardContinuous RingCat.{w} K L).obj Q)

/-- The sections over `A` of the direct image along `F` of the direct image of `N` along `G` are the
sections of `N` over `G.obj (F.obj A)`, with scalars restricted along the composite of the two ring
maps. -/
theorem pushforward_pushforward_obj_val_obj (N : _root_.SheafOfModules.{m} Q) (A : C) :
    ((_root_.SheafOfModules.pushforward.{m} φ).obj
        ((_root_.SheafOfModules.pushforward.{m} ψ).obj N)).val.obj (op A) =
      (ModuleCat.restrictScalars
          ((ψ.hom.app (op (F.obj A))).hom.comp (φ.hom.app (op A)).hom)).obj
        (N.val.obj (op (G.obj (F.obj A)))) := rfl

-- Implementation note: stated for a bare pair of morphisms of sheaves of rings, since checking
-- the same equality after the functors are spelled out exhausts the heartbeat budget in `whnf`.
/-- The direct image along `F` of the direct image of `N` along `G` is the direct image along `F ⋙
G`, with the composite of the two maps of sheaves of rings. -/
theorem pushforward_pushforward_obj (N : _root_.SheafOfModules.{m} Q) :
    haveI : (F ⋙ G).IsContinuous J L := Functor.isContinuous_comp _ _ _ K _
    (_root_.SheafOfModules.pushforward.{m} φ).obj
        ((_root_.SheafOfModules.pushforward.{m} ψ).obj N) =
      (_root_.SheafOfModules.pushforward.{m} (F := F ⋙ G)
        (φ ≫ (F.sheafPushforwardContinuous RingCat.{w} J K).map ψ)).obj N := rfl

end TwoLayers

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))

/-! ### The ring map -/

/-- The ring map from the functions on an open `W` of the scheme of an étale chart to the sections
of $𝒪_X$ over the étale chart `W`. -/
noncomputable def chartSectionsRingHom (A : SmallEtale B S hS X.1)
    (W : (chartScheme A).Opens) :
    (chartScheme A).ringCatSheaf.obj.obj (op W) →+*
      (structureRingSheaf B S hS X).obj.obj (op (openChartOfComparison B S hS X A W)) :=
  RingHom.comp
    ((DCAG.SheafOfModules.reindexBackSharp
        (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
        (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A))
        (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A))).hom.app
      (op (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property W))).hom
    ((_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
      (chartScheme A) (chartFppfObject B S hS X A).left.property).hom.app (op W)).hom

/-- The ring map `AlgebraicGeometry.Space.chartSectionsRingHom` is surjective. -/
theorem surjective_chartSectionsRingHom (A : SmallEtale B S hS X.1)
    (W : (chartScheme A).Opens) :
    Function.Surjective (chartSectionsRingHom B S hS X A W) := by
  have h := Function.Surjective.comp
    (DCAG.SheafOfModules.surjective_reindexBackSharp_app
      (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
      (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A))
      (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A))
      (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property W))
    (_root_.AlgebraicGeometry.SmallEtale.surjective_structureMap_hom_app
      (associatedBigEtaleSite B) (chartScheme A)
      (chartFppfObject B S hS X A).left.property W)
  exact h

/-! ### The sections of the restriction -/

/-- The restriction of `M` to the small étale site of the scheme of an étale chart is the direct
image of the restriction to the small étale site of the chart. -/
theorem chartSchemeEtaleModule_eq_pushforward (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    chartSchemeEtaleModule B S hS X M hM A =
      (SheafOfModules.pushforward.{u} (DCAG.SheafOfModules.reindexBackSharp
          (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
          (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A))
          (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)))).obj
        (chartSmallEtaleRestriction B S hS X M A) := rfl

/-- The sections of the restriction of `M` to the small étale site of a chart over an object are the
sections of `M` over the corresponding étale chart of $X$. -/
theorem chartSmallEtaleRestriction_obj_moduleCat (A : SmallEtale B S hS X.1)
    (P : SmallEtale B S hS (chartSpace B S hS X A).1) :
    (chartSmallEtaleRestriction B S hS X M A).val.obj (op P) =
      M.val.obj (op ((SmallEtale.chartLocalizationEquivalence B S hS X.1 A).functor.obj P).left) :=
  rfl

/-- The sections of the restriction of `M` over an open `W` of the scheme of an étale chart are the
sections of `M` over the étale chart `W`, with scalars restricted along
`AlgebraicGeometry.Space.chartSectionsRingHom`. -/
theorem restrictModule_chartSchemeEtaleModule_obj_moduleCat
    (hM : M.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) (W : (chartScheme A).Opens) :
    ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op W) =
      (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A W)).obj
        (M.val.obj (op (openChartOfComparison B S hS X A W))) :=
  ((congrArg (fun Z ↦ ((_root_.AlgebraicGeometry.SmallEtale.restrictModule
            (associatedBigEtaleSite B) (chartScheme A)
            (chartFppfObject B S hS X A).left.property).obj Z).val.obj (op W))
        (chartSchemeEtaleModule_eq_pushforward B S hS X M hM A)).trans
      (DCAG.SheafOfModules.pushforward_pushforward_obj_val_obj
        (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
          (chartScheme A) (chartFppfObject B S hS X A).left.property)
        (DCAG.SheafOfModules.reindexBackSharp
          (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
          (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A))
          (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)))
        (chartSmallEtaleRestriction B S hS X M A) W)).trans
    (congrArg (fun Z ↦ (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A W)).obj Z)
      (chartSmallEtaleRestriction_obj_moduleCat B S hS X M A _))

/-- The isomorphism between the sections of the restriction of `M` over an open `W` of the scheme of
an étale chart and the sections of `M` over the étale chart `W`, linear over the functions on `W`.
-/
noncomputable def chartSectionsLinearEquiv (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) (W : (chartScheme A).Opens) :
    ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op W)
      ≃ₗ[(chartScheme A).ringCatSheaf.obj.obj (op W)]
        (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A W)).obj
          (M.val.obj (op (openChartOfComparison B S hS X A W))) :=
  (eqToIso (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X M hM A W)).toLinearEquiv

end AlgebraicGeometry.Space

end
