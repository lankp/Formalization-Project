/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartHomEquivComponent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartSchemeModuleSectionsNaturality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleHomEquiv

/-!
# The components of the transport of morphisms to the scheme of a chart

Let `A` be an étale chart of an algebraic space `X` and `M`, `N` quasi-coherent modules. The map
`chartSchemeModuleHomEquiv` transports a morphism `α : M|_A ⟶ N|_A` on the slice to the scheme of
`A`. Over an open subscheme `V` its component is the component of `α` at the object of the slice
that `V` defines.

## Main definitions

* `AlgebraicGeometry.Space.openChartOfComparisonOver`: this object of the slice.
* `AlgebraicGeometry.Space.chartEtaleQcohHom`: the transport of `α` to the small étale site of the
  scheme of `A`.
* `AlgebraicGeometry.Space.chartHomSectionsMap`: the map of sections over `V` that it induces.

## Main results

* `AlgebraicGeometry.Space.chartSectionsLinearEquiv_chartSchemeModuleHomEquiv_apply`,
  `AlgebraicGeometry.Space.chartSectionsLinearEquiv_chartSchemeModuleHomEquiv_symm_apply`: the
  formula for the components, in both directions.

## Implementation notes

The identifications of the modules of sections are equalities, used through `eqToHom`.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace DCAG.SheafOfModules

universe w m v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C₀ : Type u₀} [Category.{v₀} C₀] {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] {C₃ : Type u₃} [Category.{v₃} C₃]
  {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
  {J₃ : GrothendieckTopology C₃}
  {F₁ : C₀ ⥤ C₁} {F₂ : C₁ ⥤ C₂} {F₃ : C₂ ⥤ C₃}
  [inst₁ : F₁.IsContinuous J₀ J₁] [inst₂ : F₂.IsContinuous J₁ J₂]
  [inst₃ : F₃.IsContinuous J₂ J₃]
  {R₀ : CategoryTheory.Sheaf J₀ RingCat.{w}} {R₁ : CategoryTheory.Sheaf J₁ RingCat.{w}}
  {R₃ : CategoryTheory.Sheaf J₃ RingCat.{w}}
  (φ₁ : R₀ ⟶ (F₁.sheafPushforwardContinuous RingCat.{w} J₀ J₁).obj R₁)
  (φ₂ : R₁ ⟶ (F₂.sheafPushforwardContinuous RingCat.{w} J₁ J₂).obj
    ((F₃.sheafPushforwardContinuous RingCat.{w} J₂ J₃).obj R₃))

/-- The component at `A` of the image of `f` under three pushforwards, the innermost along an
identity of rings, is the component of `f` at the image of `A`, with restricted scalars. -/
private theorem pushforward_id_two_map_val_app {M N : _root_.SheafOfModules.{m} R₃} (f : M ⟶ N)
    (A : C₀)
    (k : (_root_.SheafOfModules.pushforward.{m} φ₂).obj
          ((_root_.SheafOfModules.pushforward.{m}
            (𝟙 ((F₃.sheafPushforwardContinuous RingCat.{w} J₂ J₃).obj R₃))).obj M) ⟶
        (_root_.SheafOfModules.pushforward.{m} φ₂).obj
          ((_root_.SheafOfModules.pushforward.{m}
            (𝟙 ((F₃.sheafPushforwardContinuous RingCat.{w} J₂ J₃).obj R₃))).obj N))
    (hk : k = (_root_.SheafOfModules.pushforward.{m} φ₂).map
      ((_root_.SheafOfModules.pushforward.{m}
        (𝟙 ((F₃.sheafPushforwardContinuous RingCat.{w} J₂ J₃).obj R₃))).map f))
    (P : C₃) (hP : F₃.obj (F₂.obj (F₁.obj A)) = P)
    (g : R₀.obj.obj (op A) →+* R₃.obj.obj (op P))
    (hg : g = hP ▸ ((φ₂.hom.app (op (F₁.obj A))).hom.comp (φ₁.hom.app (op A)).hom))
    (hM : ((_root_.SheafOfModules.pushforward.{m} φ₁).obj
        ((_root_.SheafOfModules.pushforward.{m} φ₂).obj
          ((_root_.SheafOfModules.pushforward.{m}
            (𝟙 ((F₃.sheafPushforwardContinuous RingCat.{w} J₂ J₃).obj R₃))).obj M))).val.obj
        (op A) =
      (ModuleCat.restrictScalars g).obj (M.val.obj (op P)))
    (hN : ((_root_.SheafOfModules.pushforward.{m} φ₁).obj
        ((_root_.SheafOfModules.pushforward.{m} φ₂).obj
          ((_root_.SheafOfModules.pushforward.{m}
            (𝟙 ((F₃.sheafPushforwardContinuous RingCat.{w} J₂ J₃).obj R₃))).obj N))).val.obj
        (op A) =
      (ModuleCat.restrictScalars g).obj (N.val.obj (op P))) :
    ((_root_.SheafOfModules.pushforward.{m} φ₁).map k).val.app (op A) ≫ eqToHom hN =
      eqToHom hM ≫ (ModuleCat.restrictScalars g).map (f.val.app (op P)) := by
  subst hP
  subst hk
  subst hg
  rfl

/-- The value of a composite of morphisms of sheaves of modules at a section. -/
theorem comp_val_app_hom_apply {M N P : _root_.SheafOfModules.{m} R₀} (a : M ⟶ N) (b : N ⟶ P)
    (Z : C₀ᵒᵖ) (x : M.val.obj Z) :
    ((a ≫ b).val.app Z).hom x = (b.val.app Z).hom ((a.val.app Z).hom x) := rfl

end DCAG.SheafOfModules

namespace DCAG.ModuleCat

universe v w

/-- The morphism of modules given by an equality is the cast of the underlying types. -/
private theorem eqToHom_hom_apply {R : RingCat.{w}} {U V : _root_.ModuleCat.{v} ↑R} (h : U = V)
    (x : U) :
    (eqToHom h).hom x =
      cast (congrArg (fun W : _root_.ModuleCat.{v} ↑R ↦ (W : Type v)) h) x := by
  subst h
  rfl

end DCAG.ModuleCat

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The object of the slice at a chart `A` that an open subscheme of the scheme of `A` defines. -/
abbrev openChartOfComparisonOver (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) : CategoryTheory.Over A :=
  (SmallEtale.chartLocalizationEquivalence B S hS X.1 A).functor.obj
    ((representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A)).inverse.obj
      (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property V))

variable (M N : SheafOfModules.{u} (structureRingSheaf B S hS X))
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite)

/-- The transport of a morphism `M|_A ⟶ N|_A` on the slice to the small étale site of the scheme of
`A`. -/
def chartEtaleQcohHom (A : SmallEtale B S hS X.1) (α : M.over A ⟶ N.over A) :
    chartSchemeEtaleQcoh B S hS X M hM A ⟶ chartSchemeEtaleQcoh B S hS X N hN A :=
  (representedQuasicoherentEquivalence B S hS (chartFppfObject B S hS X A)).inverse.map
    ((chartSmallEtaleQcohHomEquiv B S hS X M N hM hN A).symm
      (chartSmallEtaleRestrictionHomEquiv B S hS X M N A α))

/-- The transport to the small étale site of the scheme of `A` is a composite of two
pushforwards. -/
theorem ι_map_chartEtaleQcohHom (A : SmallEtale B S hS X.1) (α : M.over A ⟶ N.over A) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A))).ι.map
        (chartEtaleQcohHom B S hS X M N hM hN A α) =
      (SheafOfModules.pushforward.{u} (DCAG.SheafOfModules.reindexBackSharp
          (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
          (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A))
          (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)))).map
        ((SheafOfModules.pushforward.{u}
            (𝟙 (((SmallEtale.chartLocalizationEquivalence B S hS X.1
                    A).functor.sheafPushforwardContinuous RingCat.{u}
                  (SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
                  ((SmallEtale.topology B S hS X.1).over A)).obj
                ((structureRingSheaf B S hS X).over A)))).map α) := rfl

/-- The isomorphism `associatedModuleChartSchemeModuleIso` is natural for morphisms of the
quasi-coherent modules on the small étale site of the scheme of `A`. -/
theorem associatedModuleChartSchemeModuleIso_naturality_hom (A : SmallEtale B S hS X.1)
    (g : chartSchemeEtaleQcoh B S hS X M hM A ⟶ chartSchemeEtaleQcoh B S hS X N hN A) :
    (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
          (chartScheme A) (chartFppfObject B S hS X A).left.property).map
        ((SheafOfModules.isQuasicoherent (chartScheme A).ringCatSheaf).ι.map
          ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleEquivalence'
            (associatedBigEtaleSite B) (chartScheme A)
            (chartFppfObject B S hS X A).left.property).inverse.map g)) ≫
        (associatedModuleChartSchemeModuleIso B S hS X N hN A).hom =
      (associatedModuleChartSchemeModuleIso B S hS X M hM A).hom ≫
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A))).ι.map g :=
  have h := congrArg (fun k ↦
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A))).ι.map k)
    ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleEquivalence'
      (associatedBigEtaleSite B) (chartScheme A)
      (chartFppfObject B S hS X A).left.property).counitIso.hom.naturality g)
  (((SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (representedSchemeStructureSheaf B S hS
        (chartFppfObject B S hS X A))).ι.map_comp _ _).symm.trans
    (h.trans ((SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (representedSchemeStructureSheaf B S hS
        (chartFppfObject B S hS X A))).ι.map_comp _ _)))

/-- The isomorphism `chartSchemeModuleIsoRestrictModule` is natural for morphisms of the
quasi-coherent modules on the small étale site of the scheme of `A`. -/
theorem chartSchemeModuleIsoRestrictModule_naturality_hom (A : SmallEtale B S hS X.1)
    (g : chartSchemeEtaleQcoh B S hS X M hM A ⟶ chartSchemeEtaleQcoh B S hS X N hN A) :
    (SheafOfModules.isQuasicoherent (chartScheme A).ringCatSheaf).ι.map
          ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleEquivalence'
            (associatedBigEtaleSite B) (chartScheme A)
            (chartFppfObject B S hS X A).left.property).inverse.map g) ≫
        (chartSchemeModuleIsoRestrictModule B S hS X N hN A).hom =
      (chartSchemeModuleIsoRestrictModule B S hS X M hM A).hom ≫
        (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
            (chartScheme A) (chartFppfObject B S hS X A).left.property).map
          ((SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
            (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A))).ι.map g) :=
  DCAG.CategoryTheory.comp_unit_comp_map
    (_root_.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction (associatedBigEtaleSite B)
      (chartScheme A) (chartFppfObject B S hS X A).left.property)
    ((SheafOfModules.isQuasicoherent (chartScheme A).ringCatSheaf).ι.map
      ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleEquivalence'
        (associatedBigEtaleSite B) (chartScheme A)
        (chartFppfObject B S hS X A).left.property).inverse.map g))
    (associatedModuleChartSchemeModuleIso B S hS X M hM A).hom
    (associatedModuleChartSchemeModuleIso B S hS X N hN A).hom
    ((SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A))).ι.map g)
    (associatedModuleChartSchemeModuleIso_naturality_hom B S hS X M N hM hN A g)

/-- The transport of `α` to the scheme of `A` corresponds to the restriction of `chartEtaleQcohHom`
to the Zariski site. -/
theorem chartSchemeModuleHomEquiv_naturality (A : SmallEtale B S hS X.1)
    (α : M.over A ⟶ N.over A) :
    chartSchemeModuleHomEquiv B S hS X M N hM hN A α ≫
        (chartSchemeModuleIsoRestrictModule B S hS X N hN A).hom =
      (chartSchemeModuleIsoRestrictModule B S hS X M hM A).hom ≫
        (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
            (chartScheme A) (chartFppfObject B S hS X A).left.property).map
          ((SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
              (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A))).ι.map
            (chartEtaleQcohHom B S hS X M N hM hN A α)) :=
  chartSchemeModuleIsoRestrictModule_naturality_hom B S hS X M N hM hN A
    (chartEtaleQcohHom B S hS X M N hM hN A α)

/-- The map of sections over an open subscheme `V` that the transport of `α` induces. -/
def chartHomSectionsMap (A : SmallEtale B S hS X.1) (α : M.over A ⟶ N.over A)
    (V : (chartScheme A).Opens) :
    ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V) ⟶
      ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X N hN A)).val.obj (op V) :=
  ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
      (chartScheme A) (chartFppfObject B S hS X A).left.property).map
    ((SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A))).ι.map
      (chartEtaleQcohHom B S hS X M N hM hN A α))).val.app (op V)

/-- The formula of `chartSchemeModuleHomEquiv_naturality` at a section. -/
theorem chartSchemeModuleHomEquiv_naturality_apply (A : SmallEtale B S hS X.1)
    (α : M.over A ⟶ N.over A) (V : (chartScheme A).Opens)
    (x : (chartSchemeModule B S hS X M hM A).val.obj (op V)) :
    ((chartSchemeModuleIsoRestrictModule B S hS X N hN A).hom.val.app (op V)).hom
        (((chartSchemeModuleHomEquiv B S hS X M N hM hN A α).val.app (op V)).hom x) =
      (chartHomSectionsMap B S hS X M N hM hN A α V).hom
        (((chartSchemeModuleIsoRestrictModule B S hS X M hM A).hom.val.app (op V)).hom x) :=
  (DCAG.SheafOfModules.comp_val_app_hom_apply _ _ (op V) x).symm.trans
    ((congrArg (fun k ↦ ((k.val.app (op V)).hom x))
        (chartSchemeModuleHomEquiv_naturality B S hS X M N hM hN A α)).trans
      (DCAG.SheafOfModules.comp_val_app_hom_apply _ _ (op V) x))

include hM in
/-- The sections over `V` of the restriction of `M` to the scheme of `A` are the sections of `M|_A`
at the object of the slice that `V` defines. -/
theorem chartSectionsOver_obj_moduleCat (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) :
    ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V) =
      (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A V)).obj
        ((M.over A).val.obj (op (openChartOfComparisonOver B S hS X A V))) :=
  restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X M hM A V

/-- The component over `V` of the restriction of `chartEtaleQcohHom` is the component of `α` at the
object of the slice that `V` defines, for given identifications of the modules of sections. -/
theorem pushforward_chartEtaleQcohHom_naturality (A : SmallEtale B S hS X.1)
    (α : M.over A ⟶ N.over A) (V : (chartScheme A).Opens)
    (hM' : ((SheafOfModules.pushforward.{u} (_root_.AlgebraicGeometry.SmallEtale.structureMap
            (associatedBigEtaleSite B) (chartScheme A)
            (chartFppfObject B S hS X A).left.property)).obj
        ((SheafOfModules.pushforward.{u} (DCAG.SheafOfModules.reindexBackSharp
            (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
            (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A))
            (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)))).obj
          ((SheafOfModules.pushforward.{u}
              (𝟙 (((SmallEtale.chartLocalizationEquivalence B S hS X.1
                      A).functor.sheafPushforwardContinuous RingCat.{u}
                    (SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
                    ((SmallEtale.topology B S hS X.1).over A)).obj
                  ((structureRingSheaf B S hS X).over A)))).obj (M.over A)))).val.obj (op V) =
      (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A V)).obj
        ((M.over A).val.obj (op (openChartOfComparisonOver B S hS X A V))))
    (hN' : ((SheafOfModules.pushforward.{u} (_root_.AlgebraicGeometry.SmallEtale.structureMap
            (associatedBigEtaleSite B) (chartScheme A)
            (chartFppfObject B S hS X A).left.property)).obj
        ((SheafOfModules.pushforward.{u} (DCAG.SheafOfModules.reindexBackSharp
            (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
            (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A))
            (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)))).obj
          ((SheafOfModules.pushforward.{u}
              (𝟙 (((SmallEtale.chartLocalizationEquivalence B S hS X.1
                      A).functor.sheafPushforwardContinuous RingCat.{u}
                    (SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
                    ((SmallEtale.topology B S hS X.1).over A)).obj
                  ((structureRingSheaf B S hS X).over A)))).obj (N.over A)))).val.obj (op V) =
      (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A V)).obj
        ((N.over A).val.obj (op (openChartOfComparisonOver B S hS X A V)))) :
    ((SheafOfModules.pushforward.{u} (_root_.AlgebraicGeometry.SmallEtale.structureMap
              (associatedBigEtaleSite B) (chartScheme A)
              (chartFppfObject B S hS X A).left.property)).map
          ((SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
              (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A))).ι.map
            (chartEtaleQcohHom B S hS X M N hM hN A α))).val.app (op V) ≫ eqToHom hN' =
      eqToHom hM' ≫
        (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A V)).map
          (α.val.app (op (openChartOfComparisonOver B S hS X A V))) :=
  DCAG.SheafOfModules.pushforward_id_two_map_val_app
    (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
      (chartScheme A) (chartFppfObject B S hS X A).left.property)
    (DCAG.SheafOfModules.reindexBackSharp
      (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
      (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A))
      (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)))
    (J₂ := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
    (C₃ := CategoryTheory.Over A)
    (J₃ := (SmallEtale.topology B S hS X.1).over A)
    (F₃ := (SmallEtale.chartLocalizationEquivalence B S hS X.1 A).functor)
    (R₃ := (structureRingSheaf B S hS X).over A)
    (inst₃ := isContinuous_chartLocalization_chartSpace B S hS X A)
    (f := α) (A := V)
    (k := (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A))).ι.map
      (chartEtaleQcohHom B S hS X M N hM hN A α))
    (hk := ι_map_chartEtaleQcohHom B S hS X M N hM hN A α)
    (P := openChartOfComparisonOver B S hS X A V) (hP := rfl)
    (g := chartSectionsRingHom B S hS X A V) (hg := rfl)
    (hM := hM') (hN := hN')

/-- The map `chartHomSectionsMap` is the component of `α` at the object of the slice that `V`
defines. -/
theorem chartHomSectionsMap_naturality (A : SmallEtale B S hS X.1)
    (α : M.over A ⟶ N.over A) (V : (chartScheme A).Opens) :
    chartHomSectionsMap B S hS X M N hM hN A α V ≫
        eqToHom (chartSectionsOver_obj_moduleCat B S hS X N hN A V) =
      eqToHom (chartSectionsOver_obj_moduleCat B S hS X M hM A V) ≫
        (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A V)).map
          (α.val.app (op (openChartOfComparisonOver B S hS X A V))) :=
  pushforward_chartEtaleQcohHom_naturality B S hS X M N hM hN A α V
    (chartSectionsOver_obj_moduleCat B S hS X M hM A V)
    (chartSectionsOver_obj_moduleCat B S hS X N hN A V)

/-- The left side of `chartHomSectionsMap_naturality` at a section. -/
private theorem chartHomSectionsMap_comp_eqToHom_apply (A : SmallEtale B S hS X.1)
    (α : M.over A ⟶ N.over A) (V : (chartScheme A).Opens)
    (y : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V)) :
    (chartHomSectionsMap B S hS X M N hM hN A α V ≫
        eqToHom (chartSectionsOver_obj_moduleCat B S hS X N hN A V)).hom y =
      (eqToHom (chartSectionsOver_obj_moduleCat B S hS X N hN A V)).hom
        ((chartHomSectionsMap B S hS X M N hM hN A α V).hom y) :=
  DCAG.ModuleCat.comp_hom_apply (chartHomSectionsMap B S hS X M N hM hN A α V)
    (eqToHom (chartSectionsOver_obj_moduleCat B S hS X N hN A V)) y

/-- The right side of `chartHomSectionsMap_naturality` at a section. -/
private theorem eqToHom_comp_restrictScalars_map_chartHom_apply (A : SmallEtale B S hS X.1)
    (α : M.over A ⟶ N.over A) (V : (chartScheme A).Opens)
    (y : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V)) :
    (eqToHom (chartSectionsOver_obj_moduleCat B S hS X M hM A V) ≫
        (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A V)).map
          (α.val.app (op (openChartOfComparisonOver B S hS X A V)))).hom y =
      (α.val.app (op (openChartOfComparisonOver B S hS X A V))).hom
        ((eqToHom (chartSectionsOver_obj_moduleCat B S hS X M hM A V)).hom y) :=
  DCAG.ModuleCat.eqToHom_comp_restrictScalars_map_hom_apply
    (chartSectionsRingHom B S hS X A V)
    (chartSectionsOver_obj_moduleCat B S hS X M hM A V)
    (α.val.app (op (openChartOfComparisonOver B S hS X A V))) y

/-- The formula of `chartHomSectionsMap_naturality` at a section. -/
private theorem chartHomSectionsMap_naturality_over_apply (A : SmallEtale B S hS X.1)
    (α : M.over A ⟶ N.over A) (V : (chartScheme A).Opens)
    (y : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V)) :
    (eqToHom (chartSectionsOver_obj_moduleCat B S hS X N hN A V)).hom
        ((chartHomSectionsMap B S hS X M N hM hN A α V).hom y) =
      (α.val.app (op (openChartOfComparisonOver B S hS X A V))).hom
        ((eqToHom (chartSectionsOver_obj_moduleCat B S hS X M hM A V)).hom y) :=
  (chartHomSectionsMap_comp_eqToHom_apply B S hS X M N hM hN A α V y).symm.trans
    ((DFunLike.congr_fun
        (congrArg ModuleCat.Hom.hom
          (chartHomSectionsMap_naturality B S hS X M N hM hN A α V)) y).trans
      (eqToHom_comp_restrictScalars_map_chartHom_apply B S hS X M N hM A α V y))

/-- The two identifications of the sections over `V` agree. -/
private theorem eqToHom_chartSectionsOver_apply (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens)
    (y : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V)) :
    (eqToHom (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X M hM A V)).hom y =
      (eqToHom (chartSectionsOver_obj_moduleCat B S hS X M hM A V)).hom y :=
  (DCAG.ModuleCat.eqToHom_hom_apply _ y).trans
    (DCAG.ModuleCat.eqToHom_hom_apply
      (chartSectionsOver_obj_moduleCat B S hS X M hM A V) y).symm

/-- The formula of `chartHomSectionsMap_naturality` at a section, for the identification with the
sections of `M` over the chart that `V` defines. -/
private theorem chartHomSectionsMap_naturality_apply (A : SmallEtale B S hS X.1)
    (α : M.over A ⟶ N.over A) (V : (chartScheme A).Opens)
    (y : ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
          (chartSchemeEtaleModule B S hS X M hM A)).val.obj (op V)) :
    (eqToHom (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X N hN A V)).hom
        ((chartHomSectionsMap B S hS X M N hM hN A α V).hom y) =
      (α.val.app (op (openChartOfComparisonOver B S hS X A V))).hom
        ((eqToHom (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X M hM A V)).hom
          y) :=
  ((eqToHom_chartSectionsOver_apply B S hS X N hN A V
          ((chartHomSectionsMap B S hS X M N hM hN A α V).hom y)).trans
      (chartHomSectionsMap_naturality_over_apply B S hS X M N hM hN A α V y)).trans
    (congrArg (α.val.app (op (openChartOfComparisonOver B S hS X A V))).hom
      (eqToHom_chartSectionsOver_apply B S hS X M hM A V y).symm)

/-- Let `α : M|_A ⟶ N|_A` be a morphism on the slice at a chart `A` and `V` an open subscheme of the
scheme of `A`. The component over `V` of the transport of `α` is the component of `α` at the object
of the slice that `V` defines. -/
theorem chartSectionsLinearEquiv_chartSchemeModuleHomEquiv_apply (A : SmallEtale B S hS X.1)
    (α : M.over A ⟶ N.over A) (V : (chartScheme A).Opens)
    (x : (chartSchemeModule B S hS X M hM A).val.obj (op V)) :
    chartSectionsLinearEquiv B S hS X N hN A V
        (((chartSchemeModuleIsoRestrictModule B S hS X N hN A).hom.val.app (op V)).hom
          (((chartSchemeModuleHomEquiv B S hS X M N hM hN A α).val.app (op V)).hom x)) =
      (α.val.app (op (openChartOfComparisonOver B S hS X A V))).hom
        (chartSectionsLinearEquiv B S hS X M hM A V
          (((chartSchemeModuleIsoRestrictModule B S hS X M hM A).hom.val.app (op V)).hom x)) :=
  (((chartSectionsLinearEquiv_apply B S hS X N hN A V _).trans
        (congrArg
          (eqToHom (restrictModule_chartSchemeEtaleModule_obj_moduleCat B S hS X N hN A V)).hom
          (chartSchemeModuleHomEquiv_naturality_apply B S hS X M N hM hN A α V x))).trans
      (chartHomSectionsMap_naturality_apply B S hS X M N hM hN A α V _)).trans
    (congrArg (α.val.app (op (openChartOfComparisonOver B S hS X A V))).hom
      (chartSectionsLinearEquiv_apply B S hS X M hM A V _).symm)

/-- Let `β` be a morphism between the restrictions of `M` and `N` to the scheme of a chart `A`. The
component of the corresponding morphism on the slice at the object that an open subscheme `V`
defines is the component of `β` over `V`. -/
theorem chartSectionsLinearEquiv_chartSchemeModuleHomEquiv_symm_apply
    (A : SmallEtale B S hS X.1)
    (β : chartSchemeModule B S hS X M hM A ⟶ chartSchemeModule B S hS X N hN A)
    (V : (chartScheme A).Opens)
    (x : (chartSchemeModule B S hS X M hM A).val.obj (op V)) :
    (((chartSchemeModuleHomEquiv B S hS X M N hM hN A).symm β).val.app
          (op (openChartOfComparisonOver B S hS X A V))).hom
        (chartSectionsLinearEquiv B S hS X M hM A V
          (((chartSchemeModuleIsoRestrictModule B S hS X M hM A).hom.val.app (op V)).hom x)) =
      chartSectionsLinearEquiv B S hS X N hN A V
        (((chartSchemeModuleIsoRestrictModule B S hS X N hN A).hom.val.app (op V)).hom
          ((β.val.app (op V)).hom x)) :=
  (chartSectionsLinearEquiv_chartSchemeModuleHomEquiv_apply B S hS X M N hM hN A
      ((chartSchemeModuleHomEquiv B S hS X M N hM hN A).symm β) V x).symm.trans
    (congrArg (fun k : chartSchemeModule B S hS X M hM A ⟶ chartSchemeModule B S hS X N hN A ↦
        chartSectionsLinearEquiv B S hS X N hN A V
          (((chartSchemeModuleIsoRestrictModule B S hS X N hN A).hom.val.app (op V)).hom
            ((k.val.app (op V)).hom x)))
      ((chartSchemeModuleHomEquiv B S hS X M N hM hN A).apply_symm_apply β))

end AlgebraicGeometry.Space
