/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeModuleFunctorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleSections

/-!
# Restriction of quasi-coherent modules to an étale chart as a functor

## Main definitions

* `AlgebraicGeometry.Space.chartSchemeRestrictionFunctor`: restriction of $𝒪_X$-modules to the small
  étale site of an étale chart.
* `AlgebraicGeometry.Space.chartSmallEtaleQcohFunctor`,
  `AlgebraicGeometry.Space.chartSchemeEtaleQcohFunctor`,
  `AlgebraicGeometry.Space.chartSchemeQcohFunctor`: restriction of quasi-coherent modules to the
  small étale site of the chart, to that of its scheme, and to the scheme itself.
* `AlgebraicGeometry.Space.chartSchemeModuleFunctor`,
  `AlgebraicGeometry.Space.chartSchemeEtaleModuleFunctor`: the last two with values in all modules.

## Main results

* `AlgebraicGeometry.Space.chartSchemeModuleIsoRestrictModule_naturality`: the isomorphism between
  the restriction to the scheme of the chart and the restriction, along the inclusion of the opens,
  of the module on the small étale site is natural.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace DCAG.CategoryTheory

open CategoryTheory

/-- Let `L ⊣ R` be an adjunction and let `L.map a ≫ cQ = cP ≫ d` for morphisms `a : P ⟶ Q`, `cP :
L.obj P ⟶ Y`, `cQ : L.obj Q ⟶ Y'` and `d : Y ⟶ Y'`. Then the square of `a`, `R.map d` and the
morphisms `P ⟶ R.obj Y` and `Q ⟶ R.obj Y'` adjoint to `cP` and `cQ` commutes. -/
theorem comp_unit_comp_map {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) {P Q : C} (a : P ⟶ Q) {Y Y' : D} (cP : L.obj P ⟶ Y) (cQ : L.obj Q ⟶ Y')
    (d : Y ⟶ Y') (h : L.map a ≫ cQ = cP ≫ d) :
    a ≫ (adj.unit.app Q ≫ R.map cQ) = (adj.unit.app P ≫ R.map cP) ≫ R.map d := by
  rw [← Category.assoc, ← adj.unit_naturality, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, h]

end DCAG.CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Restriction to the small étale site of a chart -/

/-- The restriction of $𝒪_X$-modules to the small étale site of an étale chart, as a functor. -/
noncomputable def chartSchemeRestrictionFunctor (V : SmallEtale B S hS X.1) :
    SheafOfModules.{u} (structureRingSheaf B S hS X) ⥤
      SheafOfModules.{u} (chartStructureRingSheaf B S hS X V) :=
  SheafOfModules.overFunctor (structureRingSheaf B S hS X) V ⋙
    @SheafOfModules.pushforward _ _ _ _
      (SmallEtale.topology B S hS (chartSpace B S hS X V).1)
      ((SmallEtale.topology B S hS X.1).over V)
      (SmallEtale.chartLocalizationEquivalence B S hS X.1 V).functor
      (chartStructureRingSheaf B S hS X V)
      ((structureRingSheaf B S hS X).over V)
      (isContinuous_chartLocalization_chartSpace B S hS X V)
      (𝟙 _)

/-- The restriction of quasi-coherent $𝒪_X$-modules to the small étale site of an étale chart, as a
functor to quasi-coherent modules. -/
noncomputable def chartSmallEtaleQcohFunctor (V : SmallEtale B S hS X.1) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (structureRingSheaf B S hS X)).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (chartStructureRingSheaf B S hS X V)).FullSubcategory :=
  ObjectProperty.lift _
    ((SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u} (structureRingSheaf B S hS X)).ι ⋙
      chartSchemeRestrictionFunctor B S hS X V)
    fun M ↦ isQuasicoherentOnSite_chartSmallEtaleRestriction B S hS X M.obj M.property V

/-! ### Restriction to the scheme of a chart -/

/-- The restriction of quasi-coherent $𝒪_X$-modules to the small étale site of the scheme of an
étale chart, as a functor to quasi-coherent modules. -/
noncomputable def chartSchemeEtaleQcohFunctor (A : SmallEtale B S hS X.1) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (structureRingSheaf B S hS X)).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (representedSchemeStructureSheaf B S hS
          ((SmallEtale.toOver B S hS X.1).obj A))).FullSubcategory :=
  chartSmallEtaleQcohFunctor B S hS X A ⋙
    (representedQuasicoherentEquivalence B S hS
      ((SmallEtale.toOver B S hS X.1).obj A)).inverse

/-- The restriction of quasi-coherent $𝒪_X$-modules to the scheme of an étale chart, as a functor to
quasi-coherent modules. -/
noncomputable def chartSchemeQcohFunctor (A : SmallEtale B S hS X.1) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (structureRingSheaf B S hS X)).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherent (chartScheme A).ringCatSheaf).FullSubcategory :=
  chartSmallEtaleQcohFunctor B S hS X A ⋙
    (representedQuasicoherentSchemeEquivalence B S hS
      ((SmallEtale.toOver B S hS X.1).obj A)).inverse

/-- The restriction of quasi-coherent $𝒪_X$-modules to the scheme of an étale chart, as a functor to
all modules. -/
noncomputable abbrev chartSchemeModuleFunctor (A : SmallEtale B S hS X.1) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (structureRingSheaf B S hS X)).FullSubcategory ⥤
      AlgebraicGeometry.Scheme.Modules (chartScheme A) :=
  chartSchemeQcohFunctor B S hS X A ⋙
    (SheafOfModules.isQuasicoherent (chartScheme A).ringCatSheaf).ι

/-- The restriction of quasi-coherent $𝒪_X$-modules to the small étale site of the scheme of an
étale chart, as a functor to all modules. -/
noncomputable abbrev chartSchemeEtaleModuleFunctor (A : SmallEtale B S hS X.1) :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        (structureRingSheaf B S hS X)).FullSubcategory ⥤
      SheafOfModules.{u} (_root_.AlgebraicGeometry.SmallEtale.structureSheaf
        (associatedBigEtaleSite B) (chartScheme A)
        ((SmallEtale.toOver B S hS X.1).obj A).left.property) :=
  chartSchemeEtaleQcohFunctor B S hS X A ⋙
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (representedSchemeStructureSheaf B S hS ((SmallEtale.toOver B S hS X.1).obj A))).ι

/-! ### Naturality -/

/-- The counit of the equivalence between the quasi-coherent modules on a scheme and on its small
étale site, at the restriction of a quasi-coherent $𝒪_X$-module, is natural in the module. -/
theorem counit_naturality_chartSchemeEtaleQcohFunctor (A : SmallEtale B S hS X.1)
    {M N : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (φ : M ⟶ N) :
    (_root_.AlgebraicGeometry.SmallEtale.associatedModuleEquivalence'
          (associatedBigEtaleSite B) (chartScheme A)
          ((SmallEtale.toOver B S hS X.1).obj A).left.property).functor.map
        ((chartSchemeQcohFunctor B S hS X A).map φ) ≫
      (_root_.AlgebraicGeometry.SmallEtale.associatedModuleEquivalence'
          (associatedBigEtaleSite B) (chartScheme A)
          ((SmallEtale.toOver B S hS X.1).obj A).left.property).counitIso.hom.app
        (chartSchemeEtaleQcoh B S hS X N.obj N.property A)
    = (_root_.AlgebraicGeometry.SmallEtale.associatedModuleEquivalence'
          (associatedBigEtaleSite B) (chartScheme A)
          ((SmallEtale.toOver B S hS X.1).obj A).left.property).counitIso.hom.app
        (chartSchemeEtaleQcoh B S hS X M.obj M.property A) ≫
      (chartSchemeEtaleQcohFunctor B S hS X A).map φ :=
  (_root_.AlgebraicGeometry.SmallEtale.associatedModuleEquivalence'
      (associatedBigEtaleSite B) (chartScheme A)
      ((SmallEtale.toOver B S hS X.1).obj A).left.property).counitIso.hom.naturality
    ((chartSchemeEtaleQcohFunctor B S hS X A).map φ)

/-- The isomorphism between the associated module of the restriction to the scheme of an étale chart
and the restriction to its small étale site is natural in the $𝒪_X$-module. -/
theorem associatedModuleChartSchemeModuleIso_naturality (A : SmallEtale B S hS X.1)
    {M N : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (φ : M ⟶ N) :
    (_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
          (chartScheme A) ((SmallEtale.toOver B S hS X.1).obj A).left.property).map
        ((chartSchemeModuleFunctor B S hS X A).map φ) ≫
      (associatedModuleChartSchemeModuleIso B S hS X N.obj N.property A).hom
    = (associatedModuleChartSchemeModuleIso B S hS X M.obj M.property A).hom ≫
      (chartSchemeEtaleModuleFunctor B S hS X A).map φ :=
  have h := congrArg (fun k ↦
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (representedSchemeStructureSheaf B S hS
        ((SmallEtale.toOver B S hS X.1).obj A))).ι.map k)
    (counit_naturality_chartSchemeEtaleQcohFunctor B S hS X A φ)
  (((SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (representedSchemeStructureSheaf B S hS
        ((SmallEtale.toOver B S hS X.1).obj A))).ι.map_comp _ _).symm.trans
    (h.trans ((SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (representedSchemeStructureSheaf B S hS
        ((SmallEtale.toOver B S hS X.1).obj A))).ι.map_comp _ _)))

/-- The isomorphism `AlgebraicGeometry.Space.chartSchemeModuleIsoRestrictModule` is natural in the
$𝒪_X$-module. -/
theorem chartSchemeModuleIsoRestrictModule_naturality (A : SmallEtale B S hS X.1)
    {M N : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (structureRingSheaf B S hS X)).FullSubcategory} (φ : M ⟶ N) :
    (chartSchemeModuleFunctor B S hS X A).map φ ≫
        (chartSchemeModuleIsoRestrictModule B S hS X N.obj N.property A).hom
      = (chartSchemeModuleIsoRestrictModule B S hS X M.obj M.property A).hom ≫
        (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
            (chartScheme A) ((SmallEtale.toOver B S hS X.1).obj A).left.property).map
          ((chartSchemeEtaleModuleFunctor B S hS X A).map φ) :=
  DCAG.CategoryTheory.comp_unit_comp_map
    (_root_.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction (associatedBigEtaleSite B)
      (chartScheme A) ((SmallEtale.toOver B S hS X.1).obj A).left.property)
    ((chartSchemeModuleFunctor B S hS X A).map φ)
    (associatedModuleChartSchemeModuleIso B S hS X M.obj M.property A).hom
    (associatedModuleChartSchemeModuleIso B S hS X N.obj N.property A).hom
    ((chartSchemeEtaleModuleFunctor B S hS X A).map φ)
    (associatedModuleChartSchemeModuleIso_naturality B S hS X A φ)

end AlgebraicGeometry.Space

end
