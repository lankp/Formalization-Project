/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestrictionReadingsFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadings
public import Preliminaries.ModulesOnSites.Presheaf.PushforwardIndexIso
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.Restriction

/-!
# The two restrictions of a module to an étale chart agree

## Main results

* `AlgebraicGeometry.Space.chartOpens_eq_openChartFunctor`: the two functors from the opens of an
  étale chart to the étale charts of $X$ are equal.
* `AlgebraicGeometry.Space.restrictToChartIsoRestrictToChartScheme`: the restrictions
  `AlgebraicGeometry.Space.restrictToChart` and `AlgebraicGeometry.Space.restrictToChartScheme` of
  an $𝒪_X$-module are isomorphic.

## References

* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
-/

@[expose] public section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- The étale charts of $X$ that `AlgebraicGeometry.Space.chartOpens` and
`AlgebraicGeometry.Space.openChart` give for an open of an étale chart are equal. -/
theorem chartOpens_obj_eq_openChart (U : SmallEtale B S hS X)
    (O : (etaleChartScheme B S hS U).Opens) :
    (chartOpens B S hS U).obj O = openChart B S hS X U O :=
  ObjectProperty.FullSubcategory.ext
    (congrArg (fun g ↦ CostructuredArrow.mk
        (yoneda.map (Over.homMk (V := (SmallEtale.toOver B S hS X).obj U)
          (U := Over.mk (g ≫ ((SmallEtale.toOver B S hS X).obj U).hom)) g (w := rfl)) ≫
            U.obj.hom))
      (homMk_opens_ι_eq_preimage B S hS ((SmallEtale.toOver B S hS X).obj U) O))

/-- The functor from the étale charts of $X$ to their schemes. -/
noncomputable abbrev chartSchemeForget : SmallEtale B S hS X ⥤ Scheme.{u} :=
  SmallEtale.toOver B S hS X ⋙ BigFppfOver.toScheme B S hS

/-- The functors `AlgebraicGeometry.Space.chartOpens` and `AlgebraicGeometry.Space.openChartFunctor`
agree on objects. -/
theorem chartOpens_obj_eq_openChartFunctor_obj (U : SmallEtale B S hS X)
    (O : (etaleChartScheme B S hS U).Opens) :
    (chartOpens B S hS U).obj O = (openChartFunctor B S hS X U).obj O :=
  chartOpens_obj_eq_openChart B S hS U O

/-- The functors `AlgebraicGeometry.Space.chartOpens` and `AlgebraicGeometry.Space.openChartFunctor`
are equal. -/
theorem chartOpens_eq_openChartFunctor (U : SmallEtale B S hS X) :
    chartOpens B S hS U = openChartFunctor B S hS X U :=
  CategoryTheory.Functor.ext (chartOpens_obj_eq_openChartFunctor_obj B S hS U) (fun O O' i ↦ by
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    apply Over.OverMorphism.ext
    apply B.inclusion.map_injective
    change (chartSchemeForget B S hS (X := X)).map ((chartOpens B S hS U).map i) =
      (chartSchemeForget B S hS (X := X)).map
        (eqToHom (chartOpens_obj_eq_openChartFunctor_obj B S hS U O) ≫
          (openChartFunctor B S hS X U).map i ≫
            eqToHom (chartOpens_obj_eq_openChartFunctor_obj B S hS U O').symm)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The changes of scalars of the two restrictions are compatible with the equality of the two
functors on opens. -/
theorem chartRestrictionRingHom_comp_whiskerRight (U : SmallEtale B S hS X) :
    chartRestrictionRingHom B S hS hX U ≫
        Functor.whiskerRight
          (NatIso.op (eqToIso (chartOpens_eq_openChartFunctor B S hS U))).inv
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O)).obj =
      chartSchemeRestrictionRingHom B S hS X U :=
  DCAG.PresheafOfModules.comp_whiskerRight_eqToIso_inv
    (chartOpens_eq_openChartFunctor B S hS U)
    (heq_of_eq (chartRestrictionRingHom_eq B S hS hX U))

/-- The restrictions `AlgebraicGeometry.Space.restrictToChart` and
`AlgebraicGeometry.Space.restrictToChartScheme` of an $𝒪_X$-module to an étale chart are isomorphic.
-/
noncomputable def restrictToChartIsoRestrictToChartScheme (G : Modules.{u, m} B S hS X hX)
    (U : SmallEtale B S hS X) :
    restrictToChart B S hS hX G U ≅ restrictToChartScheme B S hS X hX G U := by
  letI catSpaceModules : Category (PresheafOfModules.{max u m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O)).obj) :=
    inferInstance
  letI catChartModules : Category (PresheafOfModules.{max u m}
      (etaleChartScheme B S hS U).ringCatSheaf.obj) := inferInstance
  letI : HasSheafify (Opens.grothendieckTopology (etaleChartScheme B S hS U))
      AddCommGrpCat.{max u m} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, max u m} _ _
  letI : (Opens.grothendieckTopology (etaleChartScheme B S hS U)).WEqualsLocallyBijective
      AddCommGrpCat.{max u m} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, max u m} _
  exact (PresheafOfModules.sheafification.{max u m}
      (𝟙 (etaleChartScheme B S hS U).ringCatSheaf.obj)).mapIso
    (@Iso.app _ catSpaceModules _ catChartModules _ _
      (DCAG.PresheafOfModules.pushforwardIsoOfIndexIso.{max u m}
        (eqToIso (chartOpens_eq_openChartFunctor B S hS U))
        (chartRestrictionRingHom_comp_whiskerRight B S hS hX U))
      (SheafOfModules.uliftForPresentation.{u + 1, u, u, m, u} G).val)

end AlgebraicGeometry.Space

end
