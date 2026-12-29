/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestrictionFromSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeChartSections
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatFiniteTypeModuleLocus
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import Mathlib.Topology.JacobsonSpace
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleTwoIsoAtlasReduction
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic

/-!
# The chartwise readings of quasi-coherence and of finite type, from the readings on the site

A module on an algebraic space which is quasi-coherent, respectively quasi-coherent of finite
type, on the small étale site (`SheafOfModules.IsQuasicoherentOnSite`,
`SheafOfModules.IsFiniteTypeOnSite`) is quasi-coherent, respectively of finite type, on charts
(`AlgebraicGeometry.Space.IsQuasicoherentOnCharts`,
`AlgebraicGeometry.Space.IsFiniteTypeOnCharts`): its restriction
`AlgebraicGeometry.Space.restrictToChart` to every étale scheme chart is so. For such a module,
the relative flat locus of a morphism locally of finite presentation is open.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnCharts_of_isQuasicoherentOnSite`: a module
  quasi-coherent on the small étale site is quasi-coherent on charts.
* `AlgebraicGeometry.Space.moduleFinite_sections_chartRestrictionSheaf`: the sections of the
  chart restriction of a quasi-coherent module of finite type over an affine Zariski open of the
  chart's scheme form a finite module over the functions on that open.
* `AlgebraicGeometry.Space.isFiniteType_restrictToChart` and
  `AlgebraicGeometry.Space.isFiniteTypeOnCharts_of_isFiniteTypeOnSite`: a quasi-coherent module
  of finite type on the small étale site is of finite type on charts.
* `AlgebraicGeometry.Space.isOpen_flatLocus_of_isSurjectiveChart` and
  `AlgebraicGeometry.Space.isOpenSubspace_flatLocusOpenSubspace_of_isSurjectiveChart`: the same
  two, with the local finiteness of the weakly associated points of the target read on one
  surjective étale scheme chart.  This is Stacks 0DLR at its erratum: with condition (3) read on
  the point space `|Y|` the statement is false
  (`DCAG.Examples.NonOpenFlatLocusWeaklyAssociated.exists_not_isOpen_flatLocus`).

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 0DLR](https://stacks.math.columbia.edu/tag/0DLR)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- A module quasi-coherent on the small étale site is quasi-coherent on charts. -/
theorem isQuasicoherentOnCharts_of_isQuasicoherentOnSite (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) : IsQuasicoherentOnCharts B S hS X.2 M :=
  fun A => isQuasicoherent_restrictToChart B S hS X M hM A

/-- For a quasi-coherent module of finite type on the small étale site, the sections of its chart
restriction over an affine Zariski open of the chart's scheme form a finite module over the
functions on that open. -/
theorem moduleFinite_sections_chartRestrictionSheaf (M : Modules.{u, u} B S hS X.1 X.2)
    (hqc : M.IsQuasicoherentOnSite) (hft : SheafOfModules.IsFiniteTypeOnSite M)
    (A : SmallEtale B S hS X.1) (V : (chartScheme A).affineOpens) :
    Module.Finite Γ(chartScheme A, V.1) Γ(chartRestrictionSheaf B S hS X M A, V.1) := by
  let : Module (Γ(↑(V.1), ⊤) : Type u)
      (M.val.obj (Opposite.op ((chartOpens B S hS A).obj V.1)) : Type u) :=
    moduleChartSections B S hS X M ((chartOpens B S hS A).obj V.1)
  have : Module.Finite (Γ(↑(V.1), ⊤) : Type u)
      (M.val.obj (Opposite.op ((chartOpens B S hS A).obj V.1)) : Type u) :=
    module_finite_sections_of_isFiniteTypeOnSite M hqc hft
      ((chartOpens B S hS A).obj V.1) V.2
  exact Module.Finite.of_surjective
    (f := ({ toFun := fun m => ULift.up m
             map_add' := fun _ _ => rfl
             map_smul' := fun r m => congrArg ULift.up (congrArg (fun y => y • m)
               (ConcreteCategory.congr_hom V.1.topIso.hom_inv_id r).symm) } :
      (M.val.obj (Opposite.op ((chartOpens B S hS A).obj V.1)) : Type u) →ₛₗ[(V.1.topIso.hom).hom]
        (Γ(chartRestrictionSheaf B S hS X M A, V.1) : Type u))) fun y ↦ ⟨y.down, rfl⟩

/-- The restriction to an étale scheme chart of a quasi-coherent module of finite type on the small
étale site is of finite type on the chart's scheme. -/
theorem isFiniteType_restrictToChart (M : Modules.{u, u} B S hS X.1 X.2)
    (hqc : M.IsQuasicoherentOnSite) (hft : SheafOfModules.IsFiniteTypeOnSite M)
    (A : SmallEtale B S hS X.1) :
    (restrictToChart B S hS X.2 M A).IsFiniteType := by
  have : (chartRestrictionSheaf B S hS X M A).IsQuasicoherent :=
    isQuasicoherent_chartRestrictionSheaf B S hS X M hqc A
  have : (chartRestrictionSheaf B S hS X M A).IsFiniteType :=
    DCAG.AlgebraicGeometry.TopDegreeFiniteType.isFiniteType_of_forall_moduleFinite_sections
      (chartRestrictionSheaf B S hS X M A)
      (moduleFinite_sections_chartRestrictionSheaf B S hS X M hqc hft A)
  exact DCAG.SheafOfModules.isFiniteType_of_iso
    (restrictToChartIsoChartRestrictionSheaf B S hS X M A).symm

/-- A quasi-coherent module of finite type on the small étale site is of finite type on charts. -/
theorem isFiniteTypeOnCharts_of_isFiniteTypeOnSite (M : Modules.{u, u} B S hS X.1 X.2)
    (hqc : M.IsQuasicoherentOnSite) (hft : SheafOfModules.IsFiniteTypeOnSite M) :
    IsFiniteTypeOnCharts B S hS X.2 M :=
  fun A => isFiniteType_restrictToChart B S hS X M hqc hft A

end AlgebraicGeometry.Space

end
