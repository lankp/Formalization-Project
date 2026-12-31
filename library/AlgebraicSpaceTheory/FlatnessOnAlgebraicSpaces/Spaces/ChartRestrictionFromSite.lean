/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestrictionFromSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleTwoIsoAtlasReduction
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback

/-!
# Restriction of quasi-coherent modules of finite type to étale charts

The restriction of a quasi-coherent module on the small étale site of an algebraic space to a scheme
étale over the space is quasi-coherent; it is of finite type if the module is.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnCharts_of_isQuasicoherentOnSite`,
  `AlgebraicGeometry.Space.isFiniteTypeOnCharts_of_isFiniteTypeOnSite`: the statements above.
* `AlgebraicGeometry.Space.moduleFinite_sections_chartRestrictionSheaf`: the sections of the
  restriction over an affine open are a finite module if the module is of finite type.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 03DL
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- The restriction of a quasi-coherent module on an algebraic space to every étale chart is
quasi-coherent. -/
theorem isQuasicoherentOnCharts_of_isQuasicoherentOnSite (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) : IsQuasicoherentOnCharts B S hS X.2 M :=
  fun A ↦ isQuasicoherent_restrictToChart B S hS X M hM A

/-- Let `M` be a quasi-coherent module of finite type on an algebraic space `X`.  The sections of
the restriction of `M` to a scheme étale over `X` over an affine open `V` are a finite module over
the functions on `V`. -/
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
    (f := ({ toFun := fun m ↦ ULift.up m
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun r m ↦ congrArg ULift.up (congrArg (fun y ↦ y • m)
               (ConcreteCategory.congr_hom V.1.topIso.hom_inv_id r).symm) } :
      (M.val.obj (Opposite.op ((chartOpens B S hS A).obj V.1)) : Type u) →ₛₗ[(V.1.topIso.hom).hom]
        (Γ(chartRestrictionSheaf B S hS X M A, V.1) : Type u))) fun y ↦ ⟨y.down, rfl⟩

/-- The restriction of a quasi-coherent module of finite type on an algebraic space to an étale
chart is of finite type. -/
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

/-- The restriction of a quasi-coherent module of finite type on an algebraic space to every étale
chart is of finite type. -/
theorem isFiniteTypeOnCharts_of_isFiniteTypeOnSite (M : Modules.{u, u} B S hS X.1 X.2)
    (hqc : M.IsQuasicoherentOnSite) (hft : SheafOfModules.IsFiniteTypeOnSite M) :
    IsFiniteTypeOnCharts B S hS X.2 M :=
  fun A ↦ isFiniteType_restrictToChart B S hS X M hqc hft A

end AlgebraicGeometry.Space

end
