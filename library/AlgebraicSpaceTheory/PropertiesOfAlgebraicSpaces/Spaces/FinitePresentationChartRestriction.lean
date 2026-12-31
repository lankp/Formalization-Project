/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationChartRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FinitePresentationChartSections
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FlatLocusGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.FinitePresentation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import SchemeTheory.Descent.LocalProperties.CohenMacaulay
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MoreOnMorphisms.Fibres
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationFromAffine

/-!
# Finite presentation of the restriction of a module to a scheme chart

The restriction to an étale scheme chart of a quasi-coherent module of finite presentation on an
algebraic space is of finite presentation (Stacks 03DL (7), Stacks 01XZ).

## Main results

* `AlgebraicGeometry.Space.moduleFinitePresentation_sections_chartRestrictionSheaf`: its sections
  over an affine open of the chart are finitely presented.
* `AlgebraicGeometry.Space.isFinitePresentation_restrictToChart`: it is of finite presentation.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 05VR](https://stacks.math.columbia.edu/tag/05VR)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- Let `M` be a quasi-coherent module of finite presentation on `X` and `A` an étale scheme chart.
The sections of the restriction of `M` to `A` over an affine open `V` form a finitely presented
module over the functions on `V`. -/
theorem moduleFinitePresentation_sections_chartRestrictionSheaf
    (M : Modules.{u, u} B S hS X.1 X.2) (hqc : M.IsQuasicoherentOnSite)
    (hfp : SheafOfModules.IsFinitePresentationOnSite M)
    (A : SmallEtale B S hS X.1) (V : (chartScheme A).affineOpens) :
    Module.FinitePresentation Γ(chartScheme A, V.1)
      Γ(chartRestrictionSheaf B S hS X M A, V.1) := by
  let : Module (Γ(↑(V.1), ⊤) : Type u)
      (M.val.obj (Opposite.op ((chartOpens B S hS A).obj V.1)) : Type u) :=
    moduleChartSections B S hS X M ((chartOpens B S hS A).obj V.1)
  have : Module.FinitePresentation (Γ(↑(V.1), ⊤) : Type u)
      (M.val.obj (Opposite.op ((chartOpens B S hS A).obj V.1)) : Type u) :=
    module_finitePresentation_sections_of_isFinitePresentationOnSite M hqc hfp
      ((chartOpens B S hS A).obj V.1) V.2
  refine Module.FinitePresentation.of_ringEquiv _ _ V.1.topIso.commRingCatIsoToRingEquiv _ _
    ({ toFun := fun m ↦ ULift.up m
       invFun := fun y ↦ y.down
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl } :
      (M.val.obj (Opposite.op ((chartOpens B S hS A).obj V.1)) : Type u) ≃+
        (Γ(chartRestrictionSheaf B S hS X M A, V.1) : Type u))
    (fun r m ↦ congrArg ULift.up (congrArg (fun y ↦ y • m)
      (ConcreteCategory.congr_hom V.1.topIso.hom_inv_id r).symm)) ‹_›

/-- The restriction to an étale scheme chart of a quasi-coherent module of finite presentation is of
finite presentation. -/
theorem isFinitePresentation_restrictToChart (M : Modules.{u, u} B S hS X.1 X.2)
    (hqc : M.IsQuasicoherentOnSite) (hfp : SheafOfModules.IsFinitePresentationOnSite M)
    (A : SmallEtale B S hS X.1) :
    (restrictToChart B S hS X.2 M A).IsFinitePresentation := by
  have : (chartRestrictionSheaf B S hS X M A).IsQuasicoherent :=
    isQuasicoherent_chartRestrictionSheaf B S hS X M hqc A
  refine SheafOfModules.IsFinitePresentation.of_iso
    (DCAG.AlgebraicGeometry.FinitePresentationLocal.isFinitePresentation_of_affineCover
      (chartRestrictionSheaf B S hS X M A) (fun V : (chartScheme A).affineOpens ↦ V.1)
      (TopologicalSpace.IsOpenCover.mk (iSup_affineOpens_eq_top (chartScheme A)))
      (fun V ↦ V.2)
      (fun V ↦ moduleFinitePresentation_sections_chartRestrictionSheaf B S hS X M hqc hfp A V))
    (restrictToChartIsoChartRestrictionSheaf B S hS X M A).symm

end AlgebraicGeometry.Space
