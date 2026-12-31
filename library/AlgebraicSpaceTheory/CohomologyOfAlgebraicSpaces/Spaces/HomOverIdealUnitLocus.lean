/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HomOverIdealUnitLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSupportSeparation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerModule
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingGeneratorOpenSubspace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedGlobalSections
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.IdealZeroLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocallyCompactPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.MoreOnAlgebra.Fitting.Rank
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.LocalOnTarget.Unramified
public import SchemeTheory.Divisors.Groupoids.FittingIdealSheaf
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Sheaves of ideals over their unit locus

Let `ℐ` be a sheaf of ideals on an algebraic space.  Its unit locus is the complement of `V(ℐ)`.

## Main results

* `idealSheaf_obj_eq_top_of_range_subset_idealUnitLocus`: over a chart with image in the unit locus,
  `ℐ` is the unit ideal.
* `idealPowSubmodule_obj_eq_top_of_range_subset_idealUnitLocus`: over such a chart `ℐⁿ M = M`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 07UM, 07UQ
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Charts on which a sheaf of ideals is the whole structure sheaf -/

/-- The sieve on a chart `W` of the arrows whose source is a chart on which `ℐ` is the unit ideal.
-/
def unitIdealSieve (I : IdealSheaves B S hS X.1 X.2) (W : SmallEtale B S hS X.1) : Sieve W where
  arrows Y _ := I.obj (op Y) = ⊤
  downward_closed := fun {_ Z} {_} h g ↦
    SheafOfModules.Submodule.unit_obj_eq_top_of_map I (Y := op Z) g.op h

/-- If the image of the chart `W` lies in the unit locus of `ℐ`, then the charts on which `ℐ` is the
unit ideal cover `W`. -/
theorem unitIdealSieve_mem_topology (I : IdealSheaves B S hS X.1 X.2)
    (W : SmallEtale B S hS X.1)
    (hW : Set.range (pointsMap B S hS
        (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom) ⊆
      idealUnitLocus B S hS X I) :
    unitIdealSieve B S hS X I W ∈ SmallEtale.topology B S hS X.1 W := by
  classical
  have hex : ∀ w : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)),
      ∃ (V : SmallEtale B S hS X.1) (g : V ⟶ W), I.obj (op V) = ⊤ ∧
        w ∈ Set.range (pointsMap B S hS
          (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V))
          (yoneda.map ((SmallEtale.toOver B S hS X.1).map g))) := fun w ↦
    (mem_idealUnitLocus_iff_exists_over B S hS X I W w).1 (hW ⟨w, rfl⟩)
  choose V g hVtop hVsurj using hex
  have hpre : Presieve.ofArrows
      (fun w ↦ (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj (V w)))
      (fun w ↦ (BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS X.1).map (g w))) ∈
      Scheme.etalePrecoverage.coverings
        ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W)) := by
    refine _root_.AlgebraicGeometry.ofArrows_mem_etalePrecoverage_iff.2
      ⟨fun x ↦ ?_, fun w ↦ etale_toScheme_toOver_map B S hS X.1 (g w)⟩
    obtain ⟨w, hw⟩ := surjective_pointsToScheme B S hS
      ((SmallEtale.toOver B S hS X.1).obj W) x
    obtain ⟨p, hp⟩ := hVsurj w
    refine ⟨w, pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj (V w)) p, ?_⟩
    rw [← pointsToScheme_pointsMap_yoneda, hp, hw]
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_
    (SmallEtale.ofArrows_mem_topology B S hS X.1 V g hpre)
  rintro Z k ⟨C, t, p, ⟨w⟩, -⟩
  exact SheafOfModules.Submodule.unit_obj_eq_top_of_map I t.op (hVtop w)

/-- A sheaf of ideals is the unit ideal over a chart whose image lies in its unit locus. -/
theorem idealSheaf_obj_eq_top_of_range_subset_idealUnitLocus
    (I : IdealSheaves B S hS X.1 X.2) (W : SmallEtale B S hS X.1)
    (hW : Set.range (pointsMap B S hS
        (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom) ⊆
      idealUnitLocus B S hS X I) :
    I.obj (op W) = ⊤ := by
  refine eq_top_iff.2 fun z _ ↦ I.isSheaf z ?_
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_
    (unitIdealSieve_mem_topology B S hS X I W hW)
  intro Y k hk
  have hk' : I.obj (op Y) = ⊤ := hk
  change _ ∈ I.obj (op Y)
  rw [hk']
  exact Submodule.mem_top

/-- `ℐ(W)ⁿ · M(W)` is contained in the sections of `ℐⁿ M` over `W`. -/
private theorem pow_ringSectionIdeal_smul_top_le
    (I : IdealSheaves B S hS X.1 X.2) (n : ℕ) (M : Modules.{u, m} B S hS X.1 X.2)
    (W : (smallEtaleRingedSite B S hS X.1 X.2).Cᵒᵖ) :
    DCAG.Sites.ringSectionIdeal I W ^ n • (⊤ : Submodule _ (M.val.obj W)) ≤
      (idealPowSubmodule I n M).obj W := by
  have h := DCAG.Sites.pow_smul_le_idealPowSmul I n (⊤ : M.Submodule) W
  rwa [show ((⊤ : M.Submodule).obj W) = (⊤ : Submodule _ (M.val.obj W)) from
    SetLike.ext fun z ↦ ⟨fun _ ↦ Submodule.mem_top,
      fun _ ↦ DCAG.SheafOfModules.mem_top_obj z⟩] at h

/-- Over a chart whose image lies in the unit locus of `ℐ`, `ℐⁿ M` is all of `M`. -/
theorem idealPowSubmodule_obj_eq_top_of_range_subset_idealUnitLocus
    (I : IdealSheaves B S hS X.1 X.2) (n : ℕ) (M : Modules.{u, m} B S hS X.1 X.2)
    (W : SmallEtale B S hS X.1)
    (hW : Set.range (pointsMap B S hS
        (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom) ⊆
      idealUnitLocus B S hS X I) :
    (idealPowSubmodule I n M).obj (op W) = ⊤ := by
  have h1 : DCAG.Sites.ringSectionIdeal I (op W) = ⊤ :=
    idealSheaf_obj_eq_top_of_range_subset_idealUnitLocus B S hS X I W hW
  have h2 := pow_ringSectionIdeal_smul_top_le B S hS X I n M (op W)
  rw [h1, Ideal.top_pow, Submodule.top_smul] at h2
  exact eq_top_iff.2 h2

end AlgebraicGeometry.Space

end
