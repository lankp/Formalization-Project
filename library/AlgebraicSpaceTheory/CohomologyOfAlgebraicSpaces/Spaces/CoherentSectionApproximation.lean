/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentSectionApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentFiniteProduct
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubquotientNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRepresentability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpacePresentedSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompCoherence
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.Cocycle

/-!
# Coherence is local on a surjective chart

## References

* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Finiteness on a covering -/

section ChartCovers

variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- A module that is cartesian on affine charts is of finite type if its sections over the members
of a covering by affine charts are finite modules. -/
theorem isFiniteType_of_coversTop_of_moduleFinite (M : Modules.{u, m} B S hS F hF)
    (hMcart : IsCartesianOnAffineCharts M) {ι : Type (u + 1)} (A : ι → SmallEtale B S hS F)
    (hA : (smallEtaleRingedSite B S hS F hF).J.CoversTop A)
    (haff : ∀ i, IsAffine (chartScheme (A i)))
    (hfin : ∀ i, Module.Finite (chartRing B S hS F hF (A i)) (M.val.obj (op (A i)))) :
    PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS F hF).J M.val := by
  classical
  refine ⟨ι, A, hA, fun i ↦ ?_⟩
  obtain ⟨n, s, hs⟩ := (hfin i).exists_fin
  refine ⟨n, s, fun W ρ t ↦ ?_⟩
  obtain ⟨I, V', ι', hV'aff, hcov, -⟩ := SmallEtale.exists_affine_etale_ofArrows B S hS F W
  refine ⟨Sieve.ofArrows V' ι', hcov, fun Zc g hg ↦ ?_⟩
  obtain ⟨j, α, rfl⟩ := Sieve.ofArrows.exists hg
  have hspan := span_range_chartRestrict_generators_eq_top B S hS F hF hMcart (haff i)
    (hV'aff j) (ι' j ≫ ρ) hs
  have hmem : chartRestrictLinear M (ι' j) t ∈
      Submodule.span (chartRing B S hS F hF (V' j))
        (Set.range fun i ↦ chartRestrictLinear M (ι' j ≫ ρ) (s i)) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
  refine ⟨fun i ↦ chartRestrict (hF := hF) α (d i), ?_⟩
  have hstep : ∀ i, chartRestrict (hF := hF) α (d i) •
      chartRestrictLinear M ((α ≫ ι' j) ≫ ρ) (s i) =
      chartRestrictLinear M α (d i • chartRestrictLinear M (ι' j ≫ ρ) (s i)) := by
    intro i
    have h1 : chartRestrictLinear M ((α ≫ ι' j) ≫ ρ) (s i) =
        chartRestrictLinear M α (chartRestrictLinear M (ι' j ≫ ρ) (s i)) :=
      (congrArg (fun ψ ↦ chartRestrictLinear M ψ (s i)) (Category.assoc _ _ _)).trans
        (chartRestrictLinear_comp M (ι' j ≫ ρ) α (s i))
    rw [h1]
    exact (chartRestrictLinear_smul M α (d i) _).symm
  calc ∑ i, chartRestrict (hF := hF) α (d i) •
        chartRestrictLinear M ((α ≫ ι' j) ≫ ρ) (s i)
      = ∑ i, chartRestrictLinear M α (d i • chartRestrictLinear M (ι' j ≫ ρ) (s i)) :=
        Finset.sum_congr rfl fun i _ ↦ hstep i
    _ = chartRestrictLinear M α (∑ i, d i • chartRestrictLinear M (ι' j ≫ ρ) (s i)) :=
        (map_sum (chartRestrictLinear M α) _ _).symm
    _ = chartRestrictLinear M α (chartRestrictLinear M (ι' j) t) := congrArg _ hd
    _ = chartRestrictLinear M (α ≫ ι' j) t := (chartRestrictLinear_comp M (ι' j) α t).symm

end ChartCovers

/-! ### Coherence on a surjective chart -/

/-- If the chart `U ⟶ X` is surjective, then the affine charts of `U` cover `X`. -/
theorem coversTop_postcomp_affineCharts (U : SmallEtale B S hS X.1)
    (hsurj : IsSurjective B S hS U.1.hom) :
    (SmallEtale.topology B S hS X.1).CoversTop
      (fun A : {A : SmallEtale B S hS (chartSpace B S hS X U).1 // IsAffine (chartScheme A)} ↦
        (smallEtalePostcomp B S hS (chartToSpace B S hS X U)
          (isEtale_chartToSpace B S hS X U)).obj A.1) := by
  intro W
  refine (SmallEtale.topology B S hS X.1).transitive
    (SmallEtale.coversTop_of_isSurjective B S hS X.1 X.2 U hsurj W) _ ?_
  rintro Z g ⟨_, ⟨a⟩⟩
  set E := SmallEtale.chartLocalizationEquivalence B S hS X.1 U
  set T := E.inverse.obj (Over.mk a)
  let e : (smallEtalePostcomp B S hS (chartToSpace B S hS X U)
      (isEtale_chartToSpace B S hS X U)).obj T ≅ Z :=
    (Over.forget U).mapIso (E.counitIso.app (Over.mk a))
  obtain ⟨I, Yj, aj, haff, -, hpre⟩ :=
    SmallEtale.exists_affine_etale_ofArrows B S hS (chartSpace B S hS X U).1 T
  have hcov : Sieve.ofArrows (fun j ↦ (smallEtalePostcomp B S hS (chartToSpace B S hS X U)
      (isEtale_chartToSpace B S hS X U)).obj (Yj j))
      (fun j ↦ (smallEtalePostcomp B S hS (chartToSpace B S hS X U)
        (isEtale_chartToSpace B S hS X U)).map (aj j)) ∈
      SmallEtale.topology B S hS X.1 _ :=
    SmallEtale.ofArrows_mem_topology B S hS X.1 _ _ hpre
  have hle : Sieve.ofArrows (fun j ↦ (smallEtalePostcomp B S hS (chartToSpace B S hS X U)
      (isEtale_chartToSpace B S hS X U)).obj (Yj j))
      (fun j ↦ (smallEtalePostcomp B S hS (chartToSpace B S hS X U)
        (isEtale_chartToSpace B S hS X U)).map (aj j)) ≤
      (Sieve.ofObjects (fun A : {A : SmallEtale B S hS (chartSpace B S hS X U).1 //
        IsAffine (chartScheme A)} ↦ (smallEtalePostcomp B S hS (chartToSpace B S hS X U)
          (isEtale_chartToSpace B S hS X U)).obj A.1) W).pullback (e.hom ≫ g) := by
    intro Z' h hh
    obtain ⟨j, k, rfl⟩ := Sieve.ofArrows.exists hh
    exact ⟨⟨Yj j, haff j⟩, ⟨k⟩⟩
  have := (SmallEtale.topology B S hS X.1).pullback_stable e.inv
    ((SmallEtale.topology B S hS X.1).superset_covering hle hcov)
  rwa [← Sieve.pullback_comp, Iso.inv_hom_id_assoc] at this

/-- On a locally Noetherian algebraic space, a quasi-coherent module is coherent if its restriction
to some surjective chart is. -/
theorem isCoherent_of_isCoherent_etaleModulePullback_chartToSpace
    [Fact (HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (U : SmallEtale B S hS X.1) (hsurj : IsSurjective B S hS U.1.hom)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    (h : IsCoherent B S hS (chartSpace B S hS X U).1 (chartSpace B S hS X U).2
      ((etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X U)
        (isEtale_chartToSpace B S hS X U)).obj M)) :
    IsCoherent B S hS X.1 X.2 M :=
  (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS X.1 X.2 M).2
    ⟨hM, isFiniteType_of_coversTop_of_moduleFinite B S hS X.1 X.2 M
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 M hM) _
      (coversTop_postcomp_affineCharts B S hS X U hsurj) (fun A ↦ A.2)
      (fun A ↦ moduleFinite_sections_of_isCoherent B S hS _ _ _ h A.2)⟩

end AlgebraicGeometry.Space
