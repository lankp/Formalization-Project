/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/InfinitesimalNeighbourhoodNullstellensatz.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelocalizeModules
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.WeilDivisor
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSectionApproximation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GenericTrivialization
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsRightExact
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageSectionsOverChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPushforwardAffine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealSheafSmulTop
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealZeroLocusNullstellensatz
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperRepresentableDirectImageCoherence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceIrreducible
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SpecGlobalFunctions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.AlgebraicGeometry.Spaces.Decent.ClosedPoints
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingGeneratorOpenSubspace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ZariskiMainTheoremGeneral
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDiagramCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleSectionsInjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ForkOfTypes
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.SectionsEpi
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.VanishingCriterion
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Infinitesimal neighbourhoods and the Nullstellensatz for closed subspaces

## Main definitions

* `AlgebraicGeometry.Space.infinitesimalNeighbourhood`: the closed subspace of the `n`-th power of
  the ideal sheaf of a closed subspace.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_idealPow`: the powers of a quasi-coherent ideal
  sheaf are quasi-coherent.
* `AlgebraicGeometry.Space.idealPow_obj_eq_pow_of_isAffine`: on affine étale charts their sections
  are the powers of the sections.
* `AlgebraicGeometry.Space.infinitesimalNeighbourhood_preimage_le`: the `n`-th neighbourhood of an
  inverse image lies in the inverse image of the `n`-th neighbourhood.
* `AlgebraicGeometry.Space.exists_le_infinitesimalNeighbourhood`: on a Noetherian algebraic space, a
  closed subspace whose points lie in `Y` is contained in an infinitesimal neighbourhood of `Y`.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 07UK](https://stacks.math.columbia.edu/tag/07UK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The `n`-th power of an ideal sheaf is its product with the unit module. -/
private theorem idealPowSubmodule_unit_eq (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (I : IdealSheaves B S hS F hF) (n : ℕ) :
    idealPowSubmodule I n (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O))) =
        DCAG.Sites.idealPow (O := (smallEtaleRingedSite B S hS F hF).O) I n :=
  DCAG.Sites.idealSmul_top_eq (O := (smallEtaleRingedSite B S hS F hF).O)
    (DCAG.Sites.idealPow (O := (smallEtaleRingedSite B S hS F hF).O) I n)

/-- The powers of a quasi-coherent ideal sheaf on an algebraic space are quasi-coherent. -/
theorem isQuasicoherentOnSite_idealPow (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (I : IdealSheaves B S hS F hF)
    (hI : I.toSheafOfModules.IsQuasicoherentOnSite) (n : ℕ) :
    (DCAG.Sites.idealPow (O := (smallEtaleRingedSite B S hS F hF).O) I
      n).toSheafOfModules.IsQuasicoherentOnSite := by
  have hunit : (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O))).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_of_isCartesianOnAffineCharts _ isCartesianOnAffineCharts_unit
  have h := isQuasicoherentOnSite_idealPowSubmodule B S hS F hF I _ hunit hI n
  rwa [← idealPowSubmodule_unit_eq B S hS F hF I n]

/-- Over an affine étale chart, the sections of the `n`-th power of a quasi-coherent ideal sheaf are
the `n`-th power of its sections. -/
theorem idealPow_obj_eq_pow_of_isAffine (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (I : IdealSheaves B S hS F hF)
    (hI : I.toSheafOfModules.IsQuasicoherentOnSite) (n : ℕ) {U : SmallEtale B S hS F}
    (hU : IsAffine (chartScheme U)) :
    chartSectionIdeal B S hS F hF
        (DCAG.Sites.idealPow (O := (smallEtaleRingedSite B S hS F hF).O) I n) U =
      chartSectionIdeal B S hS F hF I U ^ n := by
  have h := chartSubmodule_idealPowSubmodule_eq_of_isAffine B S hS F hF I _
    isCartesianOnAffineCharts_unit
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF I.toSheafOfModules hI) n hU
  rw [idealPowSubmodule_unit_eq] at h
  exact h.trans (Ideal.mul_top _)

/-- The `n`-th infinitesimal neighbourhood of a closed subspace: the closed subspace of the `n`-th
power of its ideal sheaf. -/
noncomputable def infinitesimalNeighbourhood (X : AlgebraicSpaces B S hS)
    (Y : ClosedSubspaces B S hS X.1) (n : ℕ) : ClosedSubspaces B S hS X.1 :=
  (exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B S hS X
    (DCAG.Sites.idealPow (O := (smallEtaleRingedSite B S hS X.1 X.2).O)
      (definingIdealSheaf B S hS X Y) n)
    (isQuasicoherentOnSite_idealPow B S hS X.1 X.2 _
      (isQuasicoherentOnSite_definingIdealSheaf B S hS X Y) n)).choose

/-- The ideal sheaf of the `n`-th infinitesimal neighbourhood is the `n`-th power of the ideal
sheaf. -/
theorem definingIdealSheaf_infinitesimalNeighbourhood (X : AlgebraicSpaces B S hS)
    (Y : ClosedSubspaces B S hS X.1) (n : ℕ) :
    definingIdealSheaf B S hS X (infinitesimalNeighbourhood B S hS X Y n) =
      DCAG.Sites.idealPow (O := (smallEtaleRingedSite B S hS X.1 X.2).O)
      (definingIdealSheaf B S hS X Y) n :=
  (exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B S hS X
    (DCAG.Sites.idealPow (O := (smallEtaleRingedSite B S hS X.1 X.2).O)
      (definingIdealSheaf B S hS X Y) n)
    (isQuasicoherentOnSite_idealPow B S hS X.1 X.2 _
      (isQuasicoherentOnSite_definingIdealSheaf B S hS X Y) n)).choose_spec

/-- The infinitesimal neighbourhoods increase with `n`. -/
theorem infinitesimalNeighbourhood_antitone (X : AlgebraicSpaces B S hS)
    (Y : ClosedSubspaces B S hS X.1) {m n : ℕ} (h : m ≤ n) :
    (infinitesimalNeighbourhood B S hS X Y m).1 ≤ (infinitesimalNeighbourhood B S hS X Y n).1 := by
  refine le_of_definingIdealSheaf_le B S hS X _ _ ?_
  rw [definingIdealSheaf_infinitesimalNeighbourhood, definingIdealSheaf_infinitesimalNeighbourhood]
  exact DCAG.Sites.idealPow_antitone (O := (smallEtaleRingedSite B S hS X.1 X.2).O)
    (definingIdealSheaf B S hS X Y) h

/-- Let `W` be an affine étale chart of `Y` over an affine étale chart `V` of `X`.  On `W`, the
ideal of the inverse image of the `n`-th neighbourhood of `T` is contained in the `n`-th power of
the ideal of the inverse image of `T`. -/
private theorem chartSectionIdeal_preimage_infinitesimalNeighbourhood_le
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (T : ClosedSubspaces B S hS X.1) (n : ℕ)
    {V : SmallEtale B S hS X.1} {W : SmallEtale B S hS Y.1} [IsAffine (chartScheme W)]
    [IsAffine (chartScheme V)] (q : W.1.left ⟶ V.1.left)
    (hq : yoneda.map q ≫ V.1.hom = W.1.hom ≫ f.hom) :
    chartSectionIdeal B S hS Y.1 Y.2 (definingIdealSheaf B S hS Y
        (preimageClosedSubspace f (infinitesimalNeighbourhood B S hS X T n))) W ≤
      chartSectionIdeal B S hS Y.1 Y.2 (definingIdealSheaf B S hS Y
        (preimageClosedSubspace f T)) W ^ n := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left) := ‹IsAffine (chartScheme V)›
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left) := ‹IsAffine (chartScheme W)›
  have h (T : ClosedSubspaces B S hS X.1) : chartSectionIdeal B S hS Y.1 Y.2
      (definingIdealSheaf B S hS Y (preimageClosedSubspace f T)) W =
        Ideal.map ((BigFppfOver.toScheme B S hS).map q).appTop.hom
          (chartSectionIdeal B S hS X.1 X.2 (definingIdealSheaf B S hS X T) V) :=
    definingIdealAt_preimage_eq_map B S hS f T V W q hq
  rw [h, h, definingIdealSheaf_infinitesimalNeighbourhood, idealPow_obj_eq_pow_of_isAffine B S hS
    X.1 X.2 _ (isQuasicoherentOnSite_definingIdealSheaf B S hS X T) n ‹IsAffine (chartScheme V)›]
  exact (Ideal.map_pow _ _ n).le

/-- For a morphism `f : Y ⟶ X` and a closed subspace `T` of `X`, the ideal sheaf of the inverse
image of the `n`-th infinitesimal neighbourhood of `T` is contained in the `n`-th power of the ideal
sheaf of the inverse image of `T`. -/
theorem definingIdealSheaf_preimage_infinitesimalNeighbourhood_le {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (T : ClosedSubspaces B S hS X.1) (n : ℕ) :
    definingIdealSheaf B S hS Y (preimageClosedSubspace f (infinitesimalNeighbourhood B S hS X T n))
      ≤ DCAG.Sites.idealPow (O := (smallEtaleRingedSite B S hS Y.1 Y.2).O)
        (definingIdealSheaf B S hS Y (preimageClosedSubspace f T)) n := by
  intro U x hx
  refine (DCAG.Sites.idealPow (O := (smallEtaleRingedSite B S hS Y.1 Y.2).O)
    (definingIdealSheaf B S hS Y (preimageClosedSubspace f T)) n).isSheaf x
    (mem_topology_of_hasAffineChartDiagram B S hS f U.unop _ ?_)
  rintro W a ⟨hW, V, q, hq, hV⟩
  have : IsAffine (chartScheme V) := hV
  have : IsAffine (chartScheme W) := hW
  exact DCAG.Sites.mem_idealPow_of_mem_pow (O := (smallEtaleRingedSite B S hS Y.1 Y.2).O)
    (definingIdealSheaf B S hS Y (preimageClosedSubspace f T)) n (X := op W)
    (chartSectionIdeal_preimage_infinitesimalNeighbourhood_le B S hS f T n q hq
      (chartIdeal_map_mem B S hS Y.1 Y.2 (definingIdealSheaf B S hS Y _) a hx))

/-- The `n`-th infinitesimal neighbourhood of an inverse image lies in the inverse image of the
`n`-th infinitesimal neighbourhood. -/
theorem infinitesimalNeighbourhood_preimage_le {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (T : ClosedSubspaces B S hS X.1) (n : ℕ) :
    (infinitesimalNeighbourhood B S hS Y (preimageClosedSubspace f T) n).1 ≤
      (preimageClosedSubspace f (infinitesimalNeighbourhood B S hS X T n)).1 := by
  refine le_of_definingIdealSheaf_le B S hS Y _ _ ?_
  rw [definingIdealSheaf_infinitesimalNeighbourhood]
  exact definingIdealSheaf_preimage_infinitesimalNeighbourhood_le B S hS f T n

/-- The Nullstellensatz for closed subspaces of a Noetherian algebraic space: if every point of `Z`
lies in `Y`, then `Z` is contained in an infinitesimal neighbourhood of `Y`. -/
theorem exists_le_infinitesimalNeighbourhood
    (X : AlgebraicSpaces B S hS) (hN : IsNoetherian B S hS X.1)
    (Z Y : ClosedSubspaces B S hS X.1)
    (h : subspacePointSet B S hS X.1 Z.1 ⊆ subspacePointSet B S hS X.1 Y.1) :
    ∃ n : ℕ, Z.1 ≤ (infinitesimalNeighbourhood B S hS X Y n).1 := by
  obtain ⟨n, hn⟩ := exists_idealPow_le_of_idealZeroLocus_subset B S hS X hN
    (definingIdealSheaf B S hS X Z) (definingIdealSheaf B S hS X Y)
    (isQuasicoherentOnSite_definingIdealSheaf B S hS X Z)
    (isQuasicoherentOnSite_definingIdealSheaf B S hS X Y)
    (by rwa [← range_pointsMap_ι_eq_idealZeroLocus, ← range_pointsMap_ι_eq_idealZeroLocus])
  refine ⟨n, le_of_definingIdealSheaf_le B S hS X _ _ ?_⟩
  rw [definingIdealSheaf_infinitesimalNeighbourhood]
  exact hn

/-- Let `p : W ⟶ X` be a morphism from a Noetherian algebraic space, let `T` be a closed subspace of
`X`, and let `Z` be a closed subspace of `W` whose points lie over `T`. Then `Z` is contained in the
inverse image of an infinitesimal neighbourhood of `T`. -/
theorem exists_le_preimage_infinitesimalNeighbourhood
    {X W : AlgebraicSpaces B S hS} (hN : IsNoetherian B S hS W.1) (p : W ⟶ X)
    (Z : ClosedSubspaces B S hS W.1) (T : ClosedSubspaces B S hS X.1)
    (h : subspacePointSet B S hS W.1 Z.1 ⊆
      subspacePointSet B S hS W.1 (preimageClosedSubspace p T).1) :
    ∃ n : ℕ, Z.1 ≤ (preimageClosedSubspace p (infinitesimalNeighbourhood B S hS X T n)).1 := by
  obtain ⟨n, hn⟩ := exists_le_infinitesimalNeighbourhood B S hS W hN Z _ h
  exact ⟨n, hn.trans (infinitesimalNeighbourhood_preimage_le B S hS p T n)⟩

end AlgebraicGeometry.Space

end
