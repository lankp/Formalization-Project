/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/IntegralClosedImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.GenericPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RationalMaps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Groupoids.More.FinitePart.Smallness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationCancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Chow.IntegralClosedSubspaceMaps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import Preliminaries.CommutativeAlgebra.Noetherian.Spec
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.Schemes.FactorizationCriterion

/-!
# The closed image of an integral closed subspace

Let `f : X ⟶ Y` be a morphism of algebraic spaces, where `Y` is decent, and `Z` an integral closed
subspace of `X`.  A morphism over `f` from `Z` to the integral closed subspace of `Y` on the closure
of the image of `Z` is dominant.  If `f` is proper, a morphism over `f` from `Z` to an integral
closed subspace of `Y` is proper.

## Main results

* `AlgebraicGeometry.Space.IntegralClosedSubspace.isDominant_of_comp_ι_eq_closureImage`: the
  morphism to the closure of the image is dominant.
* `AlgebraicGeometry.Space.IntegralClosedSubspace.isProper_of_comp_ι_eq`: the morphism is proper if
  `f` is.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 04CH, 04NX, 04XY, 04XZ, 0EEG
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The points of an integral closed subspace `Z` followed by `f` are the images under `f` of the
points of `Z`. -/
theorem IntegralClosedSubspace.range_pointsMap_ι_comp (f : X ⟶ Y)
    (Z : IntegralClosedSubspace B S hS X) :
    Set.range (pointsMap B S hS Z.subspace.toFunctor (Z.subspace.ι ≫ f)) =
      pointsMap B S hS X f '' subspacePointSet B S hS X Z.subspace := by
  rw [pointsMap_comp, Set.range_comp]

/-- The inclusion of `W` maps the image of a morphism `g : Z ⟶ W` over `f` to the image of the
points of `Z` under `f`. -/
private theorem image_pointsMap_ι_range_pointsMap (f : X ⟶ Y)
    (Z : IntegralClosedSubspace B S hS X) (W : IntegralClosedSubspace B S hS Y)
    (g : Z.subspace.toFunctor ⟶ W.subspace.toFunctor)
    (hg : g ≫ W.subspace.ι = Z.subspace.ι ≫ f) :
    pointsMap B S hS W.subspace.toFunctor W.subspace.ι ''
      Set.range (pointsMap B S hS Z.subspace.toFunctor g) =
      pointsMap B S hS X f '' subspacePointSet B S hS X Z.subspace := by
  rw [← Set.range_comp, ← pointsMap_comp, hg,
    IntegralClosedSubspace.range_pointsMap_ι_comp B S hS f Z]

/-- **Stacks 0EEG, dominance.** Let `f : X ⟶ Y` be a morphism to a decent algebraic space and `Z` an
integral closed subspace of `X`.  A morphism over `f` from `Z` to the integral closed subspace of
`Y` on the closure of the image of `Z` is dominant. -/
theorem IntegralClosedSubspace.isDominant_of_comp_ι_eq_closureImage
    (hY : IsAlgebraicSpace B S hS Y) (hYdec : IsDecentSpace B S hS Y) (f : X ⟶ Y)
    (Z : IntegralClosedSubspace B S hS X)
    (g : Z.subspace.toFunctor ⟶
      (IntegralClosedSubspace.closureImage B S hS hY hYdec f Z).subspace.toFunctor)
    (hg : g ≫ (IntegralClosedSubspace.closureImage B S hS hY hYdec f Z).subspace.ι =
      Z.subspace.ι ≫ f) :
    IsDominant B S hS g := by
  have hemb := (IntegralClosedSubspace.closureImage B S hS hY hYdec f Z).isClosedEmbedding_pointsMap
    B S hS hY
  have hdense : closure (Set.range (pointsMap B S hS Z.subspace.toFunctor g)) = Set.univ := by
    refine hemb.injective.image_injective ?_
    rw [← hemb.closure_image_eq,
      image_pointsMap_ι_range_pointsMap B S hS f Z _ g hg, Set.image_univ]
    exact (IntegralClosedSubspace.subspacePointSet_closureImage B S hS hY hYdec f Z).symm
  exact dense_iff_closure_eq.mpr hdense

/-- The restriction of a proper morphism to an integral closed subspace is proper. -/
private theorem isProper_ι_comp (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsProper B S hS f)
    (Z : IntegralClosedSubspace B S hS X) : IsProper B S hS (Z.subspace.ι ≫ f) :=
  isProper_comp B S hS Z.isClosedSubspace.1 hX hY Z.subspace.ι f
    (isProper_of_isClosedImmersion B S hS Z.isClosedSubspace.1 hX Z.subspace.ι
      Z.isClosedSubspace.2) hf

/-- **Stacks 0EEG, properness.** If `f : X ⟶ Y` is proper, a morphism over `f` from an integral
closed subspace of `X` to an integral closed subspace of `Y` is proper. -/
theorem IntegralClosedSubspace.isProper_of_comp_ι_eq (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsProper B S hS f)
    (Z : IntegralClosedSubspace B S hS X) (W : IntegralClosedSubspace B S hS Y)
    (g : Z.subspace.toFunctor ⟶ W.subspace.toFunctor)
    (hg : g ≫ W.subspace.ι = Z.subspace.ι ≫ f) :
    IsProper B S hS g := by
  refine isProper_of_comp_of_isSeparated B S hS Z.isClosedSubspace.1 W.isClosedSubspace.1 hY g
    W.subspace.ι ?_
    (isSeparated_of_isClosedImmersion B S hS W.subspace.ι W.isClosedSubspace.2)
  rw [hg]
  exact isProper_ι_comp B S hS hX hY f hf Z

end AlgebraicGeometry.Space

end
