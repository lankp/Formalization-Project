/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CurvesH01Inputs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Quot.CurvesH01
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpGlobalFunctions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallEtaleRelocalize
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FlatDimensionStagePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationInUniversalProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.PointsOfFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FormalAlgebraization
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import Preliminaries.Topology.Noetherian.Image
public import Preliminaries.Topology.Noetherian.QuasiCompactLocally
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedAffineBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubset
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedFactorThroughClosedSubspace
public import Mathlib.AlgebraicGeometry.AffineSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteRepresentability
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.BigEtaleStructureSheaf
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Devissage
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Preliminaries.SitesAndSheaves.GlobalSections
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Surjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.PhCoveringProperSurjective
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.PurelyInseparable.AdjoinPthRoots
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnected
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPoints
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.SetTheory.Cardinal.ENat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.EtaleSiteOfFppfSite
public import SchemeTheory.Varieties.Geometrically.Reduced
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.IsPerfectClosure
public import SchemeTheory.Varieties.Geometrically.ReducedBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre

/-!
# The cohomological inputs of Stacks 0E6I

`AlgebraicGeometry.curvesH01_isOpenSubstack_and_factors_iff_and_over_field_iff_of` proves Stacks
0E6I from two inputs in curve-family form. This file proves the bridges from those inputs to the
shapes in which Stacks 0E6B, part (a), and Stacks 0E0R are stated for algebraic spaces, and states
Stacks 0E6I with those two statements as its only hypotheses.

## Implementation notes

The hypothesis `hstruct` is the statement of Stacks 0E6B, part (a), for algebraic spaces over
`Spec(ℤ)` verbatim: its hypothesis reads `k = H⁰(X_k, 𝒪)` on the fibre
`AlgebraicGeometry.Space.fibreOverFieldValuedPoint` formed over `Spec k`, and its conclusion is
the invertibility of `𝒪_Y ⟶ f_*𝒪_X` after every base change. The hypothesis `hbetti` is Stacks
0E0R, parts (1) and (2), for `i = 0` and `𝓕 = 𝒪_X`, with `H⁰(X_k, 𝒪)` read as the global
functions of the fibre product: `dim_k H⁰(X_k, 𝒪)` at every field-valued point `Spec k ⟶ U` is
the value at its image point of one upper semicontinuous function on `U`. Neither carries a
`stacks` attribute here; no declaration of this file is registered.

The comparison of the fibre formed over `Spec k` with the fibre product is through
`AlgebraicGeometry.OverShriek.fibreOfSection`: it is the fibre product of the restrictions to the
site of `Spec k` (`AlgebraicGeometry.Space.isPullback_fibreOfSection`), its relocalization to the
site of the base is `X ×_Y Spec k`
(`AlgebraicGeometry.OverShriek.isPullback_relocalizeFibreOfSectionMap`), and relocalizing does
not change global functions (`AlgebraicGeometry.Space.globalFunctionsRelocalizeEquiv`).

`dim H⁰` is the `ℕ∞`-valued `Cardinal.toENat` of the rank, so no finiteness of `H⁰` is needed to
pass from `dim H⁰ ≤ 1` and a nonempty fibre to `k = H⁰`.

## References

* [Stacks Project, Tag 0E6I](https://stacks.math.columbia.edu/tag/0E6I)
* [Stacks Project, Tag 0E6B](https://stacks.math.columbia.edu/tag/0E6B)
* [Stacks Project, Tag 0E0R](https://stacks.math.columbia.edu/tag/0E0R)
* [Stacks Project, Tag 0E0E](https://stacks.math.columbia.edu/tag/0E0E)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Global functions across an invertible structure map -/

/-- Over the algebraic space of a scheme `U₀`, pullback of global functions along `f` is the
comparison `AlgebraicGeometry.Space.terminalChartPullback` at the identity chart of `U₀`, read
through `Γ(U₀, 𝒪) = H⁰(U₀, 𝒪)`. -/
theorem globalFunctionsMap_eq_terminalChartPullback {Z : AlgebraicSpaces B S hS}
    (U₀ : BigFppfOver B S hS) (f : Z ⟶ (schemeSpaceFunctor B S hS).obj U₀)
    (hV : IsIso ((comparisonFunctor B S hS ((schemeSpaceFunctor B S hS).obj U₀)).obj
      (idEtaleChart B S hS U₀)).1.hom)
    (s : globalFunctions' B S hS (yoneda.obj U₀)) :
    globalFunctionsMap B S hS f s =
      terminalChartPullback B S hS f (idEtaleChart B S hS U₀) hV
        (globalFunctionsYonedaRingEquiv B S hS U₀ s) := by
  refine Subtype.ext (funext fun U => ?_)
  let j := terminalChartIndex B S hS f (idEtaleChart B S hS U₀) hV U.unop
  have hψ : yoneda.map (chartBaseChangeMap B S hS f (idEtaleChart B S hS U₀) j) ≫
      ((SmallEtale.inclusion B S hS (yoneda.obj U₀)).obj (idEtaleChart B S hS U₀)).hom =
        ((SmallEtale.inclusion B S hS Z.obj).obj U.unop).hom ≫ f.hom := by
    refine (congrArg (· ≫ ((SmallEtale.inclusion B S hS (yoneda.obj U₀)).obj
      (idEtaleChart B S hS U₀)).hom) (yoneda_map_chartBaseChangeMap B S hS f _ j)).trans ?_
    let cV := (comparisonFunctor B S hS ((schemeSpaceFunctor B S hS).obj U₀)).obj
      (idEtaleChart B S hS U₀)
    change ((j.hom.unop.hom.left ≫ (spacesBaseChange B S hS f).projection.app cV) ≫
      cV.1.hom).hom = _
    rw [Category.assoc, ((spacesBaseChange B S hS f).isPullback cV).w, ← Category.assoc,
      Over.w j.hom.unop.hom]
    rfl
  exact globalFunctionsMap_val_chart B S hS f (idEtaleChart B S hS U₀) U.unop _ hψ s

end Space

end AlgebraicGeometry

end
